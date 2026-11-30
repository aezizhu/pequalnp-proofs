import PEqualNP.Defs
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.V_meta_109345__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xffffffffffe8ffe8) 64) 0xffffffffeee8cc88
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem split_at {α : Type} (gs : List α) (p : ℕ) (g : α) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hget : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp; omega⟩
  have h1 : gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
  have h2 : gs.drop p = gs[p] :: gs.drop (p + 1) := List.drop_eq_getElem_cons hlt
  exact h1.trans (by rw [h2, hget])

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def initId (n : ℕ) : List Stat := List.ofFn fun i : Fin n => Sum.inr (i : ℕ)

theorem inv_initId (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (initId n, []) := by
  refine ⟨by simp [initId], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [initId, hlt, statValid, statVal, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [initId]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem exists_clean (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) :
    ∃ gs o, CleanL n gs ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set acc := elim n C.gates (initId n, []) with hacc
  have hinv : ∀ y : Fin n → Bool, Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ ok (inv_initId n y)
  have hcl : CleanL n acc.2 := by
    apply elim_clean n C.gates (initId n, []) ok
    · intro i
      by_cases hlt : i < n
      · simp [initId, hlt, statValid]
      · rw [List.getD_eq_default _ _ (by simp [initId]; omega)]; trivial
    · intro p g hp; simp at hp
  have hlen : acc.2.length ≤ s := by
    have := elim_len n C.gates (initId n, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    have h1 : (wiresFrom C.gates (List.ofFn y)).getD C.output false = f y := hev y
    have h2 : (wiresFrom C.gates (List.ofFn y')).getD C.output false = f y' := hev y'
    rw [← h1, ← h2, ← e1, ← e2]; rfl
  | inr j =>
    have hj : j < n + acc.2.length := by
      obtain ⟨y, _, _⟩ := hnc
      have := ((hinv y).2 C.output).1
      rw [hst] at this
      exact this
    refine ⟨acc.2, j, hcl, hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), P s ((if neg then inv a else a) :: kept save a r) →
      P (s+1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s+1) (a :: b :: r)) → P t ws

theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)

theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)

theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {α inv meet join y} {P : ∀ t ws, @Run α inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (neg save : Bool)
      (h : Run inv meet join y s ((if neg then inv a else a) :: kept save a r)),
      P _ _ h → P _ _ (Run.one neg save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun n k ⟨h', ih⟩ => ⟨Run.one n k h', one n k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest neg save _ ih =>
    have e1 : ((if neg then inv a else a) :: kept save a rest).map e
        = (if neg then inv' (e a) else e a) :: kept save (e a) (rest.map e) := by
      cases neg <;> simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one neg save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

def Reach (n : ℕ) (gs : List Gate) (o a : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P o →
    (∀ q g, gs[q]? = some g → P (n + q) → ∀ u ∈ g.inputs, P u) → P a

theorem reach_self (n : ℕ) (gs : List Gate) (o : ℕ) : Reach n gs o o :=
  fun _ ho _ => ho

theorem reach_step {n : ℕ} {gs : List Gate} {o q u : ℕ} {g : Gate}
    (hq : gs[q]? = some g) (hr : Reach n gs o (n + q)) (hu : u ∈ g.inputs) :
    Reach n gs o u :=
  fun P ho hs => hs q g hq (hr P ho hs) u hu

theorem reach_cases {n : ℕ} {gs : List Gate} {o a : ℕ} (h : Reach n gs o a) :
    a = o ∨ ∃ q g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q) := by
  apply h (fun x => x = o ∨ ∃ q g, gs[q]? = some g ∧ x ∈ g.inputs ∧ Reach n gs o (n + q))
  · exact Or.inl rfl
  · intro q g hq hP u hu
    refine Or.inr ⟨q, g, hq, hu, ?_⟩
    rcases hP with rfl | ⟨q', g', hq', hin', hr'⟩
    · exact reach_self n gs (n + q)
    · exact reach_step hq' hr' hin'

def Live (n : ℕ) (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q)

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live n gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live n gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ_reach (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live n gs o (p + 1) a)) := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases reach_cases hr with h | ⟨q, g', hg', hin, hrq⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin, hrq⟩
        have := cleanG_lt (hcl q g' hg') _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

theorem live_succ_dead (n : ℕ) (gs : List Gate) (o : ℕ)
    (p : ℕ) (hnr : ¬ Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔ a ∈ liveList gs n o p := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    have hne : a ≠ n + p := by
      rintro rfl
      rcases hl with rfl | ⟨q, _, g', hg', hin, hrq⟩
      · exact hnr (reach_self n gs _)
      · exact hnr (reach_step hg' hrq hin)
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro ⟨hlt, hl⟩
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · by_cases hqp : q = p
      · subst hqp; exact absurd hrq hnr
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs) (ho : o < n + gs.length) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧
        Run (invF (n := n)) meetF joinF (val gs n o) d' ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1; omega
    exact ⟨0, le_rfl, Run.perm (hperm.map (val gs n)) Run.done⟩
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    obtain ⟨d', hd', IH⟩ := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hstep := live_succ_reach n gs o hcl p g hg hr
      have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
        (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
      have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
        Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
      have hvg := val_gate n gs p g hg (cleanG_lt (hcl p g hg))
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ (j : ℕ) (neg : Bool), (∀ a, a ∈ g.inputs ↔ a = j) →
          val gs n (n + p) = (if neg then invF (val gs n j) else val gs n j) →
          Run (invF (n := n)) meetF joinF (val gs n o) (d' + 1)
            ((liveList gs n o p).map (val gs n)) := by
        intro j neg hmem hval
        have hj := hin j ((hmem j).2 rfl)
        have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
          List.perm_cons_erase hj
        have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
          · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
            rw [mem_kept]
            rintro (⟨_, h⟩ | h)
            · exact hnew j hj h.symm
            · exact hnew _ (List.mem_of_mem_erase h) rfl
          · intro a
            rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
            simp only [decide_eq_true_eq]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · by_cases haj : a = j
                · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
                · exact Or.inr (Or.inr ⟨haj, h1⟩)
            · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hj, fun _ => h1⟩
              · exact Or.inr ⟨h2, fun h => absurd h h1⟩
        have IH' := Run.perm (hp2.map (val gs n)) IH
        rw [List.map_cons, kept_map, hval] at IH'
        exact Run.perm (hp1.map (val gs n)).symm (Run.one neg _ IH')
      refine ⟨d' + 1, by omega, ?_⟩
      rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
      · apply single j true
        · intro a; simp [hinp]
        · funext x; rw [hvg x, hop, hinp]; simp [GateOp.eval]
      · by_cases hjk : j = k
        · subst hjk
          apply single j false
          · intro a; simp [hinp]
          · funext x; rw [hvg x, hinp]; rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
        · have hjm := hin j (by simp [hinp])
          have hkm := hin k (by simp [hinp])
          have hke : k ∈ (liveList gs n o p).erase j :=
            (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
          have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
          have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
          have hp1 : (liveList gs n o p).Perm
              (j :: k :: ((liveList gs n o p).erase j).erase k) :=
            (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
          have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
              a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
            intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
          have hp2 : (liveList gs n o (p + 1)).Perm
              ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j
                (kept (decide (Live n gs o (p + 1) k)) k
                  (((liveList gs n o p).erase j).erase k))) := by
            refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
            · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
              · rw [mem_kept, mem_kept]
                rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
                · exact hnew j hjm h.symm
                · exact hnew k hkm h.symm
                · exact hnew _ ((hmr _).1 h).2.2 rfl
              · rw [hmr]; simp
              · rw [mem_kept, hmr]
                rintro (⟨_, h⟩ | h)
                · exact hjk h
                · exact h.2.1 rfl
            · intro a
              rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
              simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · by_cases haj : a = j
                  · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
                  · by_cases hak : a = k
                    · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
              · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hjm, fun _ => h1⟩
                · exact Or.inr ⟨hkm, fun _ => h1⟩
                · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
          have IH' := Run.perm (hp2.map (val gs n)) IH
          have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
              then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
            funext x; rw [hvg x, hinp]
            rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
          rw [List.map_cons, kept_map, kept_map, hval] at IH'
          exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact ⟨d', by omega, Run.perm (hp.map (val gs n)) IH⟩

theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  obtain ⟨gs, o, hcl, hlen, ho, hev⟩ := exists_clean n f s hnc h
  obtain ⟨d', hd', hrun⟩ := run_live n gs o hcl ho gs.length 0 (by omega)
  refine ⟨d', by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact hrun

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one neg save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases neg <;> cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      kept, List.mem_cons] at hmem <;>
      first | (rcases hmem with rfl | hr; exact ha; exact hw _ (by simp [hr]))
            | (rcases hmem with rfl | hr; simp [ha, hm]; exact hw _ (by simp [hr]))
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)

def diff (k w : Nat) : Nat := w ^^^ (w >>> k)

def cov (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diff k a ||| cov k t

theorem cov_bit (k i : Nat) (ws : List Nat) : (cov k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i ≠ a.testBit (k+i) := by
  induction ws with
  | nil => simp [cov]
  | cons a t ih =>
    simp only [cov, Nat.testBit_or, Bool.or_eq_true, ih, diff, Nat.testBit_xor,
      Nat.testBit_shiftRight, List.mem_cons]
    cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all

def lo (k : Nat) := 2^k - 1
def mask (k : Nat) := lo (k+k)
def goal (k : Nat) := lo k <<< k

theorem required {k s ws} (h : NatRun (mask k) (goal k) s ws) :
    (cov k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hm : (mask k).testBit i = (mask k).testBit (k+i) := by
      simp [mask, lo, Nat.testBit_two_pow_sub_one, show i < k+k by omega, show k+i < k+k by omega]
    have hy : (goal k).testBit i ≠ (goal k).testBit (k+i) := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (cov k ws).testBit i = true := by
      apply (cov_bit k i ws).2
      by_contra! hh
      exact hy (run_bits h i (k+i) hm hh)
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def tagU (ws : List Nat) (a : Nat) (neg ka : Bool) :=
  4 * ws.idxOf a + 2 * neg.toNat + ka.toNat

def tagB (ws : List Nat) (a b : Nat) (conj ka kb : Bool) :=
  let j := ws.idxOf b
  48 + 8 * (j*(j+1)/2 + ws.idxOf a) + 4 * conj.toNat + 2 * ka.toNat + kb.toNat

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && ([false,true].any fun neg =>
      let w := if neg then a ^^^ m else a
      f (tagU ws a neg false) (w :: ra) || (slack ≥ 2 && f (tagU ws a neg true) (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false,true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (tagB ws a b conj false false) (w :: r) || (slack ≥ 1 && (f (tagB ws a b conj true false) (w :: a :: r) || f (tagB ws a b conj false true) (w :: b :: r))) ||
            (slack ≥ 2 && f (tagB ws a b conj true true) (w :: a :: b :: r)))

theorem next_one {k a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s ((if neg then a ^^^ mask k else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s+2-ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  apply List.any_eq_true.2 ⟨neg, by cases neg <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {k a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s+2-ws.length by omega]) | (simp [show 1 ≤ s+2-ws.length by omega])

theorem next_two {k a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {k t ws} (h : NatRun (mask k) (goal k) t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) →
      next (mask k) (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro a had
    simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at had
    rcases had with rfl | ht
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_and] <;>
        first | exact Bool.or_le_or ha hb | exact Bool.and_le_and ha hb | grind
    · exact hw _ (by simp [ht])

def diffUp (k w : Nat) : Nat := (w >>> k) &&& (w ^^^ lo k)

def covUp (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diffUp k a ||| covUp k t

theorem covUp_bit (k i : Nat) (hi : i < k) (ws : List Nat) : (covUp k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i = false ∧ a.testBit (k+i) = true := by
  induction ws with
  | nil => simp [covUp]
  | cons a t ih => simp [covUp, diffUp, lo, hi, ih, and_comm]

theorem required_up {k s ws} (h : NatRun (mask k) (goal k) s ws) (hl : ws.length = s+1) :
    (covUp k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hy : ¬ (goal k).testBit (k+i) ≤ (goal k).testBit i := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (covUp k ws).testBit i = true := by
      apply (covUp_bit k i hi ws).2
      by_contra! hh
      apply hy
      apply bits_le h hl
      intro a ha
      specialize hh a ha
      cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

def covers (k s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s+1 then covUp k ws &&& lo k == lo k else cov k ws &&& lo k == lo k

theorem covers_ok {k s ws} (h : NatRun (mask k) (goal k) s ws) : covers k s ws = true := by
  by_cases he : ws.length = s+1
  · simp [covers, he, required_up h he]
  · simp [covers, he, required h]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat+c.toNat
  let y := (!e).toNat+(!f).toNat
  if a then (if d then y else max x (max y (x+y-1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (v : Nat → Nat) (hand : ∀ a b, v (a &&& b) ≤ v a + v b)
    (hor : ∀ a b, v (a ||| b) ≤ v a + v b) :
    v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih =>
    rw [← (p.map v).sum_eq]
    exact ih (p.length_eq.trans hl)
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | (grw [← Nat.add_assoc, ← hand]; exact ih')
            | (grw [← Nat.add_assoc, ← hor]; exact ih')

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (a b c d e f : Nat) : eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, Nat.testBit_and] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, Nat.testBit_or] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def scoreCheck (k s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  if code = 0 then false else
    let a := code &&& 1023
    let b := (code >>> 10) &&& 1023
    let c := (code >>> 20) &&& 1023
    let d := (code >>> 30) &&& 1023
    let e := (code >>> 40) &&& 1023
    let f := (code >>> 50) &&& 1023
    ws.length == s+1 && (ws.map (eval6 a b c d e f)).sum < eval6 a b c d e f (goal k)

theorem scoreCheck_no {k s ws} (h : NatRun (mask k) (goal k) s ws) (code : Nat) :
    scoreCheck k s ws code = false := by
  unfold scoreCheck
  split
  · rfl
  · dsimp only
    by_cases hl : ws.length = s+1
    · simp [hl, Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _)]
    · simp [hl]

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => f i && span f n (i+1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o+n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem span_join {f a o b} (ha : span f a o = true) (hb : span f b (o+a) = true) :
    span f (a+b) o = true := by
  induction a generalizing o with
  | zero => simpa using hb
  | succ a ih =>
    simp only [span, Bool.and_eq_true] at ha
    rw [Nat.succ_add, span, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩

theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

def fld (T w i : Nat) : Nat := (T >>> (w * i)) &&& (2 ^ w - 1)

def bsr (T w h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if fld T w ((lo + hi) / 2) ≤ h then bsr T w h f ((lo + hi) / 2) hi
       else bsr T w h f lo ((lo + hi) / 2))
    else lo

def hw (w : Nat) : Nat := (w % 11400714819323198549 + 317) ^ 3 % 11400714819323198549 + 1

def hz : List Nat → Nat
  | [] => 0
  | w :: t => hw w + hz t

def hk (zs : List Nat) : Nat := hz zs % 4294967291

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def scr (k s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck k s zs)

theorem scr_no {k s : Nat} (pool : List Nat) {zs : List Nat}
    (h : NatRun (mask k) (goal k) s zs) : scr k s pool zs = false := by
  unfold scr
  rw [Bool.and_eq_false_iff]
  right
  rw [List.any_eq_false]
  intro x _
  rw [scoreCheck_no h x]
  simp

def bar (k : Nat) (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (ori : List Nat → List Nat) (pool : List Nat) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [goal k])
  | s + 1, i =>
    let ws := S (s + 1) i
    !(next (mask k) (s + 2 - ws.length) ws fun _ zs =>
        covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs)))

theorem bar_sound {k S N idx ori pool} {s i : Nat} (hb : bar k S N idx ori pool s i = true)
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (h : NatRun (mask k) (goal k) s (S s i)) :
    ∃ q < s, ∃ j < N q, NatRun (mask k) (goal k) q (S q j) := by
  cases s with
  | zero => simp [bar, zero_done h rfl] at hb
  | succ s =>
    by_contra! hn
    let F (_ : Nat) (zs : List Nat) :=
      covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs))
    have hF (tag : Nat) (zs) (hz : NatRun (mask k) (goal k) s zs) : F tag zs = true := by
      simp only [F, covers_ok hz, scr_no pool hz, Bool.not_false, Bool.true_and, found]
      simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hj
      by_contra! hp
      have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
      exact hn s (by omega) _ hj (Run.perm p (hr hz))
    have hN := next_complete h s rfl _ (List.Perm.refl _) F hF
    change !(next _ _ _ F) = true at hb
    rw [hN] at hb
    contradiction

theorem bar_all {k S N idx ori pool} {cap : Nat}
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (hc : ∀ s ≤ cap, ∀ i < N s, bar k S N idx ori pool s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ NatRun (mask k) (goal k) s (S s i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    obtain ⟨q, hq, j, hj, h⟩ := bar_sound (hc s hs i hi) hr hh
    exact ih q hq (by omega) j hj h

def mv (m c : Nat) (ws : List Nat) : List Nat :=
  let a := ws.getD (c % 16) 0
  let b := ws.getD (c / 16 % 16) 0
  let op := c / 256 % 4
  let r := if op < 2 then ws.erase a else (ws.erase a).erase b
  (if op = 0 then a else if op = 1 then a ^^^ m else if op = 2 then a &&& b else a ||| b) ::
    kept (decide (c / 1024 % 2 = 1)) a (kept (decide (2 ≤ op ∧ c / 2048 % 2 = 1)) b r)

def StGen (k : Nat) (xs : List Nat) (PT : Nat → Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => xs
  | d + 1, s, j =>
    let e := fld (PT s (j / 64)) 28 (j % 64)
    mv (mask k) (e % 4096) (StGen k xs PT d (s + 1) (e / 4096))

def Sgen (k cap : Nat) (xs : List Nat) (PT : Nat → Nat → Nat) (s j : Nat) : List Nat :=
  StGen k xs PT (cap - s) s j

def idxGen (NB HB : Nat → Nat) (HT : Nat → Nat → Nat) (s : Nat) (zs : List Nat) : Nat :=
  let h := hk zs
  let b := bsr (HB s) 32 h 16 0 (NB s)
  b * 64 + bsr (HT s b) 32 h 8 0 64

theorem prove_base (n k cap : ℕ) (f : BFn n) (rows xs pool : List ℕ)
    (NN NB HB : ℕ → ℕ) (HT PT : ℕ → ℕ → ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y')
    (hlen : rows.length = k + k)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun a => encL a rows) = xs)
    (hgoal : encL f rows = goal k)
    (hprop : ∀ zs ∈ xs.sublists, zs ≠ xs → (cov k zs &&& lo k) ≠ lo k)
    (hNcap : 0 < NN cap)
    (hchk : ∀ s ≤ cap, ∀ i < NN s,
      bar k (Sgen k cap xs PT) NN (idxGen NB HB HT) id pool s i = true) :
    ∀ s : ℕ, HasCircuitSize n f s → cap + 1 ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hmask : mask k = 2 ^ rows.length - 1 := by rw [hlen]; rfl
  have hr : NatRun (mask k) (encL f rows) s' (ws.map fun a => encL a rows) :=
    Run.map (fun a : BFn n => encL a rows)
      (fun a => by rw [hmask]; exact encL_inv a rows)
      (fun a b => encL_and a b rows) (fun a b => encL_or a b rows) hrun
  rw [hgoal] at hr
  have hsub' : (ws.map fun a => encL a rows).Sublist xs := by
    rw [← hxs]; exact hsub.map _
  by_cases he : (ws.map fun a => encL a rows) = xs
  · rw [he] at hr
    cases hxs_nil : xs with
    | nil =>
      rw [hxs_nil] at hr
      have hc := required hr
      have hne : cov k [] = 0 := rfl
      rw [hne] at hc
      have hlo : lo k ≠ 0 := by
        cases k with
        | zero =>
          simp [goal, lo] at hgoal
          obtain ⟨y, y', hne'⟩ := hnc
          have h0 : rows.length = 0 := hlen
          have hnil : rows = [] := List.eq_nil_of_length_eq_zero h0
          rw [hnil] at hxs
          have hxs0 : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun _ => 0) = [] := by
            simpa [encL, hxs_nil] using hxs
          have hn0 : n = 0 := by simpa using congrArg List.length hxs0
          subst hn0
          exact absurd (Subsingleton.elim y y') (fun e => hne' (e ▸ rfl))
        | succ k' =>
          simp only [lo]
          have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
          rw [pow_succ]; omega
      simp at hc
      exact hlo hc.symm
    | cons a r =>
      rw [hxs_nil] at hr
      have hcap : NatRun (mask k) (goal k) cap (a :: r) := extend_run hr (by omega)
      rw [← hxs_nil] at hcap
      have hS0 : Sgen k cap xs PT cap 0 = xs := by simp [Sgen, StGen]
      rw [← hS0] at hcap
      exact bar_all (fun h => h) hchk cap le_rfl 0 hNcap hcap
  · exact hprop _ (List.mem_sublists.2 hsub') he (required hr)

def fw (c : List Nat) : Nat := List.foldl (fun a x => Nat.lor (Nat.shiftLeft a 64) x) 0 c
def fT : BFn 7 := fun x => (bigNat_0 : ℕ).testBit (tableIndex x)
set_option maxRecDepth 1000000 in
def rowsT : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 3, 7, 10, 11, 14, 15, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 7, 10, 11, 14, 15, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 7, 10, 11, 14, 15, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 7, 10, 11, 14, 15, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 7, 10, 11, 14, 15, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 7, 10, 11, 14, 15, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 7, 10, 11, 14, 15, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 7, 10, 11, 14, 15, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 7, 10, 11, 14, 15, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 7, 10, 11, 14, 15, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 7, 10, 11, 14, 15, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 7, 10, 11, 14, 15, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 7, 10, 11, 14, 15, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 7, 10, 11, 14, 15, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 7, 10, 11, 14, 15, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 7, 10, 11, 14, 15, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 7, 10, 11, 14, 15, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 7, 10, 11, 14, 15, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 7, 10, 11, 14, 15, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 7, 10, 11, 14, 15, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 7, 10, 11, 14, 15, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 7, 10, 11, 14, 15, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 7, 10, 11, 14, 15, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 7, 10, 11, 14, 15, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0xaaaaaaaaaabaabaa, 0xaaaaaab6ebaaaaaa, 0xaaaabaabaaaaaaaa, 0xb6ebaaaaaaaaaaba, 0xabaaaaaaaab6ebaa, 0xaaaaaaaabaabaaaa, 0xaaaab6ebaaaaaaaa, 0xaabaabaaaaaaaab6, 0xebaaaaaaaaaabaab, 0xaaaaaaaab6ebaaaa, 0xaaaaaabaabaaaaaa, 0xaab6ebaaaaaaaaaa, 0xbaabaaaaaaaab6eb, 0xaaaaaaaaaabaabaa, 0xaaaaaab6ebaaaaaa, 0xaaaabaabaaaaaaaa, 0xb6ebaaaaaaaaaaba, 0xabaaaaaaaab6ebaa, 0xaaaaaaaabaabaaaa, 0xaaaab6ebaaaaaaaa, 0xaabaabaaaaaaaab6, 0xebaaaaaaaaaabaab, 0xaaaaaaaab6ebaaaa, 0xaaaaaabaabaaaaaa, 0xaab6ebaaaaaaaaaa, 0xbaabaaaaaaaab6eb, 0xaaaaaaaaaabaabaa, 0xaaaaaab6ebaaaaaa, 0xaaaabaabaaaaaaaa, 0xb6ebaaaaaaaaaaba, 0xabaaaaaaaab6ebaa, 0xaaaaaaaabaabaaaa, 0xaaaab6ebaaaaaaaa, 0xaabaabaaaaaaaab6, 0xebaaaaaaaaaabaab, 0xaaaaaaaab6ebaaaa, 0xaaaaaabaabaaaaaa, 0xaab6ebaaaaaaaaaa, 0xbaabaaaaaaaab6eb, 0x0, 0x0, 0x0, 0xffffffffffff, 0xffffffffffffff00, 0x0, 0x0, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffff0000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffff, 0xffffffffffffffff, 0xff00000000000000, 0xffff, 0xffffffffffffffff, 0xffffff0000000000, 0x0, 0xffffffffffffffff, 0xffffffffff000000, 0x0, 0x0, 0xff, 0xffffffffffffffff, 0xffffffff00000000, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffff0000000000, 0x0], fw [0xccccccccccdccdcc, 0xccccccdb7fcccccc, 0xccccdccdcccccccc, 0xdb7fccccccccccdc, 0xcdccccccccdb7fcc, 0xccccccccdccdcccc, 0xccccdb7fcccccccc, 0xccdccdccccccccdb, 0x7fccccccccccdccd, 0xccccccccdb7fcccc, 0xccccccdccdcccccc, 0xccdb7fcccccccccc, 0xdccdccccccccdb7f, 0xccccccccccdccdcc, 0xccccccdb7fcccccc, 0xccccdccdcccccccc, 0xdb7fccccccccccdc, 0xcdccccccccdb7fcc, 0xccccccccdccdcccc, 0xccccdb7fcccccccc, 0xccdccdccccccccdb, 0x7fccccccccccdccd, 0xccccccccdb7fcccc, 0xccccccdccdcccccc, 0xccdb7fcccccccccc, 0xdccdccccccccdb7f, 0xccccccccccdccdcc, 0xccccccdb7fcccccc, 0xccccdccdcccccccc, 0xdb7fccccccccccdc, 0xcdccccccccdb7fcc, 0xccccccccdccdcccc, 0xccccdb7fcccccccc, 0xccdccdccccccccdb, 0x7fccccccccccdccd, 0xccccccccdb7fcccc, 0xccccccdccdcccccc, 0xccdb7fcccccccccc, 0xdccdccccccccdb7f, 0x0, 0xffffff, 0xffffffffffffffff, 0xffff000000000000, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffff, 0xffffffffffff0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xff, 0xffffffffffffffff, 0xffffffff00000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffff, 0xffffffffffffff00, 0x0, 0x0, 0x0, 0xffffffffffffff, 0xffffffffffff0000, 0x0, 0x0, 0x0], fw [0xf0f0f0f0f0ef0ef0, 0xf0f0f0e3b2f0f0f0, 0xf0f0ef0ef0f0f0f0, 0xe3b2f0f0f0f0f0ef, 0xef0f0f0f0e3b2f0, 0xf0f0f0f0ef0ef0f0, 0xf0f0e3b2f0f0f0f0, 0xf0ef0ef0f0f0f0e3, 0xb2f0f0f0f0f0ef0e, 0xf0f0f0f0e3b2f0f0, 0xf0f0f0ef0ef0f0f0, 0xf0e3b2f0f0f0f0f0, 0xef0ef0f0f0f0e3b2, 0xf0f0f0f0f0ef0ef0, 0xf0f0f0e3b2f0f0f0, 0xf0f0ef0ef0f0f0f0, 0xe3b2f0f0f0f0f0ef, 0xef0f0f0f0e3b2f0, 0xf0f0f0f0ef0ef0f0, 0xf0f0e3b2f0f0f0f0, 0xf0ef0ef0f0f0f0e3, 0xb2f0f0f0f0f0ef0e, 0xf0f0f0f0e3b2f0f0, 0xf0f0f0ef0ef0f0f0, 0xf0e3b2f0f0f0f0f0, 0xef0ef0f0f0f0e3b2, 0xf0f0f0f0f0ef0ef0, 0xf0f0f0e3b2f0f0f0, 0xf0f0ef0ef0f0f0f0, 0xe3b2f0f0f0f0f0ef, 0xef0f0f0f0e3b2f0, 0xf0f0f0f0ef0ef0f0, 0xf0f0e3b2f0f0f0f0, 0xf0ef0ef0f0f0f0e3, 0xb2f0f0f0f0f0ef0e, 0xf0f0f0f0e3b2f0f0, 0xf0f0f0ef0ef0f0f0, 0xf0e3b2f0f0f0f0f0, 0xef0ef0f0f0f0e3b2, 0xffffffffffffffff, 0xffffffffff000000, 0x0, 0x0, 0x0, 0x0, 0xffffffff, 0xffffffffffffffff, 0xff00000000000000, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffffff, 0xffffffffff000000, 0x0, 0xffffffffffff, 0xffffffffffffff00, 0x0, 0x0, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0x0, 0x0, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0x0, 0x0, 0x0, 0x0], fw [0xff00ff00ff0ff0ff, 0xff00fc3cff00ff, 0xff0ff0ff00ff00, 0xfc3cff00ff00ff0f, 0xf0ff00ff00fc3cff, 0xff00ff0ff0ff00, 0xff00fc3cff00ff00, 0xff0ff0ff00ff00fc, 0x3cff00ff00ff0ff0, 0xff00ff00fc3cff00, 0xff00ff0ff0ff00ff, 0xfc3cff00ff00ff, 0xff0ff00ff00fc3c, 0xff00ff00ff0ff0ff, 0xff00fc3cff00ff, 0xff0ff0ff00ff00, 0xfc3cff00ff00ff0f, 0xf0ff00ff00fc3cff, 0xff00ff0ff0ff00, 0xff00fc3cff00ff00, 0xff0ff0ff00ff00fc, 0x3cff00ff00ff0ff0, 0xff00ff00fc3cff00, 0xff00ff0ff0ff00ff, 0xfc3cff00ff00ff, 0xff0ff00ff00fc3c, 0xff00ff00ff0ff0ff, 0xff00fc3cff00ff, 0xff0ff0ff00ff00, 0xfc3cff00ff00ff0f, 0xf0ff00ff00fc3cff, 0xff00ff0ff0ff00, 0xff00fc3cff00ff00, 0xff0ff0ff00ff00fc, 0x3cff00ff00ff0ff0, 0xff00ff00fc3cff00, 0xff00ff0ff0ff00ff, 0xfc3cff00ff00ff, 0xff0ff00ff00fc3c, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xffff0000fff000ff, 0xff0000ffc0ffff00, 0xfff000ffff0000, 0xffc0ffff0000fff0, 0xffff0000ffc0ff, 0xff0000fff000ffff, 0xffc0ffff0000, 0xfff000ffff0000ff, 0xc0ffff0000fff000, 0xffff0000ffc0ffff, 0xfff000ffff00, 0xffc0ffff0000ff, 0xf000ffff0000ffc0, 0xffff0000fff000ff, 0xff0000ffc0ffff00, 0xfff000ffff0000, 0xffc0ffff0000fff0, 0xffff0000ffc0ff, 0xff0000fff000ffff, 0xffc0ffff0000, 0xfff000ffff0000ff, 0xc0ffff0000fff000, 0xffff0000ffc0ffff, 0xfff000ffff00, 0xffc0ffff0000ff, 0xf000ffff0000ffc0, 0xffff0000fff000ff, 0xff0000ffc0ffff00, 0xfff000ffff0000, 0xffc0ffff0000fff0, 0xffff0000ffc0ff, 0xff0000fff000ffff, 0xffc0ffff0000, 0xfff000ffff0000ff, 0xc0ffff0000fff000, 0xffff0000ffc0ffff, 0xfff000ffff00, 0xffc0ffff0000ff, 0xf000ffff0000ffc0, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xffffffff000000ff, 0xffffff0000ffffff, 0xff000000ffffffff, 0xffffffff0000, 0xffffffff0000ff, 0xffffff000000ffff, 0xffff0000ffffffff, 0xffffffff00, 0xffffffff000000, 0xffffffff0000ffff, 0xffff000000ffffff, 0xff0000ffffffff00, 0xffffffff0000, 0xffffffff000000ff, 0xffffff0000ffffff, 0xff000000ffffffff, 0xffffffff0000, 0xffffffff0000ff, 0xffffff000000ffff, 0xffff0000ffffffff, 0xffffffff00, 0xffffffff000000, 0xffffffff0000ffff, 0xffff000000ffffff, 0xff0000ffffffff00, 0xffffffff0000, 0xffffffff000000ff, 0xffffff0000ffffff, 0xff000000ffffffff, 0xffffffff0000, 0xffffffff0000ff, 0xffffff000000ffff, 0xffff0000ffffffff, 0xffffffff00, 0xffffffff000000, 0xffffffff0000ffff, 0xffff000000ffffff, 0xff0000ffffffff00, 0xffffffff0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xffffffffffffff00, 0xffffff, 0xffffffff00000000, 0xffffffffffff, 0xff000000000000ff, 0xffffffffffff0000, 0xffffffff, 0xffffff0000000000, 0xffffffffffffff, 0xffff, 0xffffffffff000000, 0xffffffffff, 0xffff000000000000, 0xffffffffffffff00, 0xffffff, 0xffffffff00000000, 0xffffffffffff, 0xff000000000000ff, 0xffffffffffff0000, 0xffffffff, 0xffffff0000000000, 0xffffffffffffff, 0xffff, 0xffffffffff000000, 0xffffffffff, 0xffff000000000000, 0xffffffffffffff00, 0xffffff, 0xffffffff00000000, 0xffffffffffff, 0xff000000000000ff, 0xffffffffffff0000, 0xffffffff, 0xffffff0000000000, 0xffffffffffffff, 0xffff, 0xffffffffff000000, 0xffffffffff, 0xffff000000000000, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 3 => 3
  | 4 => 43
  | 5 => 482
  | 6 => 1851
  | 7 => 1313
  | 8 => 72
  | 9 => 1
  | _ => 0
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffd8899552, 0xc1e67bf46bfcb8e9]]
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff6f1ae14, 0xeed0d4aeeec18236, 0xee9b1fc0e68b675b, 0xdd1b4b56d896b668, 0xca6c0f67c383f4d8, 0xc2eea994b8e12d7a, 0xb760e433b50bd91f, 0xb4e576a9a9985679, 0xa732b88aa528fd2c, 0xa083d9189cf15467, 0x9ccaf1f19499abd8, 0x9473496293bf438d, 0x92b76a7e8534f6af, 0x83f32af776267a32, 0x75dbff496814db98, 0x67ee79225d1e9138, 0x57be99724d68c26a, 0x4d425ff44723122e, 0x368d82e72a3a9256, 0x29b916d725d67c9c, 0x18d86ca40e7c4196, 0x30a8e0a019c9702]]
def HTl5 : List ℕ := [fw [0x1dcdd6a01d8d359a, 0x1d6401ea1d3dd11f, 0x1d176ea91c7c9fdd, 0x1c6d92d11bf0a625, 0x1a9e77291889cdac, 0x18339459181a9d80, 0x180d31e317c97522, 0x16c6fca215defdc8, 0x15c2882815c2838d, 0x15a75d60159c2117, 0x1580faea143c7020, 0x1439a29513c5e901, 0x1208ce6c11d0a821, 0xfd1a7120e52d4e3, 0xd2227df0cad5751, 0xbfdc9cf0bd76759, 0xbd60c220bd254d9, 0xb81caaa0b623426, 0xb21971c0b00e98a, 0xada87140949b7bb, 0x923554507cfc33d, 0x7b4272607a960c7, 0x760e45906ac9f6b, 0x69ad6ce0612f3c5, 0x612adf105a1b3ae, 0x57b513805795afd, 0x552f88703c27ca7, 0x39c1a31038d92e3, 0x38b230b0367306d, 0x364c095032380ee, 0x2ad4954011f2727, 0xa05bab00525a59], fw [0x3eb0977c3d25a992, 0x3c869c9d3c3303f4, 0x3b6c802f3948fe06, 0x39160ab438dc74c6, 0x38b1b56738139234, 0x367efea73532e8a2, 0x341d7fd433842579, 0x331d3db331fe2b3d, 0x31d7c8c731c2f1b8, 0x31bb8ca03191f24f, 0x31152d7730ce6d04, 0x3073d1e5305e86c1, 0x304d6f6f2f88a718, 0x2e40e5282d66ef1a, 0x2d1eea6b2d04153b, 0x2cf887f52c14c74b, 0x2bee64d52b687820, 0x2b02b5932adc531d, 0x2abfc3dc29f64b01, 0x29dcc256294ae9f6, 0x28e7be7b28c9790a, 0x28ad79eb28a31694, 0x289ff08d28871775, 0x2816b9a127f934fd, 0x27d9152b27824af2, 0x26b8df1625df09d2, 0x255c7a5d253617e7, 0x24f3358e24ac6cac, 0x23d2046123a2284c, 0x234d698422d939a2, 0x2280338c22746511, 0x1f020f801e1518a3], fw [0x609d6b86600de073, 0x5fee88a55fe77dfd, 0x5f13eb3a5e723f24, 0x5dd3322f5daccfb9, 0x5cffca6f5c74c761, 0x5b446d695a7ed03b, 0x59f04dc359bddfcb, 0x57d6d0d357cb9439, 0x579f46295778e3b3, 0x5761f3e1570cad13, 0x567f7e3456591bbe, 0x553a58c953de19e7, 0x535636de532d7bad, 0x530719375261c309, 0x51e4894b51dad6cf, 0x51a1c5b7517b6341, 0x50a15c63502e7bf0, 0x4f0d7f364ef24f7f, 0x4de39ec44c7b3d73, 0x4c6990cf4c54dafd, 0x4c432e594bbb2f57, 0x4b7b7ce44b42e093, 0x4a977f8849ec861f, 0x48f3ee4e489645db, 0x48630f7f480574a8, 0x47df123247156ca0, 0x46c2e339467dbd01, 0x45c2c55e451e99f3, 0x43d5571d43ccc91e, 0x43a666a84169f448, 0x4136edf6409726a1, 0x3efa5c953ec14ae1], fw [0x90661d909048417a, 0x903fbb1a8f665d01, 0x8cbda8328b7db4e5, 0x8b5426a28b2dc42c, 0x8b1c6a528af609c9, 0x8a689d1e8a423aa8, 0x8a0a145d87acb4c3, 0x87122fda86764cc7, 0x85917d7f81d32529, 0x813b1e37812c8301, 0x80dbacd4806080cc, 0x80301dec7ed4430a, 0x7e4c60017e4506ae, 0x7e1ea4387d0718da, 0x7c62c55479ec2dd6, 0x78ebdbbb78c57945, 0x78427f487676a896, 0x7617bfb2757d6b31, 0x738ab25b73644fe5, 0x7328c62e723fe030, 0x72197dba71fc0538, 0x716cf54971169ed9, 0x703ee5117018829b, 0x6faada226f1994ec, 0x6f1987fe6e19c76f, 0x6de1619a6dc7d305, 0x6da1708f6cc81276, 0x69afa5116989429b, 0x691c078c6866fa9c, 0x684098266779c1a4, 0x63e2ab55631ed8fd, 0x627247d360c02800], fw [0xadbebd32ad3a67da, 0xad120f29acca4a77, 0xaca3e801aca0bc34, 0xac7a59beac758c30, 0xac68ffe4ac429d6e, 0xac19672aabe0c0f6, 0xa9245b65a8fdf8ef, 0xa8b9c930a80c5fbd, 0xa71098d1a4e28942, 0xa47d4d7aa31fbabb, 0xa2e04365a2ce6877, 0xa2284266a201dff0, 0xa17cb37ea14f1ad6, 0xa0f170fa9fe0335d, 0x9fb992639ee508d0, 0x9eb733f59e90d17f, 0x9da702379d6df11f, 0x9d478ea99d309ed7, 0x9bfdef3a9b38c368, 0x9b1260f29a85c12f, 0x974d752b94d87259, 0x94b20fe393cce63f, 0x9343b14f932473d5, 0x92fe115f92e19808, 0x92c87d7192bb3592, 0x92b98adb92932865, 0x926d32479263346b, 0x9249e8699240466a, 0x90f76fb490ead770, 0x90d10d3e90bb0c4b, 0x908e930a90837d98, 0x906ea3f090662a7e], fw [0xcfb24fefcfb059b4, 0xcf89f73ecf4169c6, 0xce6b0488ce1b5caa, 0xcdc221c2cd9bbf4c, 0xccb1d292cc4e7213, 0xcc44eacfc9db31f3, 0xc9b4cf7dc999a225, 0xc6c6a62cc6aa57ca, 0xc681e40bc62f1ed4, 0xc6217453c608bc5e, 0xc56df49bc42cd8f7, 0xc41afe09c4067681, 0xc3f49b93c3ed4240, 0xc2f26250c2897cf6, 0xc1762a07c10f91c5, 0xbef8c4e1beba86b1, 0xbe94243bbe618451, 0xbe0c351bbc6ebe31, 0xbbf48c0abbd256c1, 0xbb54d4e7bb14ce46, 0xbb0a32e6baacae18, 0xb90fb647b8d95a6f, 0xb89a0abdb89696db, 0xb873a847b8620f94, 0xb85e7090b8380e1a, 0xb4e832f4b4176a3d, 0xb3967dfbb2fd4730, 0xb2427ac0b2376d02, 0xb2110a8cb207a1dd, 0xb1e13f67b1ae0edf, 0xb0d42b6dae08ef73, 0xadf37a67ade28cfd], fw [0xf279536af248f7c6, 0xf08dff58ed9c6172, 0xed315207eb8ab996, 0xeb60c1baeab90e88, 0xeab13438ea92ac12, 0xea4bf870e9e9b5b8, 0xe9b453f3e9109985, 0xe8c94adde8a2e867, 0xe7fd2224e7f6ed5c, 0xe7d08ae6e724ef10, 0xe5886eefe45f6f87, 0xe43ef7e2e418956c, 0xe40e175be3dad4aa, 0xe3d61288e3afb012, 0xe2c0cc63e275e710, 0xe24563fae23e8d74, 0xe0455a73de498f98, 0xdd7b8339dd41219c, 0xdd1abf26dc4a8e34, 0xdbf943aadbd2e134, 0xdbcdb38fdba75119, 0xdb1791c4d9aea526, 0xd89769bbd889d39a, 0xd86cdd0cd8467a96, 0xd8259b09d75b6bed, 0xd6c32c3dd69cc9c7, 0xd634c886d60e6610, 0xd4ef4ad7d4c8e861, 0xd38f1052d344761b, 0xd2f12d65d2823c6e, 0xd27261e9d24bff73, 0xd036c231cfd8b265], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff96252aff5d545b, 0xff36f1e5fe7b5bd0, 0xfe06ac22fdb5dc4f, 0xfd99f2f7fd987d93, 0xfc3529f4fc0ec77e, 0xfb7e78d9fb300a46, 0xfaeeeb0af9f33383, 0xf9e3ff4df9ccd10d, 0xf9bfa5cff9bd9cd7, 0xf8e3b589f8279c67, 0xf8092bb0f6e6fec2, 0xf6a2d663f5e11636, 0xf4910badf48cb5ee, 0xf475edf6f46aa937, 0xf46646b5f4093ece, 0xf3b2e364f38c80ee, 0xf327f8bff2e2a36c]]
def HTl6 : List ℕ := [fw [0x86a2ff5086753f0, 0x811214a07e4abe0, 0x7be496a07a3438c, 0x78575ce07793176, 0x74d2efc07235d0f, 0x6f354ca06e92bf5, 0x6d564d006c2c97f, 0x67420660658b4d5, 0x62b70b90627fab3, 0x619b1170616c2aa, 0x5c69d2d05a2738e, 0x5a03ab70590afd7, 0x5885ef3054ff8b4, 0x542943a053ceeeb, 0x53738d50530b94c, 0x51e930704c671e9, 0x49e3bcd0472cf73, 0x45683de0442e144, 0x3e3324a03c06fa9, 0x39d732f038a70a4, 0x33d6491033b8702, 0x308188802e2a6bf, 0x294a2ef02926320, 0x27c2e170252a104, 0x235288201f200de, 0x1deef2f01caa819, 0x1c4b16e01b88cb9, 0x1b50b29017fb61d, 0x16a19d501295fad, 0x115def300c53c1f, 0xa29f75008f7b08, 0x84d6940051a5e5], fw [0x11a48fd3111fd0d9, 0x1111665910f27a6b, 0x10ee6da810dafe7e, 0x10d3242e10b49c08, 0x10a8f3311099a416, 0x107341a0105b04cb, 0x10387f9a0fda29ce, 0xfd2c15d0fc054bd, 0xfbf2ee00fb73e96, 0xf98f0e00f90dc20, 0xf7176ca0f577d70, 0xf559e1f0eed9190, 0xec613100ebf0363, 0xea318c40e85834b, 0xe67276a0e5f20d5, 0xe36d5060e1b37a5, 0xdfcc3570db950f4, 0xd9302410d4d8322, 0xd320a320d0eea30, 0xca51d9c0ca0eb89, 0xc94b8090c6a6045, 0xc1fbfe70be8a28c, 0xbaa5ee50ba82698, 0xb4cda170b3e32c6, 0xb2fa0f20b27afcd, 0xb2149fc0ab49d06, 0xa6b28310a4c9ab7, 0xa31a49a09feeeaa, 0x9fab80309fab3bc, 0x991d38a092912ee, 0x9023b9308fe9c8f, 0x8f7774408ea75d6], fw [0x1aa335041a9d0e0a, 0x1a9429f31a7cb7bf, 0x1a7b5df21a4337a7, 0x1a39ce241a364847, 0x1a1f2cbb1a1cd531, 0x1a1c4ef61a0ca4f5, 0x19f8ca4519edb4e1, 0x19905286197a3f50, 0x1953dcda19245092, 0x1911ca7f18fdee1c, 0x18f12cf31884e167, 0x181ce14a181a9d80, 0x17f0319117a656e8, 0x175404b3174b83ca, 0x174a83c91724398e, 0x17152aab171249f0, 0x16ca454116a3e2cb, 0x168e2d3516416b5a, 0x158f30e715238482, 0x15195bb11516869d, 0x14ee8e7314b53c00, 0x14ae10691487adf3, 0x148782851476c463, 0x14110a51140e7e8c, 0x13de7beb13b6d166, 0x13928e4f13626461, 0x1329a8f513258724, 0x13079fbf12e240c3, 0x12bf5558128abec3, 0x1274d3e012651c6d, 0x1258d4c1124e716a, 0x12355b231232724b], fw [0x22c1658a22a1f1a2, 0x229fec0a2275f53f, 0x22721acc224dd7ff, 0x22132b7e21fb5d93, 0x21ec8bda21beed0a, 0x218b4147213b0e77, 0x21230c4e210a3088, 0x20fd984420eb14b7, 0x20d8cde020d447d9, 0x20cdcd1f20c8442f, 0x20c3bbde20b0cc9c, 0x20a2af5920a1e1b9, 0x209f4dc8208164c4, 0x2078eb522078de64, 0x204d47dd201f9b16, 0x1ff938a01fe195c5, 0x1eb423641eaaf14f, 0x1e8dc0ee1e7110b0, 0x1e1518a31e026d09, 0x1de35e0e1dbcfb98, 0x1db6a26e1d8d359a, 0x1d8925231d581fc4, 0x1cedb8bc1cc89889, 0x1c720a131c4ba79d, 0x1c1919901bf77ea9, 0x1ba986131b9bd13a, 0x1b9075b91b83239d, 0x1b7124cc1b66e776, 0x1b2f2b261b0ade5d, 0x1b08ca9d1b04b279, 0x1ac9977a1ac37080, 0x1abe0b8b1aaea5e4], fw [0x2c8ac8582c6465e2, 0x2bcec9cb2b88c061, 0x2b83ae1f2b4b843c, 0x2b474d952b20eb1f, 0x2ae509f42acbcdce, 0x2a970edf2a71d7c0, 0x2a4b754a2a05afd6, 0x29ccd1f229bcf610, 0x29ae7f912978257f, 0x294ae9f6294970a8, 0x2946c9f0293795ba, 0x287b9459286ff2a1, 0x28683b3a2867ee18, 0x285bf2522849902b, 0x2844ebd027ce79a6, 0x27a74ee8276404b4, 0x276035ff275ff242, 0x2714466b26c24b9c, 0x25b3fd0c25b29774, 0x259ab041258d9a96, 0x255b0f1924eb332d, 0x24b8604024a61e38, 0x2454ae1a242e4ba4, 0x23e4a21a23c78f6b, 0x23b3ba91234f2f42, 0x233734a9232b30d6, 0x2322686d2317255f, 0x23114700230f9fe2, 0x230679d12301a0bb, 0x22f458dc22eae48a, 0x22e38b3722dfbee9, 0x22da3e1d22cc4baf], fw [0x340873df33f496ea, 0x33e5211c33cbbc4a, 0x33a765333397e0f5, 0x335a59173354d8f4, 0x334fba20334d476d, 0x333826ad3321b910, 0x3316130f32f30439, 0x32e1294b32deb973, 0x32a3c313327a3b5a, 0x3260a4093253d8e4, 0x3241a0b1323b033a, 0x31b0cf7e31a8df7b, 0x31a070a4318a6d08, 0x31646355312f1607, 0x311c43793108b391, 0x30daab7230cdede1, 0x30a78b6b306e3e0f, 0x304a722b303a2722, 0x3013c4ac300ce8ec, 0x2fdddd2c2fcc5337, 0x2f98987f2f8543c7, 0x2f0a4b912ef7c9a4, 0x2ee9bb972ee3e91b, 0x2edd65572eb0eac8, 0x2e46586b2e2d60eb, 0x2df554b32df1b32e, 0x2dd12a0a2dcb50b8, 0x2d94923f2d80b1f3, 0x2d7823f42d51c17e, 0x2d4806d02d13ebda, 0x2d0972bc2cf8c2d3, 0x2c9695e32c9111c1], fw [0x3a8977f83a75fbd7, 0x3a741c1a3a5e6011, 0x3a547ff23a4cb739, 0x39cba323397dcf31, 0x3955808439371c39, 0x3920d7b938f2ec7a, 0x38e9f26338aba803, 0x389d4e233898195c, 0x3872e3d43860af4f, 0x38544a3f3849f2ad, 0x384489fb38435ebb, 0x383d7725383d284e, 0x37d4060637c4caa9, 0x37997f07378a0bb8, 0x37801c91374b6b8e, 0x37439045372359a5, 0x370223bd36e247f0, 0x36978738368857fa, 0x36748e123665f143, 0x3643dd05363f8ecd, 0x3614eba536025b69, 0x35ee892f35b7b444, 0x357dea85355d9fe3, 0x35438fc635373d6d, 0x352b117d351cb3e4, 0x351725b23504af07, 0x350366f834faf867, 0x34f8494634f54a16, 0x34ee3b6934dd0482, 0x349474773474c4d4, 0x3455f4703442da5e, 0x342ed6553425ea2b], fw [0x4355b87e434dd159, 0x4342164c43395e9a, 0x42dc0a2642c82269, 0x428f82c2425db94d, 0x42553b94424a2dd6, 0x421a62b141fd622e, 0x41d6ffb841c5632b, 0x41c0cfb341831a12, 0x4176ef0f414899ee, 0x41320b6a410d4eb7, 0x40fae3b640f622f6, 0x40ea4b4040a2cd9d, 0x402ad90a40047694, 0x3fc084e23fb0a72e, 0x3fa02fce3f68fab6, 0x3f2579743f04d3b6, 0x3f01ba903ed62a75, 0x3e3c8d713e1e5865, 0x3e1bb0473d65af22, 0x3d3f4cac3cdd0b4b, 0x3cb37d083cb2740d, 0x3ca8afe93c92b5bc, 0x3c884d043c7bc0b8, 0x3c64f4853c4a6dad, 0x3c422d1a3c0d1ddf, 0x3c00edb93be47819, 0x3bdfc3ee3bc94d51, 0x3bc75c9a3ba2eadb, 0x3ba1df553b714283, 0x3b6ea1b43b516037, 0x3b5005003b0f2ed4, 0x3a8bb9eb3a89e1b7], fw [0x4c4c50114c403445, 0x4c074cde4c00f9c3, 0x4be56da04bd1c1c3, 0x4bd036454bbe6d52, 0x4bbb2f574b980adc, 0x4b92309d4b6ed8bf, 0x4b4807ff4b278f1a, 0x4b213c924b0ae56f, 0x4adf87e14abf6eec, 0x4a9ed45c4a977f88, 0x4a7871e64a6e3aee, 0x4a1870074a05323c, 0x49da0b9549b93b49, 0x4997962d4992d8d3, 0x497fd2aa496cd283, 0x495b8f934948d991, 0x48f7913748b151b5, 0x48accb9148713164, 0x48634de5484d2678, 0x481d99fa4817959b, 0x478ba2b54789236d, 0x47872ac1477e8d05, 0x477c49d8476bb1df, 0x47582a8f46de896e, 0x4671f475463682e9, 0x462964ca45f0ef63, 0x4561f2244548f547, 0x451619f54500fd84, 0x44faf3c844f83efe, 0x44c21984447a6e86, 0x43ff6b5d43900688, 0x438e611e435fc110], fw [0x56bd189e56a41da1, 0x5689ec0f56736d4c, 0x5656d21b564edd90, 0x5641dfa856343527, 0x5611589f560a072d, 0x55baafbd55aa9709, 0x558effb355679bd6, 0x54b010c55499dcff, 0x54737a89546e4ea2, 0x543f99cb542dbedd, 0x540ca1a653d117ca, 0x53ad734e5396763e, 0x535affe753349d71, 0x532fd96e531c212a, 0x5305a89353052324, 0x529c3dca52125572, 0x51f5892851ee5def, 0x51ebf2fc514d4d61, 0x513f40bd51251c7a, 0x511b850d50eff4f2, 0x50ed66b050d1d959, 0x50cdb3bd50ab76e3, 0x503e94cd4fece6c7, 0x4fd5a6394f866398, 0x4f0b85b54ecd4785, 0x4eb992f24e96ec84, 0x4e74fe784e455865, 0x4e38a9924de5e28e, 0x4d85106d4d600c2a, 0x4ce21d214cca33d3, 0x4c9f1c944c916787, 0x4c7b3d734c4f6cad], fw [0x5fa2c7165f76c413, 0x5f6f5b575f6aedf7, 0x5f542a9a5f47ca5a, 0x5f3da0da5ef8ff24, 0x5ed3a5585ec6d88c, 0x5ec29a425e7f2923, 0x5e6c341d5e56a6e2, 0x5e538c5d5e41befb, 0x5e024a805deb8c40, 0x5dd4e2965dc5e32d, 0x5db33d845d977aea, 0x5d05783a5cb20d86, 0x5c7280d35c026020, 0x5be9ff3a5bc1c316, 0x5b76b4375b685db3, 0x5a77474e5a564bfb, 0x5a547d9e5a3f6fc5, 0x59edf2c759ea3fe7, 0x59dfc3ab59c3dd71, 0x59ada35e59ac62f9, 0x59a0dfd159857c5c, 0x5924b82058f853eb, 0x58eb69b158b5eec6, 0x589fd17d589a1de5, 0x586af2e6581d0f72, 0x5801105357fc4e08, 0x57f9dbdb57e4e1a9, 0x57d4ed8c57ae8b16, 0x579f462957944d07, 0x5778e3b357732ddb, 0x574ccb65570bd040, 0x56d748e656ca8017], fw [0x691c078c68fc322c, 0x68f1136368e4c493, 0x68df145368bd3627, 0x68b8477168aa2a8f, 0x68709c986869a11c, 0x67f87ac067f7bad7, 0x67c6ddd96767289c, 0x676253e767376b5f, 0x6712874c670eb773, 0x66e9a1b766d5ed11, 0x66b273b0669de725, 0x665f651e6647895a, 0x65b040bb65224606, 0x65020bab64d9bdc5, 0x64b5d033648f6dbd, 0x6443b6f66442e562, 0x641e44a563c691e6, 0x63a1d126635736ef, 0x63507bec63110814, 0x6303ee3962ee1279, 0x62d2740062c54057, 0x629736916294fd42, 0x6270d41b62148677, 0x61f08aec61c5dab2, 0x61c386f361bd8f94, 0x6161c1266151c1a5, 0x60d35d6f60c8cc53, 0x60a83517608cb681, 0x6071d30c5ffbb15d, 0x5feb73395fe1e6f7, 0x5fde11be5fc7684d, 0x5fc31a885fbb8481], fw [0x7419c2b47413f7f4, 0x74058eb573ed957e, 0x73e8d35c73b56f33, 0x7362cb7973205f86, 0x73093d2272e296d0, 0x72b3c2d67288a7e4, 0x727682ad72514e48, 0x722759aa71f16dea, 0x717f4ee471576b57, 0x70fe8ad470d0dece, 0x70581b477052e2fb, 0x701d81366fe17393, 0x6f1987fe6e9527c5, 0x6e664f676e3ec230, 0x6e3517bc6e042de4, 0x6dfc0b9f6dc7d305, 0x6d75e4a86d53e270, 0x6d0c91896cd71617, 0x6cc737996ca19183, 0x6c949d916c8680af, 0x6c757e796c6e3b1b, 0x6c0c047e6c0802b6, 0x6bf95a956be4b54f, 0x6be074636bb93641, 0x6b955bee6b6ef978, 0x6b26a1276b1c81fc, 0x6b003eb16ae6790d, 0x6ae09f5d6ad1e250, 0x6acc683c6ac74a24, 0x6a6ff00c6a0bdba2, 0x69f7470e69642b2d, 0x69507ca3693dc8b7], fw [0x7cda16087ccfceab, 0x7ca96c357c837e8c, 0x7c73d8477c69ad04, 0x7c64e5b17c47cf67, 0x7c3e833b7c3b34ce, 0x7c0e8f417beba140, 0x7be1ac447bd2ae73, 0x7bc3dce07bbd2737, 0x7b7c9aff7b699325, 0x7b4642f47ad211ee, 0x7acbcf5c7ac3f50c, 0x7aa2ca8a7a9676fb, 0x7a7c68147a7a1c94, 0x7a5f121b7a207807, 0x7a1185547a117866, 0x79fc768c79eb15f0, 0x79c714c779679f92, 0x79401c877911b7d7, 0x78ebdbbb78dc0bb1, 0x78ccce1978cafa6e, 0x78c5794578794125, 0x782276ec78103eb9, 0x780fe2f87809ae30, 0x77e7350677ce3d3e, 0x77a536dd77a3d36a, 0x77590b107720a82b, 0x7710e67276abded5, 0x7687008a763cdc17, 0x75f25ed675cbfc60, 0x75ac86c275892178, 0x7577eec57553e1cf, 0x7475fbcd7451b8b6], fw [0x86dbf9ad86d101a3, 0x85dbed3885d3149c, 0x85a33e688592fc14, 0x856ada37854477c1, 0x84e41e3e84be0ae7, 0x84bdbbc884a3cc81, 0x849791158488aeca, 0x84790789840e98fb, 0x840b386783c5a438, 0x83bc525e83611c09, 0x830deab482a7cc8e, 0x82953f8e82811215, 0x82721e2782713e81, 0x825a68cb8213d249, 0x81b559718199e18f, 0x8199378981799761, 0x8137da038117c90a, 0x80feb2bb80e882d5, 0x80c4342980ad62e5, 0x80a0c02c80588cad, 0x80404f2f7ff7d322, 0x7fb8c9af7f8516be, 0x7f6915fd7f42b387, 0x7f3177477f249791, 0x7f23b9387f09bb2a, 0x7effd3167eda0475, 0x7eb335e87e83cd2f, 0x7e5d6ab97e418eca, 0x7db2d4797daf2246, 0x7d7841157d502c05, 0x7d2e9d047d0b6195, 0x7d0b256f7cdf18cf], fw [0x901f4d3f9013be68, 0x8fc75d598fbae8e1, 0x8f9af56b8f7f63e2, 0x8f70152f8f6176db, 0x8f559f0e8f3fbe96, 0x8e6b841d8e13cd2b, 0x8e0b2c748de610b6, 0x8dd316418dc9521c, 0x8dc5d58c8daf31e8, 0x8dab3e678d9bb195, 0x8d8000268d45f027, 0x8d2a4e918d26c897, 0x8d175ea28d155705, 0x8cf6a18b8ccb1591, 0x8c5d1e8e8c47eac8, 0x8c1e7dbf8c1e5182, 0x8c0fbdff8bee0c7a, 0x8bd39d3c8bd1efeb, 0x8bb5f0cc8bad3ac6, 0x8b6166648b42cb1a, 0x8b280e548b1062b8, 0x8ae4c4eb8ae16d94, 0x8aca22188a9ccbd0, 0x8a2802b88a25a434, 0x8a178b6d8a05f457, 0x8a05b38a89f6c021, 0x89be572d89b30434, 0x8956f1da89246374, 0x88e5226e87b75f33, 0x87ace9158774e8c4, 0x876591fa871f2aa1, 0x8700b66086f9bf96], fw [0x97952d1e978de7d3, 0x9784adcc9773a528, 0x976667a497407a19, 0x9737cc4497058bc7, 0x96f3ba8296e5c2b0, 0x96d9951e96a07761, 0x967ec77f967a14eb, 0x9675a54d964f42d7, 0x964c170a963ad450, 0x9625b49496145aba, 0x95edf84495dc6344, 0x95ba423195b4747d, 0x9597bf9b95906991, 0x958c1bcc956bc85a, 0x953b84dd9506a21e, 0x950204c5946f6e87, 0x9426b38593d53d76, 0x93bcd88b93a53bbb, 0x93a053b2939de3da, 0x937c48c69369d815, 0x933641bd93274bfe, 0x92ed135292e3c9f0, 0x92a96c59928eb5ff, 0x92816c9d92652406, 0x925da9c0923b8217, 0x92027a1f91b3007e, 0x91af02f7919ee13b, 0x91991d609176ceb1, 0x9160f2c4913d83b5, 0x9136d03f90f0a6ab, 0x90c32b7790661d90, 0x903fbb1a90299dcd], fw [0x9fffcb7a9fe467e1, 0x9fd969049fc4604f, 0x9f927b799ec961fb, 0x9eadc5d79e646f39, 0x9e5e1f009e55a7cb, 0x9e3f20f99debba68, 0x9dcfbb499d8e76a9, 0x9d55f3ee9d41d8d1, 0x9d3029e09d1b696d, 0x9d13eeef9c92d886, 0x9c6c76109c1ba8de, 0x9c108a9e9bf37255, 0x9be515a89be2c7d8, 0x9bc419299bbc6562, 0x9bb2fcb39b9f5b22, 0x9b8c9a3d9b6d0d99, 0x9b46ab239b3457eb, 0x9b1c09159b13aa59, 0x9b116bf99b0bbbb0, 0x9af46fb39ac5b46e, 0x9a4fd7999a258e9d, 0x9a165e7899f3c65e, 0x99c355ab995c788a, 0x99107c6199033b79, 0x98eacc2098e2f83e, 0x98ab3a51988e9e3e, 0x987a4dce986d3dbd, 0x986382219846db47, 0x97f9ce3497e2840c, 0x97dcaec497d3961c, 0x97bd08e597ba9104, 0x97b64c4e97b44a49], fw [0xa989a138a90339ea, 0xa8ea2e65a8af024d, 0xa86ae880a865e187, 0xa8465528a83f7f11, 0xa83f7223a80cdf27, 0xa7b78ff1a7a81960, 0xa75ccafda74e72f2, 0xa73fb194a7349481, 0xa7206c9ba711336b, 0xa70c9688a6e5c877, 0xa6d9bd71a6d53fff, 0xa6cee1b9a6bf1f18, 0xa6407e02a5fefaf6, 0xa5eef0eda5d5445c, 0xa5d534aaa5ba1e2f, 0xa5961343a57db197, 0xa53f4ec2a530a4de, 0xa52ccc99a504cfb8, 0xa4e28942a4d9e6c8, 0xa468cff8a44eef5b, 0xa3d2060ca3cd2f28, 0xa3bdd413a397719d, 0xa3972318a37b8967, 0xa2fe2e75a2ce6877, 0xa284b545a2456593, 0xa241f1b1a2230928, 0xa21f031da209cb66, 0xa1e368f0a1d89139, 0xa1b90e5da1937698, 0xa15fd6b7a138fe2d, 0xa0b501a4a09ae394, 0xa02f6070a024f6f1], fw [0xb1760408b13d9780, 0xb113f2ebb1093ac5, 0xb0ed9075b07c9e69, 0xb0701aaeb028135f, 0xaff4babcafe99b07, 0xafda79aaafb41734, 0xafad8b50afa6a530, 0xaf99c6dcaf7207b0, 0xaf4b15ebaf09a9cf, 0xaf091dcbaee0e5fe, 0xae81116eae06e8a4, 0xadeb7830ade0862e, 0xadd833cdadcea4b4, 0xadc658dfadb1d157, 0xad9ff669ad9affad, 0xad76c2b9ad5091ee, 0xad35d392ad14f35b, 0xad0fd42fad01c226, 0xacf4fd00aced158f, 0xacb1c6ecacadfbf6, 0xac96e72fac8f60ac, 0xac879980ac8111b8, 0xac2e0326ac05dd5b, 0xabe672b7abd75765, 0xabcd9e2daba1f518, 0xab7239c6ab4a0022, 0xab2a8cb1ab0deb89, 0xaafdc868aac8347a, 0xaab17849aa92df6e, 0xaa9079bdaa64e792, 0xaa5e0bc5aa3c88fe, 0xa9f1bc90a9ef778c], fw [0xba870c2bba5d11f3, 0xba36af7db9f02cd0, 0xb9bc3386b9aa7975, 0xb99753feb987f515, 0xb9840d3bb95daac5, 0xb94663c6b9200150, 0xb90387f9b8ef0a7c, 0xb8dd2583b8dc39d9, 0xb8c03abab8b2b15c, 0xb86bd85ab840e103, 0xb8325842b8262ab0, 0xb8165f5eb7f77eb2, 0xb7f604a0b7ebd5fa, 0xb7dc3110b7b8f052, 0xb7950bc1b76d7c98, 0xb7471a22b73ea15c, 0xb70695b7b6cb9fe5, 0xb685b528b684d59a, 0xb65d2d68b6495248, 0xb5af70ecb58bbdb8, 0xb56f3b2cb52bd65b, 0xb4e832f4b4bf8e25, 0xb4970d7db43a10d3, 0xb3e513deb3db4b91, 0xb3d2d8dab3d2148a, 0xb3c659d7b3868cc9, 0xb3602a53b34c0ecf, 0xb33aae5bb3378693, 0xb31273cdb2ebd685, 0xb2ad8856b292f45b, 0xb21fb5dab20650c9, 0xb186287bb17ca19f], fw [0xc2fc55b8c2efc9db, 0xc2ea0882c2780a3d, 0xc242764fc22a7efd, 0xc210ec0cc20d2143, 0xc1fbd9e5c1ba83a5, 0xc1ba3f48c1b6cad3, 0xc1a4b31ec18bd22d, 0xc17a4b49c12b7abc, 0xc10c98bbc106c6c3, 0xc0b98039c08692b4, 0xc0714790c06e8713, 0xc04b061cc048249d, 0xc0420b7bbfe0235c, 0xbfc23a58bfb9c0e6, 0xbfb9b3f8bf9ae57a, 0xbf8b2902bf5ac5cb, 0xbf1ff31ebf0ec77d, 0xbeff64ccbedbdec4, 0xbebae008beb9f369, 0xbe947d92be608481, 0xbe3a220bbdf121e2, 0xbde1c755bdc8ef28, 0xbdb3629dbd78c02f, 0xbd3a6b28bd31ab3a, 0xbd27b606bc27881a, 0xbc0b870dbc05ed33, 0xbbcb1ac3bbbcd188, 0xbb8cdee9bb8177f9, 0xbb544cedbb4733f8, 0xbb157662bb037bed, 0xbafdd75cbaf6d998, 0xbadd1977bac8228e], fw [0xca36c3f7ca2ef564, 0xca10c195ca106181, 0xc9f0b549c9e0f670, 0xc9b2ad54c96e3cff, 0xc8786f25c870e3c8, 0xc860f85bc84a8152, 0xc839e149c8325e09, 0xc8265303c812507e, 0xc80bfb93c80bb4aa, 0xc7e55234c7c5026c, 0xc788aec2c7622b54, 0xc72bb1fbc6ec7c72, 0xc6c619fcc678803c, 0xc647ac34c62f1ed4, 0xc60aa881c608bc5e, 0xc6054af6c602234e, 0xc5e24406c5a49e80, 0xc57e3c0ac5790e65, 0xc552abefc55173f2, 0xc5475d7fc545a971, 0xc52a781fc4e5f20b, 0xc4c2ec9ac469665b, 0xc461e07bc43f8d2a, 0xc42c08c1c41afe09, 0xc410c63bc4092ea6, 0xc3f49b93c3ed4240, 0xc3ea63c5c3c8f228, 0xc3af2ab9c38fe110, 0xc37e7cefc36f9eba, 0xc3697e9ac35b6ef9, 0xc359fffcc35660f8, 0xc32ffe82c3207ca7], fw [0xd276903bd274a5b3, 0xd2735123d24e433d, 0xd1e60978d1a24832, 0xd17be5bcd17bd8ce, 0xd0ec6b89d0d049e6, 0xd0869db9d0735f50, 0xd06b69d8d01632db, 0xcfd8b265cfb24fef, 0xcf507fb8cf2d1c2f, 0xcee7953fcee06963, 0xced40bb0cec3584b, 0xcec132c9cea00964, 0xce407988ce0fd0f0, 0xce0e95cfcdea52b8, 0xcde83359cdc3f042, 0xcda1c467cd932352, 0xcd839248cd816d5e, 0xcd5b0ae8cd3f03a4, 0xcd330849cd3288c2, 0xcd0ca5d3ccfb2c72, 0xcce65cb1ccb81bf2, 0xccb0117fcc995d6c, 0xcc84ff80cc7a3d17, 0xcc782224cc6c2739, 0xcc43162fcc388dd4, 0xcc3125b4cc251f4f, 0xcc18629acc0a13cb, 0xcbe25905cba56488, 0xcba1bf92cb926be4, 0xcb7e585ccb6f717d, 0xcb63e2a4cad0befa, 0xcacfdd0cca8c59d0], fw [0xdb9635c3db18dfef, 0xdb0a22e5dae383c6, 0xdad0a2cddac387ae, 0xdaaa4057daa2e80c, 0xdaa0d5f6da997e73, 0xda776d9fda67ca34, 0xda459c62da395a2e, 0xd9ff46eed94dd483, 0xd90585e4d8df236e, 0xd8b9eeb1d8aa9975, 0xd889d39ad877f1cd, 0xd875d04ed8527f06, 0xd845395fd833c20e, 0xd8183577d7c57c7c, 0xd7a1927dd78a6783, 0xd6fc067ed6d86a7e, 0xd6b373e6d68d1170, 0xd6613b5ad634c886, 0xd60e6610d60bec24, 0xd5eca9c0d5cd94c9, 0xd55f42bad536146c, 0xd535f13bd531a970, 0xd50ca273d50b46fa, 0xd4aca006d4a56817, 0xd483996ed464695e, 0xd43e06e8d43a2f13, 0xd402758ed3f2d56c, 0xd3df89edd3d82a51, 0xd3c8d241d387ebb7, 0xd3850111d36c4b6c, 0xd35e9e9bd3475bf2, 0xd345e8f6d28a699d], fw [0xe5b5fbede59b7655, 0xe58f9977e561266f, 0xe55d685ae54d1998, 0xe541dd14e4f277f9, 0xe45f6f87e448eb4a, 0xe441d012e3c4d4dd, 0xe38f5a23e375ce33, 0xe368f7ade3403c7c, 0xe32f692fe3071937, 0xe2ea1463e2e0b6c1, 0xe278104ee273da12, 0xe26b75fee251add8, 0xe221847ae1b48686, 0xe18b036ae176c4d8, 0xe15b3845e101a547, 0xe089542ee068864d, 0xe0270d09dfe54832, 0xdfcc0546df8c710c, 0xdf599cb6df05104e, 0xded1e66fdea6a336, 0xde7aec91de3c6683, 0xde235635de1af7ba, 0xde16040dde12ec3e, 0xde04e037dd97d772, 0xdd893bfadd7a2cd6, 0xdd5c85dbdd53ca60, 0xdcd35395dc8dfe42, 0xdc7c519edc641111, 0xdc48bfe1dc436f2a, 0xdc34e261dc26443a, 0xdc1de0dfdc062d8a, 0xdbf4529cdbbc964c], fw [0xef5b2b61ef4d0e7f, 0xef473b6eef36040c, 0xef34c8ebef26ac09, 0xee9c80d0ee6aa8ff, 0xee108200ee0e1d19, 0xedf08d40edec044d, 0xede5f2feeddb7d2f, 0xedc9b946ed862df9, 0xed852366ed6dd778, 0xed5ec0f0ed4c2722, 0xed477502ed38edb4, 0xed367ddced128b3e, 0xed101b66ec878830, 0xebd1c5a9eba74df8, 0xeb6864e5eb572e38, 0xeaff42e6eae1a31c, 0xead8e070ead37aae, 0xea6b34f2ea030e92, 0xe9d0a09ae9c237cf, 0xe9836379e952abfc, 0xe9418000e8e24cbb, 0xe8c68550e889af25, 0xe856e158e84d240c, 0xe7eda125e7e991a2, 0xe7bca597e7b206f8, 0xe794df11e76ffcc4, 0xe7613725e751e088, 0xe7454dcde732922a, 0xe73181b6e72b7e12, 0xe70698c4e6c75446, 0xe6981649e6923f03, 0xe5e084cae5ba2254], fw [0xf7d62287f77fcc17, 0xf7390fd1f70c4276, 0xf6f6a1f3f6cb763e, 0xf6c52ed0f6bf202c, 0xf6a4fcd9f69b9dcf, 0xf661a96bf658b222, 0xf61d3cd0f5f756c8, 0xf5c5a1c4f5a924a0, 0xf5917d19f582c22a, 0xf582b53cf58166f3, 0xf56bab4cf54083d9, 0xf51a762ff4e1a620, 0xf4bb43aaf4ac445b, 0xf4a4e008f485e1e5, 0xf482f4adf3ffe695, 0xf3af2436f3a70822, 0xf39d3db2f3806f5f, 0xf36e9471f3522cbe, 0xf322eb64f3214830, 0xf2f5128cf2ceb016, 0xf2cc17b6f2c5907a, 0xf2c046fdf28508a2, 0xf248f7c6f178ee97, 0xf172bfc1f16668c6, 0xf162c86df13c65f7, 0xf11886d6f1128e9d, 0xf0b2b1a5f0b02c55, 0xf0ad76a0f02cb6bb, 0xf020a142f00f063c, 0xf000cb20ef8e68e7, 0xef8534caef71b85c, 0xef675915ef5c6682], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff9ffa0, 0xffe41011ffdb5c99, 0xffbd9af1ff772647, 0xff6dde5eff52b831, 0xff477be8ff2c55bb, 0xff2c48cdfee24804, 0xfed3057ffeabc38b, 0xfe7edebefe48eb6b, 0xfe413a49fe06ac22, 0xfde7caf1fde4fd66, 0xfdda93d4fd7143d2, 0xfd6ef312fd5e1a99, 0xfd2e2996fd15b82a, 0xfcb39c68fc96c877, 0xfc706601fc56b877, 0xfc3c8f8cfc305601, 0xfc2bcb70fc184c75, 0xfb23ff63fb054400, 0xfac995c9fa9c26aa, 0xfa9a6a15fa733357, 0xfa30d7d6f9f50a05, 0xf9c265e0f9c0b2c2, 0xf9bfa5cff97f4e6a, 0xf976dae9f92ec85b, 0xf8e938d5f8e11ec3, 0xf8b92f62f89451da, 0xf879bb6bf8761cce, 0xf86def64f8645fa2, 0xf8410b81f81eaf06, 0xf80b7793f7e0e93a]]
def HTl7 : List ℕ := [fw [0xa24393a0a09f97c, 0x9caf5ec09a49376, 0x953f297093c1d05, 0x91f1f0f091d0090, 0x8fe9c8f08fd90ee, 0x8f99a0d08da6bc4, 0x8974af608591c51, 0x83f71c607dbf472, 0x78eb8e40768566e, 0x735bb1a07347ff9, 0x73368ff06c64af9, 0x699c15e064943f8, 0x616c2aa06070a53, 0x6051faa05f70273, 0x5885ef30566a2a3, 0x55e77fe052d3732, 0x51c632b0508ac41, 0x4f7312004bc2074, 0x4b7af01049cdc87, 0x48a244504853fdd, 0x46ecb56044868e0, 0x40a2cb403ab2bf0, 0x3259a2603084260, 0x2ff37b002e2a6bf, 0x2d8977e02bfe1d9, 0x2bfaaff02add198, 0x239869f0231f0ef, 0x22d004c0212610d, 0x1b65e0001af7037, 0x14562bb00c3ee03, 0xbb6e690089a54a, 0x49081300384287], fw [0x1622bb16160fc0b8, 0x15d34ab115ad2d68, 0x15839e7c157d9b0b, 0x1576ad67152e3919, 0x15220cdd1509925a, 0x14f2a86b14cc45f5, 0x1447bc4514300d0f, 0x141c69d113cf1332, 0x13b6d16613928e4f, 0x1329a8f512a96212, 0x1283ff55125aafa4, 0x121b4d7711f4eb01, 0x11dcd38c11cba6bb, 0x11ca93a711b519e9, 0x11039312108f4efc, 0x10695a3b0feea871, 0xfb672dc0f98f0e0, 0xf7bd6d10f53a8d9, 0xec5f6bc0eab28ce, 0xe4f6c480e0d6274, 0xe0008f00dd9a67a, 0xd8f7f200cd8bec9, 0xccbd4fc0cbca1d6, 0xc963f600c94b809, 0xc7059d40bd6bcdb, 0xbd3776c0bc2b8c4, 0xbbaea300b76a4bd, 0xb5903c80b4cda17, 0xb2149fc0ae9c6ec, 0xad34d060abe1874, 0xaa2a1190a6f16b4, 0xa3b7e800a3338db], fw [0x21174b0f21036a3a, 0x20f6cf0f20b65eda, 0x2078de6420332bb4, 0x202ca55820114c19, 0x1feae9a31fe195c5, 0x1fda1e2d1fbe0073, 0x1fadb63f1f933844, 0x1f79a9a41f08fab9, 0x1ee298431ed66c53, 0x1eb009dd1eaffcef, 0x1eaec1ce1e885f58, 0x1e62fb771dda312b, 0x1db3ceb51d83e097, 0x1d6588d91d555992, 0x1d42c2611cd8b9d3, 0x1cad459a1c508d63, 0x1c4edaac1c3f2cc6, 0x1bed1f041bddfd8f, 0x1b7427381b34f299, 0x1b2ea1961b04b279, 0x1ada257f1ac74773, 0x1a9f58931a52d953, 0x1a0ca4f519e581f8, 0x19bf1f8218ee07ac, 0x18e0157618b27c7d, 0x1859fd3d181ce14a, 0x1817e1d9179ba812, 0x174a83c917417eca, 0x16dd9d7e16a576f5, 0x167a0f34163832da, 0x1636232e16308a9c, 0x162efd9216283a05], fw [0x2d3f3add2d38a73c, 0x2d284c5b2d26afc3, 0x2d13ebda2d0b1be6, 0x2ce4b9702cc8b961, 0x2ca5995a2bfaaf72, 0x2baa4ee42ba8bd04, 0x2b88c0612b825a8e, 0x2b7fce6d2b71e8a5, 0x2b3ad4ef2b142b90, 0x2b019b1b2aca96ef, 0x2a98a9eb2a3b0e5c, 0x299c6ab2293795ba, 0x29233d3528b45311, 0x28932f02287ffe91, 0x280c8f0827f9c9e7, 0x27ef6f9827909329, 0x278c09c62777d2a8, 0x272cbe44271109f8, 0x26ec55f226eaa782, 0x26d9fbb326b33835, 0x269c9798267367e3, 0x2636344e261bef96, 0x2598d9402574a827, 0x254e45b12409bae7, 0x23fb27bc23e4a21a, 0x237d1c322322686d, 0x2312853522a1f1a2, 0x2286c37622771d7c, 0x2243743221e8d1fb, 0x21d03d59217e7b4c, 0x216e53342168fb67, 0x215c6ac22153a5af], fw [0x3a1abcc4395a109b, 0x38fcef3938bd8cba, 0x389d4e233888e31d, 0x386c8f7a38574b14, 0x383a205637f8efa9, 0x37bf0d2d37a7d07b, 0x3747555537384248, 0x36f8894b36d1dfec, 0x36994a9036889a8a, 0x3674c252365cebec, 0x364a776a35bcb2a1, 0x3572f7323569c828, 0x35673943354365b2, 0x350366f834f54a16, 0x3442da5e3415fa32, 0x34042cf033ed8aab, 0x33e0f82033d094e7, 0x33bec55933b03975, 0x3382c5e43316130f, 0x33140611330d3d23, 0x32e1294b32deb973, 0x32d52642329cc513, 0x324f9ffa31f00c25, 0x31bc84e4315393e3, 0x30fb2e1f303b7f2f, 0x301db0e5301ca3ad, 0x30128c4e300db70d, 0x2f7f53562f5650cd, 0x2f535ba82f2a21ee, 0x2ec477d92e68a529, 0x2df8d7a12d700d7a, 0x2d4ef5ba2d486c13], fw [0x44faf3c844bb5098, 0x4489fdcc447b4116, 0x446de25044641ceb, 0x4409d6a243f7d4b2, 0x43f0bd41434fc6fd, 0x434c3aa74320a228, 0x429101e4425549ac, 0x423276ae42327616, 0x4212ebc041c182ed, 0x418f627341804862, 0x4159e5ec414edee1, 0x412d7d4b4126b3bf, 0x40e09ce1409362f8, 0x40814c614075daed, 0x4051813c404f7877, 0x40494734402e94e6, 0x3fed3a7e3fa864cc, 0x3f6a46d33f610414, 0x3f59055a3f0ad4fe, 0x3e8efd0a3e64999c, 0x3e4537d53e3c8d71, 0x3e221d953e1ed55f, 0x3e19a9783dfabdcc, 0x3dd919b33dadc081, 0x3d549f6c3d5163e4, 0x3d2df60d3d1914b7, 0x3cc0bcca3c2e02ad, 0x3c0dfcca3bf9338b, 0x3b5160373aea9b93, 0x3ad1ad853a89e1b7, 0x3a7d342f3a56d1b9, 0x3a547ff23a4e4121], fw [0x5018fc244ff2e430, 0x4f979f4a4f73317e, 0x4f5df1754f0c1714, 0x4ecda0dc4e98103f, 0x4e7a10454e734555, 0x4e43f71c4e3f45d6, 0x4e2a3c304e27c747, 0x4e07b9cc4d36f476, 0x4d247e0a4d046610, 0x4cfbd6c24cdcbb8b, 0x4c9167874c6e7839, 0x4c675cf64c082ae8, 0x4bf7fed64bd03645, 0x4bc5a07b4b6ed8bf, 0x4b205f0d4b163cc1, 0x4ad757374a6fd2c7, 0x4a5a576e4a58ac78, 0x4a53ead34a1706e8, 0x49c96c954996ce0f, 0x4959249a494d20c7, 0x49391550491648cd, 0x490e3d1848cdd5b8, 0x48c1dbfb488e8ccf, 0x48756ff44838eb84, 0x4823b0e847cbb126, 0x4794a7ff47872ac1, 0x47787eb04777632e, 0x471dd79346e3ea1c, 0x46813ae8465e428b, 0x45e7247245dc18c5, 0x458087344522d0c3, 0x451619f544fba6dc], fw [0x5c7280d35c4b4ea8, 0x5c453dc95c1edb53, 0x5c0c01215bde5ec0, 0x5b904cb35b3915a3, 0x5ad2ca055a9ae3fd, 0x5a7c39a45a564bfb, 0x5a4984cb5a0fa76a, 0x59d6b6c159c93ee8, 0x59c56e285883a49c, 0x5878a13958451edd, 0x58251152581e757e, 0x581d0f7258011053, 0x57c3890957a9a7e8, 0x579a51b157732ddb, 0x56ebf7db56d7264e, 0x567f601e566b7a5b, 0x5641dfa8563ff867, 0x561995f156180bca, 0x55a76ce455836ba1, 0x54d1fbfd54ab9987, 0x5478fe335477c312, 0x546b3f53542dbedd, 0x5423870f53a84482, 0x53a2a1e4531c212a, 0x530f860352e9238d, 0x52a1bb175276b856, 0x526ad4135264dd68, 0x5263a247520a9016, 0x51ee5def51cd4479, 0x513e3b9050ca81c2, 0x508d9a4c503d2e2e, 0x503403ec501bda97], fw [0x67ebafc467b77003, 0x67a4d7796767289c, 0x675b1331671cd3a7, 0x66dfbfb766c634ba, 0x668509d0666ee672, 0x666d3e946647895a, 0x65e6df8065c7d6a8, 0x65b987ab65446a44, 0x6542886f651f6347, 0x651d51c86514edfb, 0x64b1364b649ed39d, 0x647ea7e5647d6cc4, 0x6456fd6063c63ae8, 0x6397c1e563826cbd, 0x637f0c40630adb72, 0x62a764c962973691, 0x6270d41b6251d14c, 0x623cecbc61d98301, 0x617350286151c1a5, 0x6095f2696082ac6f, 0x6071d30c6028f3af, 0x602184495feb7339, 0x5fc7684d5fa8b3ae, 0x5f8dbd8a5f5f2f5d, 0x5f23499b5efa5613, 0x5ef1a5035e812773, 0x5e6be29e5e5de1f9, 0x5e4cdad55e2291c4, 0x5e2156a35d45c91d, 0x5d4549965d161ae3, 0x5cf54df85ceb7e12, 0x5cd6300f5c7421eb], fw [0x778928357764a15c, 0x77590b1077470c6b, 0x7711e4e376f14afd, 0x76aad71d76735b21, 0x765bc28e7640ccbb, 0x763cdc1775f7962a, 0x75c8bcc1753be720, 0x74d3d642743e87b5, 0x73e3755f73888f07, 0x7364522773205f86, 0x7319da0b72bfb577, 0x72b35778728ad122, 0x7288d74172075d91, 0x7178f9da7150f896, 0x714480f0708de2d8, 0x708c1c297004da98, 0x6fc735e16fae421f, 0x6f83dc236f823e10, 0x6f63ff906f1987fe, 0x6f16350d6eefd297, 0x6ea3d4aa6e4d4371, 0x6e49f1cb6e042de4, 0x6da1826d6d5f2b73, 0x6d5a52816d01438c, 0x6cb9458a6c733192, 0x6bfbb1556bc21dee, 0x6bbbe3fa6b8b00fb, 0x6b1ce3b96aed22c1, 0x6ae363a169b68bef, 0x69b1f67969642485, 0x6964063d691846b8, 0x68ab2dec6844c397], fw [0x8518686f84f205f9, 0x84d97ff484a04b33, 0x847d14a0846df224, 0x840d7c3184082184, 0x83ed736783af0702, 0x832811f782fff5ba, 0x82daeb0c82c0f78d, 0x8218989381f804b6, 0x81f2361d817ef0f2, 0x817589418147a28c, 0x813d7fc08137c692, 0x811563328103a7f0, 0x80ebd4ef80b83587, 0x80b4189f804bd237, 0x80256fc17fe0082c, 0x7fa76c4d7fa129bb, 0x7f7a76587f6f2756, 0x7f6dec357e96d6fc, 0x7e7d69d37e4823b9, 0x7dcbe7617dbb8dc3, 0x7d97e43a7d3fab7f, 0x7d06ed3e7cd10b76, 0x7c82b6317c191572, 0x7bfc7ad37bf3f07d, 0x7bbd27377b9bef8c, 0x7b277fb37b1203ba, 0x7a11786679eb15f0, 0x79d4f8a379afa316, 0x7961979779401c87, 0x793b936d7902ede7, 0x782276ec77dbed04, 0x77bf2801778ad5df], fw [0x92ca74ca92237761, 0x920c5c0191f694a4, 0x91e76d6c91dd68e8, 0x91d7723d91d50265, 0x91a7600490d6a653, 0x909bcb4990661d90, 0x9063e541903fbb1a, 0x9037c6e690253859, 0x8fe5b1de8f9c8c4e, 0x8f933f398f6176db, 0x8f357d5f8ee5c653, 0x8edc577f8eb2033f, 0x8e9c80ae8e4fc476, 0x8e1ccdfc8d8c8a4d, 0x8d692ee98d42cc73, 0x8d26c8978cbbd09c, 0x8ca9894b8c8455c3, 0x8c69794b8bdc8e04, 0x8bb5cf688b786982, 0x8b4ac9388a89bc94, 0x8a7337868a68c76f, 0x89ab265089899bbd, 0x8984c3da897145c6, 0x891e2b6488948b78, 0x882ddeac881c47d1, 0x87e576e4875d24fb, 0x874dcaaa87379d7a, 0x872883f487111a17, 0x863e335c861e167f, 0x8619bde18617d0e6, 0x85fd3fdc85d3149c, 0x853c32c2851aef15], fw [0x9e5478ab9dfcb942, 0x9dc5c35b9d9233ff, 0x9d442eca9d1b696d, 0x9cb7de6b9ca6b00a, 0x9be833f99bab1169, 0x9b9a65ae9b8288ef, 0x9b6ed15f9b50f395, 0x9b2b44b49abf4dc1, 0x9ab1cf3e9a98eb4b, 0x9a7a378f9a47a929, 0x9a3bb44f9a1ffea4, 0x9a0d78d29a024b04, 0x99c012f5998bb9f4, 0x9976ef78996e6824, 0x994b6e01994ac8e4, 0x993bd3bd99033b79, 0x98d5b2c798c70f02, 0x98b7c195986616c4, 0x9833885e9825a5e9, 0x980bddd997f76caf, 0x97ba910497a28445, 0x9793971597795b48, 0x97689708975fefcb, 0x97374d3697361dde, 0x96e2b2af967a14eb, 0x965956cc9632f456, 0x95d95dfc9582d379, 0x9541dc749523070d, 0x951d949c94e83c20, 0x943ec14c93cbbe90, 0x93429e03931ad957, 0x93059f6c92d05647], fw [0xaad6314faa8f788e, 0xaa7fe141aa6b9ad7, 0xaa5e0bc5aa4d52db, 0xaa25a856a98d001f, 0xa95117b3a9371161, 0xa8df4473a8b8c22d, 0xa88dde95a87c58bc, 0xa85329a1a84dea9a, 0xa83f7223a80bdf57, 0xa7e57ce1a719f9da, 0xa67fa7d7a67d73b3, 0xa66837f1a604c133, 0xa55c6880a54913ec, 0xa545f53ea52c1c80, 0xa505d90fa4e8dba2, 0xa4dcb5cea4a93232, 0xa44b0c9da423cb20, 0xa4086cc9a3f13cba, 0xa3e20a53a3d92292, 0xa3c99235a3a5d48d, 0xa39b87a6a354610e, 0xa30dbaafa2f50192, 0xa2f1be9ca2e32676, 0xa2cb5c26a216f7a1, 0xa1ed795ba1d18586, 0xa1c4b299a1ad09b6, 0xa0edbf4da0e5e4fd, 0xa0bc77c6a0698ef3, 0xa01d28fd9fc9ff65, 0x9fc1b1319f927b79, 0x9f76fe679f00525f, 0x9ee2b21a9ed1c432], fw [0xb882026eb86c8d9f, 0xb8212b43b7e2e3a5, 0xb7d9200db7a253e0, 0xb71fa38cb6de631f, 0xb6b800a9b6305a56, 0xb6087307b5ee7105, 0xb5c6bddbb564fbce, 0xb4be709fb46c2d19, 0xb46b8f7bb4676ee9, 0xb3e21ecdb3da503a, 0xb3bbbc57b3b301b0, 0xb39661a3b34b661a, 0xb346622cb34410c6, 0xb32407cfb22eb931, 0xb225ec4db223c9fb, 0xb1e216b6b1ddb8df, 0xb1b75669b1b70f80, 0xb1a398a0b190ad0a, 0xb13d9780b0f888bd, 0xb0eb8eafb0e60773, 0xb0db04feb0c38d6b, 0xb0469250b0445c65, 0xb0325be5afda79aa, 0xafcdf5ebafb41734, 0xaf674962af267231, 0xaf0c6017aec6e433, 0xaebcac65ae79cbf4, 0xadf93225adf61edd, 0xadd49df2adc658df, 0xad9ff669ad1af990, 0xac84cae2ab8832a1, 0xab87b079aae38c03], fw [0xc20d2143c1e7c068, 0xc1e47524c1b6cad3, 0xc1a8abd1c19fc59e, 0xc1680db6c141d6d6, 0xc110318fc10e400a, 0xc10c1f7bc0f20ee2, 0xc0e0aeb0c05278df, 0xc04ce7f1c04b061c, 0xbfe0235cbfb9c0e6, 0xbfb9b3f8bfa1fbdc, 0xbf980496bf6070aa, 0xbf529f18bf3a0e34, 0xbf31a299bf28e13c, 0xbf1d0c60bedd0446, 0xbeda6bc4beb6a1d0, 0xbe8f14cbbe0473fd, 0xbe039125bdd678f9, 0xbd716f30bd676393, 0xbd17a642bd15aa73, 0xbcf18538bcf143cc, 0xbce23c83bc9d8927, 0xbc99868fbc5c472d, 0xbc420617bbe717c3, 0xbb9728a6bb8baa47, 0xbb68c9c5bb5a0e64, 0xbb0af862badd646d, 0xba84988fba5a633b, 0xba2055afb9d2f6f8, 0xb9bc3386b9b674ab, 0xb9840d3bb970a456, 0xb95daac5b8ba1a88, 0xb892f015b882b370], fw [0xcd27a13bcd24cc1c, 0xccf72eeacce4d04f, 0xccdac405ccb2740d, 0xccb1092ecc8c1197, 0xcc7e7cfccc6ca20e, 0xcc236b24cc0e2891, 0xcbfd08aecbecc175, 0xcbe66eeecbdc0e20, 0xcbb80334cafa957c, 0xcac0a401cab7a560, 0xca8c59d0ca1b1c0b, 0xc9e1568ec9c72f92, 0xc9bc1e5dc9ad867b, 0xc8ed477ec7f124a4, 0xc7c0d425c73f3b05, 0xc7272c84c7042f02, 0xc69b18c9c678b212, 0xc646e6e2c624f248, 0xc5f41ab7c5f40dc9, 0xc5eeca00c5be81bb, 0xc590ab54c57060b2, 0xc5681234c53dd24c, 0xc51627c7c4a73546, 0xc4875089c47bfda3, 0xc4559b2dc4419724, 0xc42c08c1c40daa59, 0xc360083cc34c7850, 0xc342a80fc32ee5f3, 0xc2ea5dd8c2ca8af3, 0xc2b0e0bac28a7e44, 0xc2780a3dc242764f, 0xc23cdf40c21c123a], fw [0xdb5ac8cedb48a014, 0xdb1da63edb0e2343, 0xdb0a22e5dae7c0cd, 0xdadb1742dad0a2cd, 0xdab8fd6edab1952b, 0xdaaa4057d9eccc64, 0xd9cf5976d907c158, 0xd9068637d8e15ee2, 0xd8e023c1d86fac3e, 0xd833c20ed82a566a, 0xd7d63bc1d7b67a9f, 0xd7307e3cd70a1bc6, 0xd639d914d60ed0c8, 0xd5a259d4d4aa9dbc, 0xd4843b46d4745180, 0xd45c7e58d3ccb04a, 0xd37e7e23d37281df, 0xd35be1edd3561dc6, 0xd3116a7bd2dcd080, 0xd2bb9c42d2366686, 0xd2332bacd22bacb5, 0xd21022fdd20b6e28, 0xd1b1353dd17bd8ce, 0xd11fb859d119742e, 0xd0fd3b5ed0d6d8e8, 0xd05fb352d04338d3, 0xcfff7f43cf9d1472, 0xcf6156c3cf5361e2, 0xceba1119ce80c2d9, 0xce6dc8ddce2f1808, 0xcdf44620cdf39405, 0xcd537142cd425c8c], fw [0xeb459fffeb456925, 0xeaff42e6ead8e070, 0xea8771e3ea571255, 0xea42cc59ea0d9c43, 0xe9b0a85be8a1df45, 0xe899fa2ee88e4232, 0xe8735118e82a3994, 0xe7f446fde7eda125, 0xe7e7ae5be7bcd631, 0xe7bc2451e7b206f8, 0xe7adc21ee779c118, 0xe73c719fe6f0db7b, 0xe6dd40e6e6cfbf79, 0xe6c0e9d2e678315c, 0xe634971ce602134d, 0xe5dbb0d7e54f9dba, 0xe50c5cdce4d9de1c, 0xe4ac9dcee477549f, 0xe472bad1e445c4eb, 0xe3186962e2d36f84, 0xe227dd24e210188a, 0xe1b6deefe1955de0, 0xe18b036ae1600e30, 0xe15b3845e14d3ca5, 0xe0e49a28e0678953, 0xe048e285e00bb29c, 0xdfe5093ddfc0ca29, 0xdea62481de866c8b, 0xdd5c85dbdcd83fd9, 0xdc92e482dc1de0df, 0xdc01925edbf4529c, 0xdbd12e21dbbc964c], fw [0xfa5ff6d9fa5164e1, 0xfa3a3a71f9a8ee42, 0xf98a5a5ff976ebfc, 0xf9629967f93c36f1, 0xf92ec85bf8c7a18c, 0xf7f26803f7d4c07b, 0xf7c47a30f7b96a8d, 0xf785f471f75f4b12, 0xf6bb179ff68ba752, 0xf62d7728f622414f, 0xf582b53cf48e7502, 0xf4310574f4048b75, 0xf3cf8caff3af2436, 0xf3806f5ff377ddc6, 0xf36e9471f2c33522, 0xf2c2a663f2a9f760, 0xf27694d9f1e3f8c2, 0xf19006b1f169a43b, 0xf141e5d4f11c440c, 0xf1133a41f0deda77, 0xf023647feff4a7c6, 0xefbf0f2fef987c48, 0xef9310fbee6c18cb, 0xee57bfcdee50d48d, 0xee44dc80ee0e1d19, 0xee05bf66ede18e7a, 0xedd8a3fcedb41ae9, 0xed8e6a67ed862df9, 0xed6bca7aed697eb8, 0xed3d6d27ed0afe03, 0xecf3c0d5ec1d1189, 0xec0415a6ebddc1f7], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffaf9333, 0xff9b4f67ff2c48cd, 0xff2b351bfef9474e, 0xfeaf75f5feabc38b, 0xfe75847afe3b2ba7, 0xfe221f34fe095ca2, 0xfdf42320fd89d569, 0xfd4178fafd3e80bc, 0xfd15b82afcf892a1, 0xfca75e60fc883f48, 0xfc869eb1fc6ab029, 0xfc50922efc48f4b2, 0xfc10773efbfef85e, 0xfbbd0f0dfb75b49e, 0xfb3961f6fae06dca, 0xfac25499faa11e20, 0xfa8d1b95fa86594f]]
def HTl8 : List ℕ := [fw [0xedb41ae9e9b0a85b, 0xe899fa2ee779c118, 0xe0678953dc01925e, 0xd3116a7bcf5361e2, 0xcbe66eeecac0a401, 0xc7c0d425c5f40dc9, 0xbfb9b3f8b4be709f, 0xa83f7223a1ed795b, 0x9be833f99a7a378f, 0x98b7c195872883f4, 0x861e167f83ed7367, 0x80256fc17c191572, 0x7b1203ba7a117866, 0x79eb15f072b35778, 0x7150f8966b1ce3b9, 0x65b987ab64b1364b, 0x647ea7e56456fd60, 0x63826cbd5f8dbd8a, 0x5bde5ec05a9ae3fd, 0x57c3890953a84482, 0x5264dd684f73317e, 0x4d36f4764a1706e8, 0x48cdd5b8402e94e6, 0x3f0ad4fe37384248, 0x2baa4ee420b65eda, 0x2078de641eaffcef, 0x1eaec1ce1cd8b9d3, 0x1a52d95316a576f5, 0x125aafa411cba6bb, 0xa24393a08591c51, 0x5885ef30508ac41, 0x4853fdd02bfe1d9], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff2c48cdfe3b2ba7, 0xfc869eb1f98a5a5f, 0xf785f471f75f4b12, 0xf582b53cf36e9471]]
def NB : ℕ → ℕ
  | 3 => 1
  | 4 => 1
  | 5 => 8
  | 6 => 29
  | 7 => 21
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 3 => 0x6bfcb8e9
  | 4 => 0x19c9702
  | 5 => fw [0xf2e2a36ccfd8b265, 0xade28cfd90662a7e, 0x60c028003ec14ae1, 0x1e1518a300525a59]
  | 6 => fw [0xf7e0e93a, 0xef5c6682e5ba2254, 0xdbbc964cd28a699d, 0xca8c59d0c3207ca7, 0xbac8228eb17ca19f, 0xa9ef778ca024f6f1, 0x97b44a4990299dcd, 0x86f9bf967cdf18cf, 0x7451b8b6693dc8b7, 0x5fbb848156ca8017, 0x4c4f6cad435fc110, 0x3a89e1b73425ea2b, 0x2c9111c122cc4baf, 0x1aaea5e41232724b, 0x8ea75d60051a5e5]
  | 7 => fw [0xfa86594f, 0xebddc1f7dbbc964c, 0xcd425c8cc21c123a, 0xb882b370aae38c03, 0x9ed1c43292d05647, 0x851aef15778ad5df, 0x6844c3975c7421eb, 0x501bda9744fba6dc, 0x3a4e41212d486c13, 0x2153a5af16283a05, 0xa3338db00384287]
  | 8 => 0xf36e947102bfe1d9
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 3 => HTl3.getD b 0
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl3 : List ℕ := [fw [0x122, 0x2000032020021202]]
def PTl4 : List ℕ := [fw [0x9b203008920, 0x200e831501903130, 0x223250088340006, 0x620301bd31500593, 0x3001b23340091315, 0x24203002120300, 0x20202003625100a8, 0x220001d33000a332, 0x500a635000a53500, 0x48342000525101b, 0x7203015432501c43, 0x1401b5330008a202, 0x11b33501ce31300, 0xe534001222030195, 0x21500db32500da32, 0x5014b20201203400, 0xec201013d215010, 0x9201008133500483, 0x4000d6251014a325]]
def PTl5 : List ℕ := [fw [0x346330018231504, 0xe1325020032601fc, 0x31604d632401f933, 0x6033620202e93030, 0x41a34004b931301d, 0xd325026f35000ff3, 0x6203d930301cd316, 0x1cc335060430501, 0xca326060130501c8, 0x32601bc32603ab33, 0x4072631405853160, 0x489315047e315018, 0x4326048020401bc3, 0x405a4b5405a2b54, 0x5d3360009f34107, 0xfa0407063060044, 0x260045c31506e431, 0x4045231606d83340, 0x14c33601a8360014, 0xa326043c315012db, 0x400dbb5300d2315, 0x4f9305042833105, 0xf0b43042531300ca, 0x34004d831604d531, 0x600ba316041a3420, 0xb631605a264005a, 0x931300dba0302d93, 0x14011c32602e9360], fw [0x5ea314048c36005, 0xd4316052134002e9, 0x30402bc326039524, 0x73936002b73360, 0x5b131500ad31601e, 0x7361029e33506ac3, 0x5005813140579342, 0x5a2650028a33502, 0x1c316057331600ad, 0x3150470202056c31, 0x30672360026f3600, 0x274325033220300a, 0x314055033606703, 0x6005af360054e334, 0x16233003a520105, 0x4531600943140194, 0x361048c30400a8a0, 0x4053631506d53600, 0x530316052f314062, 0xe360017a36100803, 0x130344304022cb03, 0xc360016e36101, 0x69361023c3360155, 0x3160152306038c21, 0x5041a26106777150, 0x4d5315012db15045, 0xe320034c315045f3, 0x4001943150691360], fw [0x4e2305044a35003, 0xa361044835006ba, 0x331058635006b331, 0x504fb350033a3160, 0x2ffa050059326039, 0x93260230360069b3, 0x25069031201bc306, 0x68e315053631401, 0x6a34003833360682, 0x33106ce240067a31, 0x600dbb4303043150, 0xd121500d021501b, 0xc305070630300163, 0x260287b150285b15, 0x646330058cb0105, 0x55314029c361033d, 0x3250327b14064931, 0x5028570401953130, 0x2d33150241a05058, 0x6303063931406313, 0x1402d9360016b331, 0x267361016931401, 0x663140706326015e, 0x3130241b25031233, 0x5046920203033260, 0x44a3040448304059, 0x5216016332002833, 0x2503123600226361], fw [0xe4314016235003, 0x60312008720501dc, 0x31604e2306048a31, 0x6048931604473150, 0x26336001ca31601c, 0x831600b631504e63, 0x36004b21601d6360, 0x40216048c35003, 0xa31304b2325008f, 0x2060075331043633, 0x600dbb5204213150, 0x58cb5206a726105b, 0x7340048f32603b73, 0x6100423140639313, 0x478335066d20203, 0xe2340046231501bc, 0x3030534330023030, 0x4001033103463600, 0x6a7340000831604e, 0x23040000313026f3, 0x4003d93050423326, 0x36236106d120606, 0xc3300402b030357, 0x7030320a04071131, 0x402663130327b050, 0x44a360044836003e, 0xc336006736002443, 0x1305b02060067305], fw [0x6c320305f1b0402, 0x4162005ed30505e9, 0x3040582315058131, 0x5052236105353050, 0x5343050422203057, 0x934001b633501623, 0x60041031401c2224, 0x5da32604f536101, 0xa3206058634004e7, 0x3410537316018f20, 0x6018c205052b3250, 0x703203072d30405a, 0x3260158315049bb, 0x506f020406ee202, 0x344305058832605, 0x8532603523400664, 0x314013a31403b531, 0x300cf325048e3610, 0x11631504fb360058, 0x6360000f26205353, 0x1605343260533326, 0x5e9305053132601, 0x3150377313054f, 0x20205ed304052d33, 0x6037433100f23150, 0x46636104d5314046, 0x3313054831505253, 0x6000e6335022cb54], fw [0x53631302c131306, 0x80340044731305a2, 0xb31006730402ad34, 0x2030b250051b3310, 0xa870503a836005f, 0x1b1505f0b1502303, 0x50677b500515a05, 0x4f9360027933105, 0x3400401b320635, 0x260026d346063b31, 0x5030036006393150, 0x17026102df26005d, 0xe361015d33506873, 0x260176324035bb54, 0x357b5401a920504, 0xb53130706305023d, 0x31601da324066433, 0x6031732600ad3140, 0x22e3150162340053, 0x4340021d31503033, 0x16048b31300a4350, 0x21c31500b631406, 0x3d31606323160320, 0xb540706304034c31, 0x301f631504643130, 0x5353600534360034, 0x731303da34005ed3, 0x60070f70505e9360], fw [0x726361004231505, 0x3530404473140154, 0x203061631300ad31, 0x3007a34600793160, 0x78326062ba05034, 0xc31406e636103123, 0x4035a31505fc313, 0x6d9341061ca0506, 0x1ba0407273250053, 0x31601c420203b926, 0x3b8260034b2050, 0x423316033b31405d, 0xd31302ad34003d93, 0x6003e32606a9361, 0x270323031330600, 0x19326031e325045f, 0x35003ed326031531, 0x404fb33003113250, 0x45f360032065001b, 0x34006be316072e3, 0x2600dbb5400dbb51, 0x67303056e33102, 0xec31505683130402, 0xb540401b5402e533, 0x10346350044a3030, 0x65636102d931503d, 0x9304070831607053, 0x2606f432602c5315], fw [0x3ea30503f9334, 0xd021302e930502, 0xc531400872600316, 0x334023030303e234, 0x2030b26003052610, 0x3d8325007f325034, 0x7314007631503463, 0x400e03250075335, 0x251201058cb5007, 0x2ab15000d36105f9, 0x34002db31603b431, 0x500c033605033260, 0x65331303b131500d, 0xbb4105b636005b43, 0x6004fb340072a704]]
def PTl6 : List ℕ := [fw [0x4c1371045130501, 0x79327031834202f2, 0xe3202cd360017932, 0x4015433003123120, 0x69371000b25000f, 0xa347017735000f93, 0x27032520501bf370, 0x13530601a6b2400, 0xc530604b7370030b, 0x31503e924001a4b0, 0x1012c30603edb640, 0xf031604e5a0103b, 0x5340026d370031b2, 0x601da36000a1360, 0x2a636003e624001, 0x4c30503653600512, 0x30702f4e03019933, 0x98b2404573040, 0x47d3050057371042, 0x330302d920600e63, 0x47004d3600025370, 0x116b50045d36101, 0x8cb52025ae0403c5, 0x7160154360015032, 0x703ff76200df3370, 0x150324028830401a, 0xb706008cb6303092, 0x2000083500344b51], fw [0x123b04014c37001, 0x1237001053500452, 0x726034b3160392b6, 0x104ff33400f37500, 0x1dfb310475b43042, 0xbb64000834001f22, 0x4001123050452b50, 0xf637102f4e5402, 0xb730302f2e540480, 0xb65029626101da34, 0x9236102f4e010, 0xd23170312205047, 0x8b15020b2040475b, 0x150098b0403c2250, 0x46db02006fb0600, 0x5370030c3060252, 0x2030451330025af0, 0x30489340042d3600, 0xceb5302be350046, 0xdb54024530504113, 0x5048e3400083371, 0x41c30400cab2404, 0x2d37002db350033a, 0x6600116b60031331, 0x5042b76500753410, 0x10c3170246204025, 0xa500023f35000bbb, 0x1304a42070282271], fw [0x35b330001631403, 0x1a240025a4000430, 0x3070214b15033630, 0x604a33700213b620, 0x3c3b130355370016, 0x326015437002522, 0x40036b37002f4105, 0x2f2105037631500, 0xd0323044e3400090, 0x305038120500a237, 0x15632502893150, 0x46d76502c1260025, 0xae120023a0400a93, 0x6000e52500141b50, 0x1ffb65039f37003, 0x3e270036236000eb, 0x270035637000b837, 0x1012027000cab040, 0x20135001f4b6501f, 0x4b61050220605173, 0x3100b037100f3b61, 0x47b71600ab37203, 0xb126000b734001bc, 0x240012137004a027, 0xa837102f4f030, 0x34531501e9b65012, 0x5b0401e8b2404043, 0x700138313035b340], fw [0x244250048e35001, 0x93336020e30402fe, 0x35003e927000fa34, 0x100bd20401793260, 0x30d3040480b2502b, 0x5260013bb64014b3, 0x504937610335240, 0x47bb16025226004, 0x91726039734102f4, 0x100025a505050a37, 0x4bcb430478b650, 0x3f83600475b6503e, 0xdb51004137103933, 0x15003c31304b5303, 0x128316027724001, 0x2632603b335004b0, 0x360046db64038832, 0x5047571304b0b430, 0x1233150037714018, 0x3610078305021fb, 0x1403833350024331, 0x25af12033e20402, 0x1ab6204113070150, 0x3260390660012c30, 0x504acb1604807260, 0xe8602049937004b, 0x73500217b2400173, 0x14011f30700df316], fw [0x125b5102f2f4300, 0x93a04032d2700045, 0x207042bb5203ce31, 0x60074334035f2500, 0x38e25003e625003c, 0xb31603c3713030a3, 0x400b9350047d327, 0x1da37004e6b2403, 0xc331504463600365, 0x30504ebb5402fb33, 0x3c0316042bb300, 0x1bd2500254b24006, 0x83140141b6001f72, 0x50043e2500153316, 0x4b0765022635101, 0x76371045130603b3, 0x3150088260003620, 0x503b723002ff3070, 0x16837004ec36100e, 0x523003ae31600563, 0x1400a23500143316, 0x15d31502c123001, 0x993270487b010483, 0x3040197312047871, 0x5039530504f33700, 0x20e3060196337047, 0x571502f8271004f3, 0x600141b5203ffb23], fw [0xa7314030b31401, 0x8cb6000c82500485, 0x317003d230023330, 0x40309270040db060, 0x157371019e260015, 0x3371048330704e57, 0x2604e376104eb640, 0x5304003d24001, 0x96317003c2300517, 0x3400414206027db5, 0x2003523100672050, 0x27db5104e6b0403f, 0x83350511a61030ea, 0x2030036004bdb65, 0x4bcb650275b5100, 0xe937003f132402f2, 0x102018cb540116a6, 0x1030b37001bf3040, 0x3eb31603e5336012, 0x4b0603d530602f2e, 0x5002e1b6001a5204, 0x9270031636000, 0xceb5003e0336006e, 0xb6002f2f5004a420, 0x301d132702b13050, 0x2af3050120250033, 0x7324016f27004c87, 0x61017531600f3a51], fw [0x48a36000fba0203, 0xa735002f4e500431, 0x25004193300027b2, 0x604e6b6501bf3060, 0x3f837004cea02046, 0xdb53043220505143, 0x401f636002f4e02, 0x11f30501c134001, 0x75371020b31603b5, 0x370050a34002f2f1, 0x200ee20200e52400, 0x442260025225004e, 0x8370051a72602bc3, 0x5003ca2700205317, 0x2c0360031e31200, 0x10b25016c34101e2, 0x314041e34602fb35, 0x2f2e42003d2700, 0xb3314003c270042, 0xbb50016437104163, 0x35003527102f2402, 0x2f4f5403fd35001, 0xf834702f2f5400bb, 0x7140352261030a30, 0x504eb76503843040, 0x2f240304f934000a, 0x937003a7303028ab, 0x14040e3150030271], fw [0x32c203005eb5402, 0x4331604bcb6101f4, 0xb640313316051ab0, 0x40002360002b3240, 0x393260019937002f, 0x450402f250400bd2, 0x300253040041314, 0xd030702a635000, 0x963060452b60023a, 0x3360352251000237, 0x1e9b6402c2b510, 0x47a250043e260025, 0x63400226371042c3, 0x4004e5b600047b06, 0x48b250047b2604, 0xb5304006fa01020e, 0x37002f4f0202f2f1, 0x3020e3050037b150, 0x24206006db40020, 0x3315051176501993, 0x6012f340041c305, 0x30a37000d030602, 0x4530401933150027, 0xb54043031604a020, 0x300d131404113060, 0x38731404e6b0304e, 0xbb64050837000672, 0x4041c3060423304], fw [0x1c4350008d34000, 0x50762051ab050266, 0x317008cb65042d30, 0x30481325021f3150, 0x2f240001bf30500a, 0x236001de371050e3, 0x270345316006fa02, 0x246270004876204, 0x763160475314039f, 0x34003623500320b5, 0x4f34001d93710, 0x2b1360035636002a, 0xf36001d637202333, 0x6004bb26003f8350, 0x217b230010b6504, 0xb0b520214b140450, 0x2060213b64038436, 0x1cf34100f3b010, 0x5430402b735002e, 0x1b25043e27002073, 0x17032e36002b5250, 0x21a750025c34002, 0xb830603e9260005e, 0xb2304a3360000e30, 0x503b336000237160, 0x1ffb6403a9315051, 0xab2601f462302453, 0x1703bc314045e336], fw [0x8972604bcb5102, 0x54b2301e4a0500ca, 0xb25025227000bbb4, 0x3016d340028e3600, 0x50a36000b237000a, 0x93040089b50005eb, 0x64020a307049d313, 0x4bca4104e6b0104, 0xfa37000bbb1503d8, 0x3400493b60048531, 0x600b6b650320b530, 0x320b510009260048, 0x3306025ae0204e92, 0x70006d76102b1370, 0x241316042d35002, 0xaf37001fd3610037, 0x715027c3270048b6, 0x5027b317004f3700, 0x48f31503ec315014, 0x232304c874004113, 0x4027434604ec341, 0x5e7650037b6500, 0x98b250489370026d, 0x3040393250033630, 0x4008cb4303893600, 0x3c4350022531601f, 0x535002f210302693, 0x26025ab140350350], fw [0x21c305037c35005, 0x12306019934000b6, 0x726009e20500f3b6, 0x502c031600df3140, 0x4d3500275b53044, 0x1314024437203752, 0x7001aba0401b7306, 0x2bc37002b931605, 0x5260025a10003eb, 0x31502f525004a026, 0x8536004f13600, 0x491b60021c37001f, 0x270032b37002183, 0x40009876201d2370, 0x2b0361023a31502, 0x14b060344b5201b8, 0x360015435000ceb4, 0x3047d30601753140, 0x2a13170406205030, 0x9260006530600b67, 0x2503cb3150044306, 0x422315003237004, 0xb7340008a3710064, 0x202047730404af34, 0x602f2f5204ac3150, 0x25531203c3314028, 0xbb04021f70402bc3, 0x4005f30504a7316], fw [0x25ab0504bf33000, 0xc5305046b2710065, 0x3070457370029d32, 0x600e876100cab650, 0x38d25002b6315012, 0x3b15010537004833, 0x3031337104fd225, 0x3fd33004a020502, 0xbc3600027b2303a2, 0x350028e35002f2e0, 0x100bbb6500b6b250, 0x4fa340002536001b, 0xa370037bb2402be3, 0x4046e3700136270, 0x47b101024035000, 0xe430400ce76501ad, 0x334024625004b0b5, 0x1f226002822700, 0x2d6361036fb14009, 0xb304028ab1300ca7, 0x6201053040136230, 0x2cd31604c036001, 0x8037104eb6600098, 0xb6500fbb54013624, 0x28830704b73300, 0x3e623000bb76102f, 0x4f14004131502b73, 0x7000f3b6002f2f04], fw [0x6336000d230700, 0xa930500d13070393, 0x24003c3b15014c30, 0x4042330501a32040, 0xfbb64031f336009, 0xb307049e31401167, 0x6504342060156b65, 0x1f5330031431601, 0xffb6001f5313049d, 0x32405143050141b4, 0x2026d360028b3610, 0x46e340013bb54014, 0x4b2500f6351048e3, 0x3035f23002f4b03, 0x4d30400f136004, 0xd727001e0370025a, 0xf15041530501de31, 0x400fb765025af020, 0x1dd3140168340048, 0x9360025ae1503722, 0x2100f137001db370, 0x3c130503be30405, 0x5342008537002f2, 0xf320275b50000925, 0x1f720401df7310, 0x535000fb640039, 0xb31043031504fa3, 0x4603ffb6002f2e52], fw [0x1b5360035331703, 0x51327012371503be, 0x3060317b0603ffb2, 0x502a8371035b3600, 0x4ae36003c1304051, 0x736000a135004293, 0x600098b2301bc270, 0x4b361022c32302, 0xc73710125b65034b, 0x3470147716030d30, 0x604e2304030c3050, 0x3fd3700081206004, 0x3160123b6503edb, 0x53002b32503edb50, 0x141765038e24001, 0xbc220050c2060037, 0x314008cb62047631, 0x5012d32604753130, 0x1cb37001bc230017, 0x7340013b7260234a, 0x5039536004a3305, 0x371305033d31601, 0x9c34002b13710156, 0x725040370602ae32, 0x300a234000253310, 0x2f2e0302e1b24017, 0xf606020f31202a43, 0x710214715007a270], fw [0x89b60005f30702, 0x5c37000bc24001c7, 0xb25043e23002f450, 0x502f2505042bb530, 0x1f7270042bb5100c, 0xeb5203c224001817, 0x6503b33700073312, 0x156b2501ee37002, 0x5af040168350024f, 0x314000536002de36, 0x1a52060511b010, 0x2e33710372346000, 0x9240024530600ba3, 0x70000230403c4360, 0x1a4b43038e26001, 0x22370000836004d4, 0x315020b206019930, 0x50144b6503953700, 0x35033002f450001a, 0x6b25005d32502f25, 0x4cd312026d305, 0x30b31601d0b0504, 0x8f314006722502d5, 0x371040db25032e37, 0x28830500463140, 0x1567260384370018, 0xcb2400df31501883, 0x70016d3300044305], fw [0x1f4b54018cb5000, 0xb5316051230400b3, 0x3160402b05038320, 0x40423360035f2600, 0x3c227000c320602f, 0x4f0401f4b6201e9b, 0x54050f3450009230, 0x4e2360025c36004, 0x7d304027c334011d, 0x20402f4e04035530, 0x5048e36000ba3400, 0x14e3700121303038, 0x435003b535005052, 0x7004a4206030a360, 0x33f260050331500, 0xae20701e9b6201e8, 0xb2500ad20600d222, 0x1004032401e4b250, 0xb93040192326030, 0xb371032b30604b23, 0x5046d6230307371, 0x355304002530504, 0xb0b6001dfb3500ce, 0xb6004df240048d20, 0x20147a0200653040, 0x316303014c306032, 0xb30503c223002453, 0x70219306018c765], fw [0x5436003be37001, 0xf472501e8762004b, 0x3140388326008031, 0x400ba36003da3170, 0x3c5b25034e36100d, 0x8315015d31702a33, 0x2303c130603be305, 0x220b150217b4302, 0x1fb1503533060351, 0x3060474202012c30, 0x40214b5404193700, 0x213b24021ab60031, 0x630500d1316021ab, 0x650475b140233350, 0x217b25014b30703, 0xbc371024d3500214, 0xb1601df6500213b6, 0x502e037001533700, 0x1f5340045735003a, 0x73040275b03009b3, 0x60376316046db51, 0x4d37001ffb5403, 0x713060316370016d, 0x37001a6b65038737, 0x1051f20201c77620, 0x1a4b650371307042, 0xa307036234000bb3, 0x14028a3120289314], fw [0x10b315021776204, 0xbcb31041530402b7, 0x3400203361011666, 0x1019331402b03710, 0x87350037637101e, 0x9b0201e8b6502632, 0x71020337101e4b65, 0x6530504ebb5003, 0x6e37100f731502c4, 0x314033aa0501dfb6, 0x5035536001ff7260, 0x3d2600356304003, 0xc2600353370020b2, 0x5035137000f1325, 0x475613032127000, 0x5f3040141b530035, 0x26100ba350051ab0, 0x60105360035f2700, 0x8534004a0204003, 0x26104a5305013bb, 0x6300e731600a2330, 0xc530700fb66000, 0x8a31402b237004c0, 0x304029d221042e37, 0x47561403533130, 0x3e032700e131602f, 0x4f5001c7b6504233, 0x70040434003c1370], fw [0x296271005437003, 0xad31300783040494, 0x3070220b65018cb5, 0x1021fb6503edb520, 0xc6206003c25001b, 0x534000b9360007f3, 0x3500eb206025ae05, 0x44032602aa36000, 0x3525103a0341009b, 0x303026cb2502d637, 0x1039e3710217b650, 0xe52600030251022, 0x3306039a27004303, 0x27042f31600dc325, 0x4b0760012632501, 0x2370011f3060392, 0x361031436002ecb6, 0x3a22003733710, 0x254b43011e31304b, 0xcb4101b730401593, 0x60021471403c5316, 0x35133004b0b5401, 0xd1307025ae1304b0, 0xb5104acb1503c3b1, 0x4021c3040254b250, 0x36537001f462403c, 0x4370012c37002f52, 0x401da35001f4b02], fw [0x11d203051830401, 0x6831503b33300126, 0x221042937004e562, 0x501a720600bd2700, 0x12f35004ebb51028, 0xab430027b0600cf3, 0x1402a836102b5270, 0x38e270004430702, 0xc124000a137000a4, 0x31504e6b0202c125, 0x15434004e5b650, 0x477370028bb1501c, 0xe370028ab1503c56, 0x1600b5324045e317, 0xc530403c7a0502, 0x56370040620302b5, 0x23004a4205040db2, 0x4014b31604c03050, 0xf1304030c31404f, 0x535001a4b0200973, 0x1403b837102b5240, 0x11d20501f223003, 0x1834001db3050335, 0x260027db54045132, 0x704a5306021f7150, 0x3ffb240336370027, 0xd640042d30404a53, 0x40275b54028f760], fw [0x2f527001a031503, 0x5b313041e34004e3, 0xb6001a4b0500f631, 0x402c2b54028b7610, 0x28a7610125a6102f, 0x2e5300d0303026cb, 0x65035134001e9b61, 0x1e8b23028676104, 0x7bb2500bd2500478, 0xb0401903140390b2, 0x103b536000672060, 0x2fa370031a250040, 0x537102837610511b, 0x5201d82600443316, 0x35f240027d76504, 0x66340015d3160517, 0x3700046315027576, 0x5019220603e53070, 0x335250047b316037, 0x1304047733600543, 0x5003e4371014b306, 0x254b6503b334004, 0xd531603c5b0603c3, 0xb0602b0351000031, 0x4011d270008e2060, 0x1e8b4000f1350002, 0xb32603db3710048b, 0x4002c12700259230], fw [0x44337102e1b5402, 0x2237004b53260518, 0x306046f32601df66, 0x4b736003f62600, 0x25a1050177360051, 0x830300e137003092, 0x3001c13500435371, 0x419340051735004, 0x6db520213b61026e, 0x3700027b25048330, 0x5035b37003563050, 0x28bb650218360028, 0xab6503ed000025c3, 0x30025f3700457360, 0x147602030924000, 0xb270024d37001b9, 0x316016f20601ce34, 0x1b6315036d3130, 0x30925004b0b4100b, 0x3315051230503283, 0x4002b130301ec370, 0x27db6403f834002, 0x75b64049731602b8, 0x37002d6351033e25, 0x1a476001f22500, 0x11f30401f4b6301a, 0x2335036031204193, 0x7102f2f0200e9335], fw [0x125b61048f31601, 0x3626002f2f530157, 0x3240451370046437, 0x1034d35002f2e120, 0x2f4e1404bdb0402f, 0x2e04024336001ec3, 0x36014b304025af05, 0x4bca6101ea31503, 0x9c313012f3140087, 0x37003e327004e676, 0x50b2502be3600, 0x25b317033523001d, 0xf33100e131502f2b, 0x32044f37100d0305, 0x4a53700048b2403, 0x2e3400047b2502be, 0x3700429304014d20, 0x202c276505143600, 0x18535001e4660025, 0xaf13016d35000003, 0x16048e3700478315, 0x1d331404e6b0504, 0x75315011626102f2, 0x1000336305042935, 0x1d131601342040, 0x4bda0200d1315011, 0xd20600c73500037b, 0x140475b1304e2370], fw [0x15306008cb6404, 0xe2350008cb610335, 0x27003efa0603eea0, 0x5022920501763140, 0x33ab1502b830504b, 0xb530103305047c3, 0x71021431503c3313, 0x1c1360035227104, 0x78615009c31502ec, 0x7620168303047561, 0x5045d37100937060, 0x25a4050471372025, 0x927003c371502582, 0x7004d53150089615, 0x514370003d25000, 0x3c240016d3600206, 0x315020533603b733, 0x104a330404893500, 0x320b54003524102e, 0x176202f2e1403fd3, 0x6002563500511b50, 0x30eb43046937103, 0x6b350050a350051b, 0x37003e6270028e34, 0x12460202c2b640, 0x302410089716031, 0x7b2600fd20203e62, 0x6002b631404f0230], fw [0x358370018426002, 0x8bb61034531400bb, 0xb1402b6317028ab1, 0x2044036000783070, 0x33160116b51045, 0xd35104c037003533, 0x40393230049a371, 0x24231604bca5100, 0xf6361004f350051a, 0x3260218370032076, 0x500b9370046e3500, 0x224340027db53048, 0xb202031630404193, 0x500275b52038e230, 0x23833502f2e0201, 0xc220602f4b5402f2, 0xb54013625003eb31, 0x401a4b0303623700, 0x35b35001b7370023, 0x335047bb0602f25, 0x201de30504b3220, 0x511b60050034704, 0xff3170403a0501f2, 0x2700213b0500e430, 0x5036b36001202040, 0x2263610225315012, 0x5a5101263240344b, 0x5402f2e430313314], fw [0x2733310511b5102, 0xf2f030344b640059, 0x3600289370044420, 0x2011230401472020, 0x4433140415306000, 0x83700392b15025ae, 0x30390b350383206, 0x2f2f1402f410403, 0x3ab6502f21040268, 0x346025ae1403e923, 0x2f2f42008cb050, 0x4acb0601bc260051, 0xab0304b536003653, 0x403c434004a4204, 0x2305009c31704, 0x820501ad307009c, 0x31403447650320b6, 0x40095316001a3360, 0xceb5400a6240000, 0x31500ceb51037bb, 0x25020331401b7305, 0x14317030d30505, 0x18370030c304032e, 0x350033a761039327, 0x1c1370030eb650, 0x2ad2300153315032, 0xb30051830502ab3, 0x70036fb1504b5305], fw [0x2f4400039276100, 0xa134002f24040475, 0x71403c3b540027b2, 0x4047b616039d2600, 0x36fb65017331504a, 0xb3700168360023e2, 0x603fd34001bc250, 0x297315030d30704, 0x683130441203030c, 0x30703c5b160116b5, 0x203c3b1603906500, 0x4f7a050434205006, 0x5303039530403393, 0x27028c3250063316, 0x28a712028830602, 0x56360047d3700040, 0x325028931603c226, 0x477360027a3060, 0x24204036b304021, 0x8350008535002c12, 0x2004f025002c2b50, 0x25c350036f76100, 0x4b3710236360050c, 0x270027e31501dd33, 0x500e527004513400, 0x4bca31012130601a, 0x920604dd37102ad2, 0x5000f3b6201d8270], fw [0x3ffb54012130500, 0x8a3150179325041c, 0x307028e370041936, 0x4db305027db500, 0x1a4b04007830600d, 0x304009e31601123, 0x600803150392b65, 0x1f53600390b6503, 0xedb3203b63700112, 0x303043420403a736, 0x2b130402af3040, 0x141b54034d370014, 0x1b510282206005f3, 0x602b736003a7370, 0x50b60031d36003, 0xedb5401ae20302b8, 0x304046e360013bb6, 0x5007437000903360, 0xa0250000a25101e, 0xb206003731504773, 0x5025af1404ec371, 0x2ad33102f250300, 0x6fb150280305002e, 0x3260150325032b30, 0x4037bb6500e43600, 0x176361007f316050, 0x34100e8b6002263, 0x14041537002f4404], fw [0xd4336038f25, 0x321320009b3050, 0x4236103db32600d, 0x232703d830600d13, 0x2703ed76501af340, 0x3d37104b537002, 0xf2e130044304042b, 0xb54021431400d032, 0x7024f33500377040, 0x46db500344b50004, 0x131604ec351032d2, 0x5003e925002df316, 0x3c371402f440504, 0xac71502f24050177, 0x370033b27002a637, 0x23337002b63160, 0x1f5370022334000b, 0xd260013bb60040db, 0x540320b52009c316, 0xb6325043e24000, 0x17371051eb0602a6, 0x304020c20602d634, 0x1035330500e43700, 0x25ae010351305021, 0xc36000a9326005eb, 0x530121304040db26]]
def PTl7 : List ℕ := [fw [0x334050023a4000, 0x265010025501000e, 0xa3000315040041e0, 0x20035703000db130, 0x3f020016620003, 0x9b2400326600033e, 0x410000b700016630, 0x15b250025f1300, 0x314050031f140035, 0x7720039b650047f0, 0x5002e670003e3700, 0x27604000de04002, 0x5f020033b6400347, 0x76000ab630028106, 0x38b42003310500, 0x36704002f1000006, 0xb60003db050030b5, 0x335020014b620, 0x14b610017606003, 0x5b7000261060038b, 0x6500251060035303, 0x9b630033e4300, 0x156060041e030045, 0xb3000426300016b2, 0x3ea7000147400, 0x37b420038a60004, 0x6b06001db70002ea, 0x61002ba700046b03], fw [0x2fb710025f5400, 0x2a703003fb700015, 0x100000d506001d62, 0x300246070038b750, 0x39b60001ab75002, 0x9a71003fb6000314, 0x6003bb260047f04, 0xb372003226000, 0x162400019b600039, 0x77600331040019b6, 0x50019b610003f030, 0x33f420041e65003, 0x7b750039a700036b, 0x76000eb400039100, 0x40e61002a30300, 0xd5000007b500038, 0x776002fa50000ea7, 0x3cb500018b650, 0x18b610035b76002, 0xaa6000401000026f, 0x150025f150036360, 0xaa30004670400, 0x3ba700034b75002a, 0x7500016670003777, 0x6003b34000363700, 0x35b030032b70004, 0x4607002f72300261, 0x3d7600036772], fw [0x3f04003eb6000, 0x16b4000335030033, 0xb510042a60002aa5, 0x21b650025e530, 0x3d303003b772001, 0xb61001ab7000426, 0x50003eb540020b64, 0x254030026f6500, 0x25f6500334040033, 0xf5300254040041e6, 0x1001db64001db610, 0x14100003eb26004, 0x3b50003cb320033e, 0x10001da500014b40, 0x3db76000eb7000, 0x1c10300467700022, 0x6210014b30003cb5, 0x4003e350000ab400, 0x1f6060046b05003, 0x34010012326001cb, 0x5300251030012605, 0x39b750017b7000, 0x38603000a3700035, 0x70500367600003a0, 0x40032b200001a300, 0x33e21002f603001, 0x704001bb61003bb, 0x54002eb700036770], fw [0x44b760045a2000, 0x42b43003f776002f, 0x3240024b750025f6, 0x2003c1050037b630, 0x3b7400033406002, 0x6505002e27000255, 0x5000de130039b71, 0x43b760042b6500, 0x30106000ea400031, 0xf040023a30002fa5, 0x10041b54003e7720, 0x12b74003d100000, 0xde14003d72700196, 0x40004b600031e65, 0x3d770004370300, 0x40e600026f02003c, 0x7650025f04000265, 0x34b620023b400, 0x6a70003bb76003, 0xd7030040e040026f, 0x610025f610026e60, 0x2a770000a35000, 0x3fb43003a3040004, 0xa70003b3500010b7, 0x42b300026e020, 0x25f030003e16004, 0x4603003d726003fb, 0x65003fa200045a50], fw [0x3c104003fb2000, 0x447270040101001a, 0x3600041e410040f0, 0x4001ba700001b650, 0x315010040e05004, 0x2b500047e060033e, 0x3200437270042776, 0x3fa40003772300, 0xb620019a600025, 0x1040031400001ab3, 0x27b2500117050, 0x25f12000d714004, 0x17650025b1400226, 0x40041e540038b40, 0x1f6070039b6100, 0x16b600003e03003f, 0xb75003a307000b60, 0x5002c60400407610, 0x416400002640001, 0x4b640045b430017a, 0x210045b500031106, 0x31e040045b6500, 0x2c100003bb700038, 0xb61003e770003eb7, 0x600381000041f610, 0x14b500008a60003, 0xdb260029605001b6, 0x40043b54003cb64], fw [0x3716000810000, 0x2ab4000163710006, 0x1000031f540046b7, 0x1000177600296030, 0x3b7500014b60001, 0xab740035b040045b, 0x7500007760028630, 0x2eb60003010200, 0x32a70002cb750025, 0xf630044100000660, 0x40027a21003fb100, 0x247250016a60002, 0xbb65003db600025f, 0x520019b640033f60, 0x41405002110000, 0x3ab04002d7030044, 0xb260033e64002462, 0x1002db50002ab620, 0x3d3040004b54002, 0x5e42002ab60000ab, 0x3000404010046772, 0x43b26001862300, 0x42b75002ba60000d, 0xe610018b640004b6, 0x200457760041b640, 0x31f150041105003, 0x53040029b2500254, 0x372500001b41], fw [0xa70000340600, 0x1000033505003a, 0xb070017603002db7, 0x42a70001ba600, 0x3fb620042a21002, 0x1b6100007040004b, 0x720009b650033f52, 0x45a400031f6500, 0x25e6000314040024, 0x3260008b420040f6, 0x1db620041f600, 0x363030042b60000, 0xa3600038b50000df, 0x30003106003eb23, 0x8b650032b3000, 0x1b750033e300021, 0x6250005770000de6, 0x40046b700023b700, 0x3db70001cb30003, 0x3106003db030000b, 0x720015605003cb51, 0x41104000477600, 0x2eb51002a3500001, 0xa400031e030010a5, 0x42a5000376500, 0x40f02001f100004, 0x31000006b6200121, 0x305003e750], fw [0x43360000a77600, 0x30b530025102002e, 0xa500033f43001b60, 0x30024b740037b400, 0x33e60003fa60001, 0x8370000df6400461, 0x315050022100, 0x9776000de0500, 0x26300027a710047, 0xf060042b62000437, 0x3e3400033f400, 0x71050006b72002, 0x6b0400376030036b, 0x30041501002b603, 0xdb43002fb6200, 0x2fb610008776002d, 0x625000aa50002eb6, 0x20025f4300414040, 0x41f51000eb65000, 0xdb15000d1000033e, 0x400031f61003a306, 0x2db750025e6300, 0xab43002db600022, 0x6050033f54000bb2, 0x6003670300363500, 0x77650006776003, 0x1e02000ab650031f, 0x20014a500009b43], fw [0xb6030037b6000, 0x2f604003a3030010, 0xb50003db04004670, 0x6000de03000eb750, 0x37a70002c606000, 0xdb650004a60000d1, 0x10033e42000d503, 0x3a7050022b0700, 0x4460600255000033, 0x40200311040033f6, 0x4000bb7600334030, 0x2a7400027b24003, 0x3e20000de5400196, 0x3000ab750031b14, 0x25b13001260600, 0x1db50002ea600041, 0x40600416600003e0, 0x50027603003e3300, 0xe7760009b75000, 0xd761002a37000117, 0x300331020040406, 0x45b60000de1500, 0x156040003f060042, 0xb700027a70003010, 0x3000c776000b7720, 0x45b610027b70002, 0x1a700036750001ab, 0x400032a500008b75], fw [0x21b500008b6100, 0x143400025f600036, 0xb700026e05001077, 0x6001f605000eb300, 0x1fa05000a340001, 0x2b54000df04000a7, 0x700041e64003b703, 0x12b760047e0300, 0x10a600035305000d, 0x1050017a710033f6, 0x1000df530032a600, 0x3eb700003401003, 0x35040016660003c1, 0x600311000001a50, 0x2b6210015b7100, 0x42a300001a60003a, 0xb060026361002650, 0x60025506002bb640, 0x14a700023b60003, 0xb303003a7030016b, 0x300043b40002ea21, 0x2fb60002ab6400, 0x2e10000171000018, 0xb400036b600033f6, 0x50010b65000d4010, 0x41f03000ba70002, 0x6500002fa700004b, 0x610029b240015603], fw [0x36b250025e1300, 0x1fa21002aa70001b, 0x605002fb64000ab7, 0xa600033e310, 0x3ab030040501002, 0xeb61000ab500040e, 0x2000ba21003e740, 0x25e140026f6000, 0xd50400386210015, 0xa710012603004670, 0x5000a7500015b260, 0x8a40003d705003, 0x4b640033f500014b, 0x24000bb720012727, 0x16a20000d40500, 0xdf1400411060011, 0x72700117060014b6, 0x5003a704000ab620, 0x166500010b75001, 0xdb40004010600331, 0x3001d7400032b60, 0x162700018a6000, 0x35b050033f510033, 0xb530033b500018b6, 0x3e060037a400, 0x162200038b70001, 0x272600162300041f, 0x500026f05002b605], fw [0x29a700016a5000, 0x3a7070045b400042, 0x1000047e04001777, 0x20041e400041f410, 0x187250041f02000, 0xd314001ab5400253, 0x12001da40002d704, 0x14b75002772500, 0x1bb620035360002b, 0xb6000167710032a3, 0x3bb0300031010, 0x1ab760002106001, 0x9b540039b620025f, 0x42003b3600019621, 0x15772002460300, 0xd4060038a500003, 0x5000019b62001bb7, 0x18a700030b520, 0x3e7300038b64001, 0x47760025f320018b, 0x540023a700021704, 0x41f540000b0500, 0x45a700018b62003c, 0x10200127230033f6, 0x200066030037b640, 0x33f410040400003, 0x7b610012b26000e2, 0x400041505003fa70], fw [0x2d1000042b4000, 0x14b700019b720031, 0x5060041b500047f0, 0x300136500033f300, 0x22606002a100002, 0xea510007106001b7, 0x76000ea20003bb25, 0x186240025e1200, 0x33f320041f640035, 0xa700041401001a72, 0x70042a400021a710, 0x1b1000018b72002, 0x1b62001db420037a, 0x500047500000a330, 0x3d7040001b6000, 0x33e620020b650017, 0xb71000eb20001eb6, 0x5000de4300353700, 0x41e50001ab60002, 0xea700035760000eb, 0x60001db650019776, 0x11100002932300, 0x26e610025e61000a, 0xb600021a60000350, 0x600357040010b600, 0x2b1000043760003, 0x9b70001cb5400187, 0x760015b760001a70], fw [0x14b63004740000, 0x20b7500371000036, 0x3040003400001eb7, 0x5000d106001db750, 0x8b600023b50001, 0x1704000a7600024b, 0x54002c6070004703, 0x33b52003fb6400, 0x3fb6100415040008, 0xa50002ab500024b7, 0x60001a20001cb640, 0x23b200027605002, 0x17760023b61001da, 0x60001c1050025100, 0x3e100002077600, 0x3eb25001f7270029, 0xa21003c103001e77, 0x600226030021b600, 0x36a70002fa60001, 0xd776000ba7100166, 0x400025e640023a50, 0x33101003cb5300, 0x41500001bb720012, 0xb730041f65000477, 0x1ab26003fa300, 0xde650035770002, 0xa3400040500001c7, 0x650013b600040f61], fw [0x24b260025e1500, 0x16a40002a7600038, 0xb62002ab650023b7, 0x10045b6400255020, 0x25e05001da70002, 0x9b540045a600036b, 0x400335060037b62, 0x1f6030018b6300, 0xbb710029b260025, 0xf640001b500004b5, 0x23b300015a210, 0x24606000df15001, 0xc10400247270025e, 0x300411010043b75, 0x25e620042b6400, 0x32b500042b610046, 0x30400181000003f1, 0x60001b200027b540, 0x237760031e14003, 0xbb40000d5010041b, 0x510028b540025b43, 0x8703003510000, 0xb1000027b260027, 0x1000034b630038a7, 0xdf13003b7600, 0x26b150025b15002, 0x6e03000df020021b, 0x7200247260029100], fw [0x3e3600028b6400, 0x23a6000463030008, 0xb40003fa10002810, 0x5000de02002fb700, 0x32b400002660000, 0x1b700027b7600126, 0x4000d103003a305, 0x26b650025b6500, 0x33000003eb500029, 0x7720026101003b10, 0x2510100197230, 0x36100000de60000, 0x1b64000410000255, 0x30002610000df60, 0x45b70003fb4000, 0x2620001bb600000, 0xb610029b70002eb7, 0x10025e540031f600, 0xdf54000b606000, 0x7030003e04002bb, 0x540039b640028765, 0x43b60001ab7300, 0x3eb30002cb760027, 0x772002eb50003fa5, 0x2bb620040b600, 0x2ab240026761000, 0xaa600025761000a1, 0x26e150019b63], fw [0x2b624003a10000, 0x2cb26002e6040025, 0xf050026105002c60, 0x50025105002d7600, 0x2db760006b65002, 0xbb700025f53002bb, 0x720033f20000df61, 0x2ab70001760400, 0x33e5200376210042, 0x2300031e600008a7, 0x45b20002ab750, 0x3c101003bb24004, 0x67030033e53003bb, 0x50000bb700041100, 0x2c727000de5300, 0x18b7000126070029, 0xb760033400000ea6, 0x10703002b7760, 0xd4030006a60000, 0xdf65000d4040011b, 0x700031e610026401, 0x25401001db6300, 0x3b3700004b70002a, 0x776002b7250018b3, 0x19b700040f030, 0xeb500004b65002, 0x5e52003d32600463, 0x600241000021b70], fw [0x2f7760006b7000, 0x47e05000eb610026, 0xb6100255040001b3, 0xdb1400246050, 0x43b700025b12002, 0xe776004460500264, 0x500264000025405, 0x25f140014a6000, 0x1d340002d727002e, 0x6500030b32000ab6, 0x4000ab61003fb630, 0x396030030b54000, 0x9b6400254020039a, 0x500015b70002ab03, 0x1a7600027b7100, 0xa740002e6030033, 0xf310031f030016a3, 0x3eb240037a600, 0x10100000d505002, 0xf724002fb24001f2, 0x50031e640003f05, 0x8b640025e3200, 0x66050041400003c, 0xb52002fb650026f0, 0x30033f2100281040, 0x2ea71002b604002, 0xeb65001db60001a1, 0x42b410041e60], fw [0x31e540031e0500, 0x2732500257120041, 0x5060038b600007b6, 0x7050033e500, 0x1c1060033e63003, 0xfb5000405060025e, 0x400191000042250, 0xdf63004460400, 0x30b6400317610016, 0xa700033100003010, 0x50003100002bb610, 0xe6400031e15001, 0x6b700039a6000264, 0x600254060016b50, 0x45b63003b77000, 0x2ab6100217030037, 0xb500000b600047e0, 0x20032a200008b700, 0x31f64002fb75001, 0x5a70001626000307, 0x65003d360002c603, 0x29b230033e5100, 0x2eb750043b740042, 0xb630024624000aa7, 0x2db2600463700, 0xd104003ab05004, 0x63050033e650031b, 0x15000d400003d305], fw [0x29b710006b6100, 0x3e020034b650033, 0xf63000de630026e6, 0x50025e650047b060, 0x23a200029604002, 0x26070027606003a7, 0x60033e610033f10, 0x396040036b5000, 0x45a30000a7300033, 0xb320030104002210, 0x2000ea50001cb500, 0x2a360002d360001, 0x7a700033b54000b6, 0x40028b500031401, 0x1d100001760500, 0x10b620025e430019, 0x6050040f05002972, 0x30004b640041f400, 0xdf050046b04001, 0xab50002fb50001db, 0x300035b60003fb30, 0x187700031b6500, 0x1b40001f6040047, 0x1000033500003110, 0x100162500026e040, 0x39b500031f05000, 0x1b610032a40003bb, 0x60003e7600010a70], fw [0x4b40, 0x37b65003376500, 0x8b620019a700040, 0xe03003d3700036b2, 0x60033e540025e020, 0x315000008b50004, 0x1e510038a400046a, 0x70002e250003eb40, 0x2fb630047f0200, 0x335010026f040024, 0x604000aa40000bb0, 0x500296060034b430, 0x35b26000df43003, 0x11050018b500037b, 0x7000035010012b75]]
def PTl8 : List ℕ := [fw [0x5000000e5000, 0xe6300001000000, 0xe510000e650000f3, 0x10000f210000f200, 0xe520000e53000, 0x400000000000005, 0x60000b520000101, 0xf300000f3200, 0xe620000f620000, 0xf410000e310000f5, 0x1030000f510, 0xb530000b50000, 0xf6100005040000f, 0x650000e420000402, 0xf64000040300, 0xe2000001020000, 0xf430000e600000f4, 0xe400000f540, 0x5050000f52000, 0xe3000001060000f, 0x600000e640000e32, 0x406000050300, 0xb5100004040000, 0xf530000e10000040, 0x10000e2100001040, 0xf420000405000, 0xe410000b6400001, 0x500005020000e43], fw [0x7650, 0xe540000501000, 0xf630000e610000f, 0x100000b320000b54]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 2496 (Sgen 2496 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_3_0_3 : span (Z 3) 3 0 = true := by decide +kernel
theorem z_3 : span (Z 3) 3 0 = true := h_3_0_3
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_12 : span (Z 4) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_24_12 : span (Z 4) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_36_7 : span (Z 4) 7 36 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_19 : span (Z 4) 19 24 = true := @span_join (Z 4) 12 24 7 h_4_24_12 h_4_36_7
theorem j_4_0_43 : span (Z 4) 43 0 = true := @span_join (Z 4) 24 0 19 j_4_0_24 j_4_24_19
theorem z_4 : span (Z 4) 43 0 = true := j_4_0_43
set_option maxRecDepth 1000000 in
theorem h_5_0_12 : span (Z 5) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_12_12 : span (Z 5) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_24_12 : span (Z 5) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_36_12 : span (Z 5) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_48_12 : span (Z 5) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_60_12 : span (Z 5) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_72_12 : span (Z 5) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_84_12 : span (Z 5) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_96_12 : span (Z 5) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_108_12 : span (Z 5) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_120_12 : span (Z 5) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_132_12 : span (Z 5) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_144_12 : span (Z 5) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_156_12 : span (Z 5) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_168_12 : span (Z 5) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_180_12 : span (Z 5) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_192_12 : span (Z 5) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_204_12 : span (Z 5) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_216_12 : span (Z 5) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_228_12 : span (Z 5) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_240_12 : span (Z 5) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_252_12 : span (Z 5) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_264_12 : span (Z 5) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_276_12 : span (Z 5) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_288_12 : span (Z 5) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_300_12 : span (Z 5) 12 300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_312_12 : span (Z 5) 12 312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_324_12 : span (Z 5) 12 324 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_336_12 : span (Z 5) 12 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_348_12 : span (Z 5) 12 348 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_360_12 : span (Z 5) 12 360 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_372_12 : span (Z 5) 12 372 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_384_12 : span (Z 5) 12 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_396_12 : span (Z 5) 12 396 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_408_12 : span (Z 5) 12 408 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_420_12 : span (Z 5) 12 420 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_432_12 : span (Z 5) 12 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_444_12 : span (Z 5) 12 444 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_456_12 : span (Z 5) 12 456 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_468_12 : span (Z 5) 12 468 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_480_2 : span (Z 5) 2 480 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_72_24 : span (Z 5) 24 72 = true := @span_join (Z 5) 12 72 12 h_5_72_12 h_5_84_12
theorem j_5_96_24 : span (Z 5) 24 96 = true := @span_join (Z 5) 12 96 12 h_5_96_12 h_5_108_12
theorem j_5_120_24 : span (Z 5) 24 120 = true := @span_join (Z 5) 12 120 12 h_5_120_12 h_5_132_12
theorem j_5_144_24 : span (Z 5) 24 144 = true := @span_join (Z 5) 12 144 12 h_5_144_12 h_5_156_12
theorem j_5_168_24 : span (Z 5) 24 168 = true := @span_join (Z 5) 12 168 12 h_5_168_12 h_5_180_12
theorem j_5_192_24 : span (Z 5) 24 192 = true := @span_join (Z 5) 12 192 12 h_5_192_12 h_5_204_12
theorem j_5_216_24 : span (Z 5) 24 216 = true := @span_join (Z 5) 12 216 12 h_5_216_12 h_5_228_12
theorem j_5_240_24 : span (Z 5) 24 240 = true := @span_join (Z 5) 12 240 12 h_5_240_12 h_5_252_12
theorem j_5_264_24 : span (Z 5) 24 264 = true := @span_join (Z 5) 12 264 12 h_5_264_12 h_5_276_12
theorem j_5_288_24 : span (Z 5) 24 288 = true := @span_join (Z 5) 12 288 12 h_5_288_12 h_5_300_12
theorem j_5_312_24 : span (Z 5) 24 312 = true := @span_join (Z 5) 12 312 12 h_5_312_12 h_5_324_12
theorem j_5_336_24 : span (Z 5) 24 336 = true := @span_join (Z 5) 12 336 12 h_5_336_12 h_5_348_12
theorem j_5_360_24 : span (Z 5) 24 360 = true := @span_join (Z 5) 12 360 12 h_5_360_12 h_5_372_12
theorem j_5_384_24 : span (Z 5) 24 384 = true := @span_join (Z 5) 12 384 12 h_5_384_12 h_5_396_12
theorem j_5_408_24 : span (Z 5) 24 408 = true := @span_join (Z 5) 12 408 12 h_5_408_12 h_5_420_12
theorem j_5_432_24 : span (Z 5) 24 432 = true := @span_join (Z 5) 12 432 12 h_5_432_12 h_5_444_12
theorem j_5_456_24 : span (Z 5) 24 456 = true := @span_join (Z 5) 12 456 12 h_5_456_12 h_5_468_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_48 : span (Z 5) 48 144 = true := @span_join (Z 5) 24 144 24 j_5_144_24 j_5_168_24
theorem j_5_192_48 : span (Z 5) 48 192 = true := @span_join (Z 5) 24 192 24 j_5_192_24 j_5_216_24
theorem j_5_240_48 : span (Z 5) 48 240 = true := @span_join (Z 5) 24 240 24 j_5_240_24 j_5_264_24
theorem j_5_288_48 : span (Z 5) 48 288 = true := @span_join (Z 5) 24 288 24 j_5_288_24 j_5_312_24
theorem j_5_336_48 : span (Z 5) 48 336 = true := @span_join (Z 5) 24 336 24 j_5_336_24 j_5_360_24
theorem j_5_384_48 : span (Z 5) 48 384 = true := @span_join (Z 5) 24 384 24 j_5_384_24 j_5_408_24
theorem j_5_432_48 : span (Z 5) 48 432 = true := @span_join (Z 5) 24 432 24 j_5_432_24 j_5_456_24
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_96 : span (Z 5) 96 192 = true := @span_join (Z 5) 48 192 48 j_5_192_48 j_5_240_48
theorem j_5_288_96 : span (Z 5) 96 288 = true := @span_join (Z 5) 48 288 48 j_5_288_48 j_5_336_48
theorem j_5_384_96 : span (Z 5) 96 384 = true := @span_join (Z 5) 48 384 48 j_5_384_48 j_5_432_48
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_384_98 : span (Z 5) 98 384 = true := @span_join (Z 5) 96 384 2 j_5_384_96 h_5_480_2
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_0_482 : span (Z 5) 482 0 = true := @span_join (Z 5) 384 0 98 j_5_0_384 j_5_384_98
theorem z_5 : span (Z 5) 482 0 = true := j_5_0_482
set_option maxRecDepth 1000000 in
theorem h_6_0_12 : span (Z 6) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_12_12 : span (Z 6) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_24_12 : span (Z 6) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_36_12 : span (Z 6) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_48_12 : span (Z 6) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_60_12 : span (Z 6) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_72_12 : span (Z 6) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_84_12 : span (Z 6) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_96_12 : span (Z 6) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_108_12 : span (Z 6) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_120_12 : span (Z 6) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_132_12 : span (Z 6) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_144_12 : span (Z 6) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_156_12 : span (Z 6) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_168_12 : span (Z 6) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_180_12 : span (Z 6) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_192_12 : span (Z 6) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_204_12 : span (Z 6) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_216_12 : span (Z 6) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_228_12 : span (Z 6) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_240_12 : span (Z 6) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_252_12 : span (Z 6) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_264_12 : span (Z 6) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_276_12 : span (Z 6) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_288_12 : span (Z 6) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_300_12 : span (Z 6) 12 300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_312_12 : span (Z 6) 12 312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_324_12 : span (Z 6) 12 324 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_336_12 : span (Z 6) 12 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_348_12 : span (Z 6) 12 348 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_360_12 : span (Z 6) 12 360 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_372_12 : span (Z 6) 12 372 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_384_12 : span (Z 6) 12 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_396_12 : span (Z 6) 12 396 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_408_12 : span (Z 6) 12 408 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_420_12 : span (Z 6) 12 420 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_432_12 : span (Z 6) 12 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_444_12 : span (Z 6) 12 444 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_456_12 : span (Z 6) 12 456 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_468_12 : span (Z 6) 12 468 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_480_12 : span (Z 6) 12 480 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_492_12 : span (Z 6) 12 492 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_504_12 : span (Z 6) 12 504 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_516_12 : span (Z 6) 12 516 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_528_12 : span (Z 6) 12 528 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_540_12 : span (Z 6) 12 540 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_552_12 : span (Z 6) 12 552 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_564_12 : span (Z 6) 12 564 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_576_12 : span (Z 6) 12 576 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_588_12 : span (Z 6) 12 588 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_600_12 : span (Z 6) 12 600 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_612_12 : span (Z 6) 12 612 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_624_12 : span (Z 6) 12 624 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_636_12 : span (Z 6) 12 636 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_648_12 : span (Z 6) 12 648 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_660_12 : span (Z 6) 12 660 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_672_12 : span (Z 6) 12 672 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_684_12 : span (Z 6) 12 684 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_696_12 : span (Z 6) 12 696 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_708_12 : span (Z 6) 12 708 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_720_12 : span (Z 6) 12 720 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_732_12 : span (Z 6) 12 732 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_744_12 : span (Z 6) 12 744 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_756_12 : span (Z 6) 12 756 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_768_12 : span (Z 6) 12 768 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_780_12 : span (Z 6) 12 780 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_792_12 : span (Z 6) 12 792 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_804_12 : span (Z 6) 12 804 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_816_12 : span (Z 6) 12 816 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_828_12 : span (Z 6) 12 828 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_840_12 : span (Z 6) 12 840 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_852_12 : span (Z 6) 12 852 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_864_12 : span (Z 6) 12 864 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_876_12 : span (Z 6) 12 876 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_888_12 : span (Z 6) 12 888 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_900_12 : span (Z 6) 12 900 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_912_12 : span (Z 6) 12 912 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_924_12 : span (Z 6) 12 924 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_936_12 : span (Z 6) 12 936 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_948_12 : span (Z 6) 12 948 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_960_12 : span (Z 6) 12 960 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_972_12 : span (Z 6) 12 972 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_984_12 : span (Z 6) 12 984 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_996_12 : span (Z 6) 12 996 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1008_12 : span (Z 6) 12 1008 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1020_12 : span (Z 6) 12 1020 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1032_12 : span (Z 6) 12 1032 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1044_12 : span (Z 6) 12 1044 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1056_12 : span (Z 6) 12 1056 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1068_12 : span (Z 6) 12 1068 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1080_12 : span (Z 6) 12 1080 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1092_12 : span (Z 6) 12 1092 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1104_12 : span (Z 6) 12 1104 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1116_12 : span (Z 6) 12 1116 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1128_12 : span (Z 6) 12 1128 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1140_12 : span (Z 6) 12 1140 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1152_12 : span (Z 6) 12 1152 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1164_12 : span (Z 6) 12 1164 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1176_12 : span (Z 6) 12 1176 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1188_12 : span (Z 6) 12 1188 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1200_12 : span (Z 6) 12 1200 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1212_12 : span (Z 6) 12 1212 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1224_12 : span (Z 6) 12 1224 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1236_12 : span (Z 6) 12 1236 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1248_12 : span (Z 6) 12 1248 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1260_12 : span (Z 6) 12 1260 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1272_12 : span (Z 6) 12 1272 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1284_12 : span (Z 6) 12 1284 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1296_12 : span (Z 6) 12 1296 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1308_12 : span (Z 6) 12 1308 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1320_12 : span (Z 6) 12 1320 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1332_12 : span (Z 6) 12 1332 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1344_12 : span (Z 6) 12 1344 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1356_12 : span (Z 6) 12 1356 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1368_12 : span (Z 6) 12 1368 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1380_12 : span (Z 6) 12 1380 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1392_12 : span (Z 6) 12 1392 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1404_12 : span (Z 6) 12 1404 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1416_12 : span (Z 6) 12 1416 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1428_12 : span (Z 6) 12 1428 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1440_12 : span (Z 6) 12 1440 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1452_12 : span (Z 6) 12 1452 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1464_12 : span (Z 6) 12 1464 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1476_12 : span (Z 6) 12 1476 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1488_12 : span (Z 6) 12 1488 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1500_12 : span (Z 6) 12 1500 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1512_12 : span (Z 6) 12 1512 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1524_12 : span (Z 6) 12 1524 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1536_12 : span (Z 6) 12 1536 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1548_12 : span (Z 6) 12 1548 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1560_12 : span (Z 6) 12 1560 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1572_12 : span (Z 6) 12 1572 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1584_12 : span (Z 6) 12 1584 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1596_12 : span (Z 6) 12 1596 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1608_12 : span (Z 6) 12 1608 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1620_12 : span (Z 6) 12 1620 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1632_12 : span (Z 6) 12 1632 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1644_12 : span (Z 6) 12 1644 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1656_12 : span (Z 6) 12 1656 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1668_12 : span (Z 6) 12 1668 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1680_12 : span (Z 6) 12 1680 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1692_12 : span (Z 6) 12 1692 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1704_12 : span (Z 6) 12 1704 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1716_12 : span (Z 6) 12 1716 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1728_12 : span (Z 6) 12 1728 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1740_12 : span (Z 6) 12 1740 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1752_12 : span (Z 6) 12 1752 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1764_12 : span (Z 6) 12 1764 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1776_12 : span (Z 6) 12 1776 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1788_12 : span (Z 6) 12 1788 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1800_12 : span (Z 6) 12 1800 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1812_12 : span (Z 6) 12 1812 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1824_12 : span (Z 6) 12 1824 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1836_12 : span (Z 6) 12 1836 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1848_3 : span (Z 6) 3 1848 = true := by decide +kernel
theorem j_6_0_24 : span (Z 6) 24 0 = true := @span_join (Z 6) 12 0 12 h_6_0_12 h_6_12_12
theorem j_6_24_24 : span (Z 6) 24 24 = true := @span_join (Z 6) 12 24 12 h_6_24_12 h_6_36_12
theorem j_6_48_24 : span (Z 6) 24 48 = true := @span_join (Z 6) 12 48 12 h_6_48_12 h_6_60_12
theorem j_6_72_24 : span (Z 6) 24 72 = true := @span_join (Z 6) 12 72 12 h_6_72_12 h_6_84_12
theorem j_6_96_24 : span (Z 6) 24 96 = true := @span_join (Z 6) 12 96 12 h_6_96_12 h_6_108_12
theorem j_6_120_24 : span (Z 6) 24 120 = true := @span_join (Z 6) 12 120 12 h_6_120_12 h_6_132_12
theorem j_6_144_24 : span (Z 6) 24 144 = true := @span_join (Z 6) 12 144 12 h_6_144_12 h_6_156_12
theorem j_6_168_24 : span (Z 6) 24 168 = true := @span_join (Z 6) 12 168 12 h_6_168_12 h_6_180_12
theorem j_6_192_24 : span (Z 6) 24 192 = true := @span_join (Z 6) 12 192 12 h_6_192_12 h_6_204_12
theorem j_6_216_24 : span (Z 6) 24 216 = true := @span_join (Z 6) 12 216 12 h_6_216_12 h_6_228_12
theorem j_6_240_24 : span (Z 6) 24 240 = true := @span_join (Z 6) 12 240 12 h_6_240_12 h_6_252_12
theorem j_6_264_24 : span (Z 6) 24 264 = true := @span_join (Z 6) 12 264 12 h_6_264_12 h_6_276_12
theorem j_6_288_24 : span (Z 6) 24 288 = true := @span_join (Z 6) 12 288 12 h_6_288_12 h_6_300_12
theorem j_6_312_24 : span (Z 6) 24 312 = true := @span_join (Z 6) 12 312 12 h_6_312_12 h_6_324_12
theorem j_6_336_24 : span (Z 6) 24 336 = true := @span_join (Z 6) 12 336 12 h_6_336_12 h_6_348_12
theorem j_6_360_24 : span (Z 6) 24 360 = true := @span_join (Z 6) 12 360 12 h_6_360_12 h_6_372_12
theorem j_6_384_24 : span (Z 6) 24 384 = true := @span_join (Z 6) 12 384 12 h_6_384_12 h_6_396_12
theorem j_6_408_24 : span (Z 6) 24 408 = true := @span_join (Z 6) 12 408 12 h_6_408_12 h_6_420_12
theorem j_6_432_24 : span (Z 6) 24 432 = true := @span_join (Z 6) 12 432 12 h_6_432_12 h_6_444_12
theorem j_6_456_24 : span (Z 6) 24 456 = true := @span_join (Z 6) 12 456 12 h_6_456_12 h_6_468_12
theorem j_6_480_24 : span (Z 6) 24 480 = true := @span_join (Z 6) 12 480 12 h_6_480_12 h_6_492_12
theorem j_6_504_24 : span (Z 6) 24 504 = true := @span_join (Z 6) 12 504 12 h_6_504_12 h_6_516_12
theorem j_6_528_24 : span (Z 6) 24 528 = true := @span_join (Z 6) 12 528 12 h_6_528_12 h_6_540_12
theorem j_6_552_24 : span (Z 6) 24 552 = true := @span_join (Z 6) 12 552 12 h_6_552_12 h_6_564_12
theorem j_6_576_24 : span (Z 6) 24 576 = true := @span_join (Z 6) 12 576 12 h_6_576_12 h_6_588_12
theorem j_6_600_24 : span (Z 6) 24 600 = true := @span_join (Z 6) 12 600 12 h_6_600_12 h_6_612_12
theorem j_6_624_24 : span (Z 6) 24 624 = true := @span_join (Z 6) 12 624 12 h_6_624_12 h_6_636_12
theorem j_6_648_24 : span (Z 6) 24 648 = true := @span_join (Z 6) 12 648 12 h_6_648_12 h_6_660_12
theorem j_6_672_24 : span (Z 6) 24 672 = true := @span_join (Z 6) 12 672 12 h_6_672_12 h_6_684_12
theorem j_6_696_24 : span (Z 6) 24 696 = true := @span_join (Z 6) 12 696 12 h_6_696_12 h_6_708_12
theorem j_6_720_24 : span (Z 6) 24 720 = true := @span_join (Z 6) 12 720 12 h_6_720_12 h_6_732_12
theorem j_6_744_24 : span (Z 6) 24 744 = true := @span_join (Z 6) 12 744 12 h_6_744_12 h_6_756_12
theorem j_6_768_24 : span (Z 6) 24 768 = true := @span_join (Z 6) 12 768 12 h_6_768_12 h_6_780_12
theorem j_6_792_24 : span (Z 6) 24 792 = true := @span_join (Z 6) 12 792 12 h_6_792_12 h_6_804_12
theorem j_6_816_24 : span (Z 6) 24 816 = true := @span_join (Z 6) 12 816 12 h_6_816_12 h_6_828_12
theorem j_6_840_24 : span (Z 6) 24 840 = true := @span_join (Z 6) 12 840 12 h_6_840_12 h_6_852_12
theorem j_6_864_24 : span (Z 6) 24 864 = true := @span_join (Z 6) 12 864 12 h_6_864_12 h_6_876_12
theorem j_6_888_24 : span (Z 6) 24 888 = true := @span_join (Z 6) 12 888 12 h_6_888_12 h_6_900_12
theorem j_6_912_24 : span (Z 6) 24 912 = true := @span_join (Z 6) 12 912 12 h_6_912_12 h_6_924_12
theorem j_6_936_24 : span (Z 6) 24 936 = true := @span_join (Z 6) 12 936 12 h_6_936_12 h_6_948_12
theorem j_6_960_24 : span (Z 6) 24 960 = true := @span_join (Z 6) 12 960 12 h_6_960_12 h_6_972_12
theorem j_6_984_24 : span (Z 6) 24 984 = true := @span_join (Z 6) 12 984 12 h_6_984_12 h_6_996_12
theorem j_6_1008_24 : span (Z 6) 24 1008 = true := @span_join (Z 6) 12 1008 12 h_6_1008_12 h_6_1020_12
theorem j_6_1032_24 : span (Z 6) 24 1032 = true := @span_join (Z 6) 12 1032 12 h_6_1032_12 h_6_1044_12
theorem j_6_1056_24 : span (Z 6) 24 1056 = true := @span_join (Z 6) 12 1056 12 h_6_1056_12 h_6_1068_12
theorem j_6_1080_24 : span (Z 6) 24 1080 = true := @span_join (Z 6) 12 1080 12 h_6_1080_12 h_6_1092_12
theorem j_6_1104_24 : span (Z 6) 24 1104 = true := @span_join (Z 6) 12 1104 12 h_6_1104_12 h_6_1116_12
theorem j_6_1128_24 : span (Z 6) 24 1128 = true := @span_join (Z 6) 12 1128 12 h_6_1128_12 h_6_1140_12
theorem j_6_1152_24 : span (Z 6) 24 1152 = true := @span_join (Z 6) 12 1152 12 h_6_1152_12 h_6_1164_12
theorem j_6_1176_24 : span (Z 6) 24 1176 = true := @span_join (Z 6) 12 1176 12 h_6_1176_12 h_6_1188_12
theorem j_6_1200_24 : span (Z 6) 24 1200 = true := @span_join (Z 6) 12 1200 12 h_6_1200_12 h_6_1212_12
theorem j_6_1224_24 : span (Z 6) 24 1224 = true := @span_join (Z 6) 12 1224 12 h_6_1224_12 h_6_1236_12
theorem j_6_1248_24 : span (Z 6) 24 1248 = true := @span_join (Z 6) 12 1248 12 h_6_1248_12 h_6_1260_12
theorem j_6_1272_24 : span (Z 6) 24 1272 = true := @span_join (Z 6) 12 1272 12 h_6_1272_12 h_6_1284_12
theorem j_6_1296_24 : span (Z 6) 24 1296 = true := @span_join (Z 6) 12 1296 12 h_6_1296_12 h_6_1308_12
theorem j_6_1320_24 : span (Z 6) 24 1320 = true := @span_join (Z 6) 12 1320 12 h_6_1320_12 h_6_1332_12
theorem j_6_1344_24 : span (Z 6) 24 1344 = true := @span_join (Z 6) 12 1344 12 h_6_1344_12 h_6_1356_12
theorem j_6_1368_24 : span (Z 6) 24 1368 = true := @span_join (Z 6) 12 1368 12 h_6_1368_12 h_6_1380_12
theorem j_6_1392_24 : span (Z 6) 24 1392 = true := @span_join (Z 6) 12 1392 12 h_6_1392_12 h_6_1404_12
theorem j_6_1416_24 : span (Z 6) 24 1416 = true := @span_join (Z 6) 12 1416 12 h_6_1416_12 h_6_1428_12
theorem j_6_1440_24 : span (Z 6) 24 1440 = true := @span_join (Z 6) 12 1440 12 h_6_1440_12 h_6_1452_12
theorem j_6_1464_24 : span (Z 6) 24 1464 = true := @span_join (Z 6) 12 1464 12 h_6_1464_12 h_6_1476_12
theorem j_6_1488_24 : span (Z 6) 24 1488 = true := @span_join (Z 6) 12 1488 12 h_6_1488_12 h_6_1500_12
theorem j_6_1512_24 : span (Z 6) 24 1512 = true := @span_join (Z 6) 12 1512 12 h_6_1512_12 h_6_1524_12
theorem j_6_1536_24 : span (Z 6) 24 1536 = true := @span_join (Z 6) 12 1536 12 h_6_1536_12 h_6_1548_12
theorem j_6_1560_24 : span (Z 6) 24 1560 = true := @span_join (Z 6) 12 1560 12 h_6_1560_12 h_6_1572_12
theorem j_6_1584_24 : span (Z 6) 24 1584 = true := @span_join (Z 6) 12 1584 12 h_6_1584_12 h_6_1596_12
theorem j_6_1608_24 : span (Z 6) 24 1608 = true := @span_join (Z 6) 12 1608 12 h_6_1608_12 h_6_1620_12
theorem j_6_1632_24 : span (Z 6) 24 1632 = true := @span_join (Z 6) 12 1632 12 h_6_1632_12 h_6_1644_12
theorem j_6_1656_24 : span (Z 6) 24 1656 = true := @span_join (Z 6) 12 1656 12 h_6_1656_12 h_6_1668_12
theorem j_6_1680_24 : span (Z 6) 24 1680 = true := @span_join (Z 6) 12 1680 12 h_6_1680_12 h_6_1692_12
theorem j_6_1704_24 : span (Z 6) 24 1704 = true := @span_join (Z 6) 12 1704 12 h_6_1704_12 h_6_1716_12
theorem j_6_1728_24 : span (Z 6) 24 1728 = true := @span_join (Z 6) 12 1728 12 h_6_1728_12 h_6_1740_12
theorem j_6_1752_24 : span (Z 6) 24 1752 = true := @span_join (Z 6) 12 1752 12 h_6_1752_12 h_6_1764_12
theorem j_6_1776_24 : span (Z 6) 24 1776 = true := @span_join (Z 6) 12 1776 12 h_6_1776_12 h_6_1788_12
theorem j_6_1800_24 : span (Z 6) 24 1800 = true := @span_join (Z 6) 12 1800 12 h_6_1800_12 h_6_1812_12
theorem j_6_1824_24 : span (Z 6) 24 1824 = true := @span_join (Z 6) 12 1824 12 h_6_1824_12 h_6_1836_12
theorem j_6_0_48 : span (Z 6) 48 0 = true := @span_join (Z 6) 24 0 24 j_6_0_24 j_6_24_24
theorem j_6_48_48 : span (Z 6) 48 48 = true := @span_join (Z 6) 24 48 24 j_6_48_24 j_6_72_24
theorem j_6_96_48 : span (Z 6) 48 96 = true := @span_join (Z 6) 24 96 24 j_6_96_24 j_6_120_24
theorem j_6_144_48 : span (Z 6) 48 144 = true := @span_join (Z 6) 24 144 24 j_6_144_24 j_6_168_24
theorem j_6_192_48 : span (Z 6) 48 192 = true := @span_join (Z 6) 24 192 24 j_6_192_24 j_6_216_24
theorem j_6_240_48 : span (Z 6) 48 240 = true := @span_join (Z 6) 24 240 24 j_6_240_24 j_6_264_24
theorem j_6_288_48 : span (Z 6) 48 288 = true := @span_join (Z 6) 24 288 24 j_6_288_24 j_6_312_24
theorem j_6_336_48 : span (Z 6) 48 336 = true := @span_join (Z 6) 24 336 24 j_6_336_24 j_6_360_24
theorem j_6_384_48 : span (Z 6) 48 384 = true := @span_join (Z 6) 24 384 24 j_6_384_24 j_6_408_24
theorem j_6_432_48 : span (Z 6) 48 432 = true := @span_join (Z 6) 24 432 24 j_6_432_24 j_6_456_24
theorem j_6_480_48 : span (Z 6) 48 480 = true := @span_join (Z 6) 24 480 24 j_6_480_24 j_6_504_24
theorem j_6_528_48 : span (Z 6) 48 528 = true := @span_join (Z 6) 24 528 24 j_6_528_24 j_6_552_24
theorem j_6_576_48 : span (Z 6) 48 576 = true := @span_join (Z 6) 24 576 24 j_6_576_24 j_6_600_24
theorem j_6_624_48 : span (Z 6) 48 624 = true := @span_join (Z 6) 24 624 24 j_6_624_24 j_6_648_24
theorem j_6_672_48 : span (Z 6) 48 672 = true := @span_join (Z 6) 24 672 24 j_6_672_24 j_6_696_24
theorem j_6_720_48 : span (Z 6) 48 720 = true := @span_join (Z 6) 24 720 24 j_6_720_24 j_6_744_24
theorem j_6_768_48 : span (Z 6) 48 768 = true := @span_join (Z 6) 24 768 24 j_6_768_24 j_6_792_24
theorem j_6_816_48 : span (Z 6) 48 816 = true := @span_join (Z 6) 24 816 24 j_6_816_24 j_6_840_24
theorem j_6_864_48 : span (Z 6) 48 864 = true := @span_join (Z 6) 24 864 24 j_6_864_24 j_6_888_24
theorem j_6_912_48 : span (Z 6) 48 912 = true := @span_join (Z 6) 24 912 24 j_6_912_24 j_6_936_24
theorem j_6_960_48 : span (Z 6) 48 960 = true := @span_join (Z 6) 24 960 24 j_6_960_24 j_6_984_24
theorem j_6_1008_48 : span (Z 6) 48 1008 = true := @span_join (Z 6) 24 1008 24 j_6_1008_24 j_6_1032_24
theorem j_6_1056_48 : span (Z 6) 48 1056 = true := @span_join (Z 6) 24 1056 24 j_6_1056_24 j_6_1080_24
theorem j_6_1104_48 : span (Z 6) 48 1104 = true := @span_join (Z 6) 24 1104 24 j_6_1104_24 j_6_1128_24
theorem j_6_1152_48 : span (Z 6) 48 1152 = true := @span_join (Z 6) 24 1152 24 j_6_1152_24 j_6_1176_24
theorem j_6_1200_48 : span (Z 6) 48 1200 = true := @span_join (Z 6) 24 1200 24 j_6_1200_24 j_6_1224_24
theorem j_6_1248_48 : span (Z 6) 48 1248 = true := @span_join (Z 6) 24 1248 24 j_6_1248_24 j_6_1272_24
theorem j_6_1296_48 : span (Z 6) 48 1296 = true := @span_join (Z 6) 24 1296 24 j_6_1296_24 j_6_1320_24
theorem j_6_1344_48 : span (Z 6) 48 1344 = true := @span_join (Z 6) 24 1344 24 j_6_1344_24 j_6_1368_24
theorem j_6_1392_48 : span (Z 6) 48 1392 = true := @span_join (Z 6) 24 1392 24 j_6_1392_24 j_6_1416_24
theorem j_6_1440_48 : span (Z 6) 48 1440 = true := @span_join (Z 6) 24 1440 24 j_6_1440_24 j_6_1464_24
theorem j_6_1488_48 : span (Z 6) 48 1488 = true := @span_join (Z 6) 24 1488 24 j_6_1488_24 j_6_1512_24
theorem j_6_1536_48 : span (Z 6) 48 1536 = true := @span_join (Z 6) 24 1536 24 j_6_1536_24 j_6_1560_24
theorem j_6_1584_48 : span (Z 6) 48 1584 = true := @span_join (Z 6) 24 1584 24 j_6_1584_24 j_6_1608_24
theorem j_6_1632_48 : span (Z 6) 48 1632 = true := @span_join (Z 6) 24 1632 24 j_6_1632_24 j_6_1656_24
theorem j_6_1680_48 : span (Z 6) 48 1680 = true := @span_join (Z 6) 24 1680 24 j_6_1680_24 j_6_1704_24
theorem j_6_1728_48 : span (Z 6) 48 1728 = true := @span_join (Z 6) 24 1728 24 j_6_1728_24 j_6_1752_24
theorem j_6_1776_48 : span (Z 6) 48 1776 = true := @span_join (Z 6) 24 1776 24 j_6_1776_24 j_6_1800_24
theorem j_6_1824_27 : span (Z 6) 27 1824 = true := @span_join (Z 6) 24 1824 3 j_6_1824_24 h_6_1848_3
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_288_96 : span (Z 6) 96 288 = true := @span_join (Z 6) 48 288 48 j_6_288_48 j_6_336_48
theorem j_6_384_96 : span (Z 6) 96 384 = true := @span_join (Z 6) 48 384 48 j_6_384_48 j_6_432_48
theorem j_6_480_96 : span (Z 6) 96 480 = true := @span_join (Z 6) 48 480 48 j_6_480_48 j_6_528_48
theorem j_6_576_96 : span (Z 6) 96 576 = true := @span_join (Z 6) 48 576 48 j_6_576_48 j_6_624_48
theorem j_6_672_96 : span (Z 6) 96 672 = true := @span_join (Z 6) 48 672 48 j_6_672_48 j_6_720_48
theorem j_6_768_96 : span (Z 6) 96 768 = true := @span_join (Z 6) 48 768 48 j_6_768_48 j_6_816_48
theorem j_6_864_96 : span (Z 6) 96 864 = true := @span_join (Z 6) 48 864 48 j_6_864_48 j_6_912_48
theorem j_6_960_96 : span (Z 6) 96 960 = true := @span_join (Z 6) 48 960 48 j_6_960_48 j_6_1008_48
theorem j_6_1056_96 : span (Z 6) 96 1056 = true := @span_join (Z 6) 48 1056 48 j_6_1056_48 j_6_1104_48
theorem j_6_1152_96 : span (Z 6) 96 1152 = true := @span_join (Z 6) 48 1152 48 j_6_1152_48 j_6_1200_48
theorem j_6_1248_96 : span (Z 6) 96 1248 = true := @span_join (Z 6) 48 1248 48 j_6_1248_48 j_6_1296_48
theorem j_6_1344_96 : span (Z 6) 96 1344 = true := @span_join (Z 6) 48 1344 48 j_6_1344_48 j_6_1392_48
theorem j_6_1440_96 : span (Z 6) 96 1440 = true := @span_join (Z 6) 48 1440 48 j_6_1440_48 j_6_1488_48
theorem j_6_1536_96 : span (Z 6) 96 1536 = true := @span_join (Z 6) 48 1536 48 j_6_1536_48 j_6_1584_48
theorem j_6_1632_96 : span (Z 6) 96 1632 = true := @span_join (Z 6) 48 1632 48 j_6_1632_48 j_6_1680_48
theorem j_6_1728_96 : span (Z 6) 96 1728 = true := @span_join (Z 6) 48 1728 48 j_6_1728_48 j_6_1776_48
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_960_192 : span (Z 6) 192 960 = true := @span_join (Z 6) 96 960 96 j_6_960_96 j_6_1056_96
theorem j_6_1152_192 : span (Z 6) 192 1152 = true := @span_join (Z 6) 96 1152 96 j_6_1152_96 j_6_1248_96
theorem j_6_1344_192 : span (Z 6) 192 1344 = true := @span_join (Z 6) 96 1344 96 j_6_1344_96 j_6_1440_96
theorem j_6_1536_192 : span (Z 6) 192 1536 = true := @span_join (Z 6) 96 1536 96 j_6_1536_96 j_6_1632_96
theorem j_6_1728_123 : span (Z 6) 123 1728 = true := @span_join (Z 6) 96 1728 27 j_6_1728_96 j_6_1824_27
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_1152_384 : span (Z 6) 384 1152 = true := @span_join (Z 6) 192 1152 192 j_6_1152_192 j_6_1344_192
theorem j_6_1536_315 : span (Z 6) 315 1536 = true := @span_join (Z 6) 192 1536 123 j_6_1536_192 j_6_1728_123
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_768 : span (Z 6) 768 768 = true := @span_join (Z 6) 384 768 384 j_6_768_384 j_6_1152_384
theorem j_6_0_1536 : span (Z 6) 1536 0 = true := @span_join (Z 6) 768 0 768 j_6_0_768 j_6_768_768
theorem j_6_0_1851 : span (Z 6) 1851 0 = true := @span_join (Z 6) 1536 0 315 j_6_0_1536 j_6_1536_315
theorem z_6 : span (Z 6) 1851 0 = true := j_6_0_1851
set_option maxRecDepth 1000000 in
theorem h_7_0_12 : span (Z 7) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_12_12 : span (Z 7) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_24_12 : span (Z 7) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_36_12 : span (Z 7) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_48_12 : span (Z 7) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_60_12 : span (Z 7) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_72_12 : span (Z 7) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_84_12 : span (Z 7) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_96_12 : span (Z 7) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_108_12 : span (Z 7) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_120_12 : span (Z 7) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_132_12 : span (Z 7) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_144_12 : span (Z 7) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_156_12 : span (Z 7) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_168_12 : span (Z 7) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_180_12 : span (Z 7) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_192_12 : span (Z 7) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_204_12 : span (Z 7) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_216_12 : span (Z 7) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_228_12 : span (Z 7) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_240_12 : span (Z 7) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_252_12 : span (Z 7) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_264_12 : span (Z 7) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_276_12 : span (Z 7) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_288_12 : span (Z 7) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_300_12 : span (Z 7) 12 300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_312_12 : span (Z 7) 12 312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_324_12 : span (Z 7) 12 324 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_336_12 : span (Z 7) 12 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_348_12 : span (Z 7) 12 348 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_360_12 : span (Z 7) 12 360 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_372_12 : span (Z 7) 12 372 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_384_12 : span (Z 7) 12 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_396_12 : span (Z 7) 12 396 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_408_12 : span (Z 7) 12 408 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_420_12 : span (Z 7) 12 420 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_432_12 : span (Z 7) 12 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_444_12 : span (Z 7) 12 444 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_456_12 : span (Z 7) 12 456 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_468_12 : span (Z 7) 12 468 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_480_12 : span (Z 7) 12 480 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_492_12 : span (Z 7) 12 492 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_504_12 : span (Z 7) 12 504 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_516_12 : span (Z 7) 12 516 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_528_12 : span (Z 7) 12 528 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_540_12 : span (Z 7) 12 540 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_552_12 : span (Z 7) 12 552 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_564_12 : span (Z 7) 12 564 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_576_12 : span (Z 7) 12 576 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_588_12 : span (Z 7) 12 588 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_600_12 : span (Z 7) 12 600 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_612_12 : span (Z 7) 12 612 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_624_12 : span (Z 7) 12 624 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_636_12 : span (Z 7) 12 636 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_648_12 : span (Z 7) 12 648 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_660_12 : span (Z 7) 12 660 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_672_12 : span (Z 7) 12 672 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_684_12 : span (Z 7) 12 684 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_696_12 : span (Z 7) 12 696 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_708_12 : span (Z 7) 12 708 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_720_12 : span (Z 7) 12 720 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_732_12 : span (Z 7) 12 732 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_744_12 : span (Z 7) 12 744 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_756_12 : span (Z 7) 12 756 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_768_12 : span (Z 7) 12 768 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_780_12 : span (Z 7) 12 780 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_792_12 : span (Z 7) 12 792 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_804_12 : span (Z 7) 12 804 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_816_12 : span (Z 7) 12 816 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_828_12 : span (Z 7) 12 828 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_840_12 : span (Z 7) 12 840 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_852_12 : span (Z 7) 12 852 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_864_12 : span (Z 7) 12 864 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_876_12 : span (Z 7) 12 876 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_888_12 : span (Z 7) 12 888 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_900_12 : span (Z 7) 12 900 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_912_12 : span (Z 7) 12 912 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_924_12 : span (Z 7) 12 924 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_936_12 : span (Z 7) 12 936 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_948_12 : span (Z 7) 12 948 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_960_12 : span (Z 7) 12 960 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_972_12 : span (Z 7) 12 972 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_984_12 : span (Z 7) 12 984 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_996_12 : span (Z 7) 12 996 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1008_12 : span (Z 7) 12 1008 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1020_12 : span (Z 7) 12 1020 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1032_12 : span (Z 7) 12 1032 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1044_12 : span (Z 7) 12 1044 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1056_12 : span (Z 7) 12 1056 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1068_12 : span (Z 7) 12 1068 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1080_12 : span (Z 7) 12 1080 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1092_12 : span (Z 7) 12 1092 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1104_12 : span (Z 7) 12 1104 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1116_12 : span (Z 7) 12 1116 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1128_12 : span (Z 7) 12 1128 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1140_12 : span (Z 7) 12 1140 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1152_12 : span (Z 7) 12 1152 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1164_12 : span (Z 7) 12 1164 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1176_12 : span (Z 7) 12 1176 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1188_12 : span (Z 7) 12 1188 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1200_12 : span (Z 7) 12 1200 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1212_12 : span (Z 7) 12 1212 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1224_12 : span (Z 7) 12 1224 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1236_12 : span (Z 7) 12 1236 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1248_12 : span (Z 7) 12 1248 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1260_12 : span (Z 7) 12 1260 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1272_12 : span (Z 7) 12 1272 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1284_12 : span (Z 7) 12 1284 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1296_12 : span (Z 7) 12 1296 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1308_5 : span (Z 7) 5 1308 = true := by decide +kernel
theorem j_7_0_24 : span (Z 7) 24 0 = true := @span_join (Z 7) 12 0 12 h_7_0_12 h_7_12_12
theorem j_7_24_24 : span (Z 7) 24 24 = true := @span_join (Z 7) 12 24 12 h_7_24_12 h_7_36_12
theorem j_7_48_24 : span (Z 7) 24 48 = true := @span_join (Z 7) 12 48 12 h_7_48_12 h_7_60_12
theorem j_7_72_24 : span (Z 7) 24 72 = true := @span_join (Z 7) 12 72 12 h_7_72_12 h_7_84_12
theorem j_7_96_24 : span (Z 7) 24 96 = true := @span_join (Z 7) 12 96 12 h_7_96_12 h_7_108_12
theorem j_7_120_24 : span (Z 7) 24 120 = true := @span_join (Z 7) 12 120 12 h_7_120_12 h_7_132_12
theorem j_7_144_24 : span (Z 7) 24 144 = true := @span_join (Z 7) 12 144 12 h_7_144_12 h_7_156_12
theorem j_7_168_24 : span (Z 7) 24 168 = true := @span_join (Z 7) 12 168 12 h_7_168_12 h_7_180_12
theorem j_7_192_24 : span (Z 7) 24 192 = true := @span_join (Z 7) 12 192 12 h_7_192_12 h_7_204_12
theorem j_7_216_24 : span (Z 7) 24 216 = true := @span_join (Z 7) 12 216 12 h_7_216_12 h_7_228_12
theorem j_7_240_24 : span (Z 7) 24 240 = true := @span_join (Z 7) 12 240 12 h_7_240_12 h_7_252_12
theorem j_7_264_24 : span (Z 7) 24 264 = true := @span_join (Z 7) 12 264 12 h_7_264_12 h_7_276_12
theorem j_7_288_24 : span (Z 7) 24 288 = true := @span_join (Z 7) 12 288 12 h_7_288_12 h_7_300_12
theorem j_7_312_24 : span (Z 7) 24 312 = true := @span_join (Z 7) 12 312 12 h_7_312_12 h_7_324_12
theorem j_7_336_24 : span (Z 7) 24 336 = true := @span_join (Z 7) 12 336 12 h_7_336_12 h_7_348_12
theorem j_7_360_24 : span (Z 7) 24 360 = true := @span_join (Z 7) 12 360 12 h_7_360_12 h_7_372_12
theorem j_7_384_24 : span (Z 7) 24 384 = true := @span_join (Z 7) 12 384 12 h_7_384_12 h_7_396_12
theorem j_7_408_24 : span (Z 7) 24 408 = true := @span_join (Z 7) 12 408 12 h_7_408_12 h_7_420_12
theorem j_7_432_24 : span (Z 7) 24 432 = true := @span_join (Z 7) 12 432 12 h_7_432_12 h_7_444_12
theorem j_7_456_24 : span (Z 7) 24 456 = true := @span_join (Z 7) 12 456 12 h_7_456_12 h_7_468_12
theorem j_7_480_24 : span (Z 7) 24 480 = true := @span_join (Z 7) 12 480 12 h_7_480_12 h_7_492_12
theorem j_7_504_24 : span (Z 7) 24 504 = true := @span_join (Z 7) 12 504 12 h_7_504_12 h_7_516_12
theorem j_7_528_24 : span (Z 7) 24 528 = true := @span_join (Z 7) 12 528 12 h_7_528_12 h_7_540_12
theorem j_7_552_24 : span (Z 7) 24 552 = true := @span_join (Z 7) 12 552 12 h_7_552_12 h_7_564_12
theorem j_7_576_24 : span (Z 7) 24 576 = true := @span_join (Z 7) 12 576 12 h_7_576_12 h_7_588_12
theorem j_7_600_24 : span (Z 7) 24 600 = true := @span_join (Z 7) 12 600 12 h_7_600_12 h_7_612_12
theorem j_7_624_24 : span (Z 7) 24 624 = true := @span_join (Z 7) 12 624 12 h_7_624_12 h_7_636_12
theorem j_7_648_24 : span (Z 7) 24 648 = true := @span_join (Z 7) 12 648 12 h_7_648_12 h_7_660_12
theorem j_7_672_24 : span (Z 7) 24 672 = true := @span_join (Z 7) 12 672 12 h_7_672_12 h_7_684_12
theorem j_7_696_24 : span (Z 7) 24 696 = true := @span_join (Z 7) 12 696 12 h_7_696_12 h_7_708_12
theorem j_7_720_24 : span (Z 7) 24 720 = true := @span_join (Z 7) 12 720 12 h_7_720_12 h_7_732_12
theorem j_7_744_24 : span (Z 7) 24 744 = true := @span_join (Z 7) 12 744 12 h_7_744_12 h_7_756_12
theorem j_7_768_24 : span (Z 7) 24 768 = true := @span_join (Z 7) 12 768 12 h_7_768_12 h_7_780_12
theorem j_7_792_24 : span (Z 7) 24 792 = true := @span_join (Z 7) 12 792 12 h_7_792_12 h_7_804_12
theorem j_7_816_24 : span (Z 7) 24 816 = true := @span_join (Z 7) 12 816 12 h_7_816_12 h_7_828_12
theorem j_7_840_24 : span (Z 7) 24 840 = true := @span_join (Z 7) 12 840 12 h_7_840_12 h_7_852_12
theorem j_7_864_24 : span (Z 7) 24 864 = true := @span_join (Z 7) 12 864 12 h_7_864_12 h_7_876_12
theorem j_7_888_24 : span (Z 7) 24 888 = true := @span_join (Z 7) 12 888 12 h_7_888_12 h_7_900_12
theorem j_7_912_24 : span (Z 7) 24 912 = true := @span_join (Z 7) 12 912 12 h_7_912_12 h_7_924_12
theorem j_7_936_24 : span (Z 7) 24 936 = true := @span_join (Z 7) 12 936 12 h_7_936_12 h_7_948_12
theorem j_7_960_24 : span (Z 7) 24 960 = true := @span_join (Z 7) 12 960 12 h_7_960_12 h_7_972_12
theorem j_7_984_24 : span (Z 7) 24 984 = true := @span_join (Z 7) 12 984 12 h_7_984_12 h_7_996_12
theorem j_7_1008_24 : span (Z 7) 24 1008 = true := @span_join (Z 7) 12 1008 12 h_7_1008_12 h_7_1020_12
theorem j_7_1032_24 : span (Z 7) 24 1032 = true := @span_join (Z 7) 12 1032 12 h_7_1032_12 h_7_1044_12
theorem j_7_1056_24 : span (Z 7) 24 1056 = true := @span_join (Z 7) 12 1056 12 h_7_1056_12 h_7_1068_12
theorem j_7_1080_24 : span (Z 7) 24 1080 = true := @span_join (Z 7) 12 1080 12 h_7_1080_12 h_7_1092_12
theorem j_7_1104_24 : span (Z 7) 24 1104 = true := @span_join (Z 7) 12 1104 12 h_7_1104_12 h_7_1116_12
theorem j_7_1128_24 : span (Z 7) 24 1128 = true := @span_join (Z 7) 12 1128 12 h_7_1128_12 h_7_1140_12
theorem j_7_1152_24 : span (Z 7) 24 1152 = true := @span_join (Z 7) 12 1152 12 h_7_1152_12 h_7_1164_12
theorem j_7_1176_24 : span (Z 7) 24 1176 = true := @span_join (Z 7) 12 1176 12 h_7_1176_12 h_7_1188_12
theorem j_7_1200_24 : span (Z 7) 24 1200 = true := @span_join (Z 7) 12 1200 12 h_7_1200_12 h_7_1212_12
theorem j_7_1224_24 : span (Z 7) 24 1224 = true := @span_join (Z 7) 12 1224 12 h_7_1224_12 h_7_1236_12
theorem j_7_1248_24 : span (Z 7) 24 1248 = true := @span_join (Z 7) 12 1248 12 h_7_1248_12 h_7_1260_12
theorem j_7_1272_24 : span (Z 7) 24 1272 = true := @span_join (Z 7) 12 1272 12 h_7_1272_12 h_7_1284_12
theorem j_7_1296_17 : span (Z 7) 17 1296 = true := @span_join (Z 7) 12 1296 5 h_7_1296_12 h_7_1308_5
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_48_48 : span (Z 7) 48 48 = true := @span_join (Z 7) 24 48 24 j_7_48_24 j_7_72_24
theorem j_7_96_48 : span (Z 7) 48 96 = true := @span_join (Z 7) 24 96 24 j_7_96_24 j_7_120_24
theorem j_7_144_48 : span (Z 7) 48 144 = true := @span_join (Z 7) 24 144 24 j_7_144_24 j_7_168_24
theorem j_7_192_48 : span (Z 7) 48 192 = true := @span_join (Z 7) 24 192 24 j_7_192_24 j_7_216_24
theorem j_7_240_48 : span (Z 7) 48 240 = true := @span_join (Z 7) 24 240 24 j_7_240_24 j_7_264_24
theorem j_7_288_48 : span (Z 7) 48 288 = true := @span_join (Z 7) 24 288 24 j_7_288_24 j_7_312_24
theorem j_7_336_48 : span (Z 7) 48 336 = true := @span_join (Z 7) 24 336 24 j_7_336_24 j_7_360_24
theorem j_7_384_48 : span (Z 7) 48 384 = true := @span_join (Z 7) 24 384 24 j_7_384_24 j_7_408_24
theorem j_7_432_48 : span (Z 7) 48 432 = true := @span_join (Z 7) 24 432 24 j_7_432_24 j_7_456_24
theorem j_7_480_48 : span (Z 7) 48 480 = true := @span_join (Z 7) 24 480 24 j_7_480_24 j_7_504_24
theorem j_7_528_48 : span (Z 7) 48 528 = true := @span_join (Z 7) 24 528 24 j_7_528_24 j_7_552_24
theorem j_7_576_48 : span (Z 7) 48 576 = true := @span_join (Z 7) 24 576 24 j_7_576_24 j_7_600_24
theorem j_7_624_48 : span (Z 7) 48 624 = true := @span_join (Z 7) 24 624 24 j_7_624_24 j_7_648_24
theorem j_7_672_48 : span (Z 7) 48 672 = true := @span_join (Z 7) 24 672 24 j_7_672_24 j_7_696_24
theorem j_7_720_48 : span (Z 7) 48 720 = true := @span_join (Z 7) 24 720 24 j_7_720_24 j_7_744_24
theorem j_7_768_48 : span (Z 7) 48 768 = true := @span_join (Z 7) 24 768 24 j_7_768_24 j_7_792_24
theorem j_7_816_48 : span (Z 7) 48 816 = true := @span_join (Z 7) 24 816 24 j_7_816_24 j_7_840_24
theorem j_7_864_48 : span (Z 7) 48 864 = true := @span_join (Z 7) 24 864 24 j_7_864_24 j_7_888_24
theorem j_7_912_48 : span (Z 7) 48 912 = true := @span_join (Z 7) 24 912 24 j_7_912_24 j_7_936_24
theorem j_7_960_48 : span (Z 7) 48 960 = true := @span_join (Z 7) 24 960 24 j_7_960_24 j_7_984_24
theorem j_7_1008_48 : span (Z 7) 48 1008 = true := @span_join (Z 7) 24 1008 24 j_7_1008_24 j_7_1032_24
theorem j_7_1056_48 : span (Z 7) 48 1056 = true := @span_join (Z 7) 24 1056 24 j_7_1056_24 j_7_1080_24
theorem j_7_1104_48 : span (Z 7) 48 1104 = true := @span_join (Z 7) 24 1104 24 j_7_1104_24 j_7_1128_24
theorem j_7_1152_48 : span (Z 7) 48 1152 = true := @span_join (Z 7) 24 1152 24 j_7_1152_24 j_7_1176_24
theorem j_7_1200_48 : span (Z 7) 48 1200 = true := @span_join (Z 7) 24 1200 24 j_7_1200_24 j_7_1224_24
theorem j_7_1248_48 : span (Z 7) 48 1248 = true := @span_join (Z 7) 24 1248 24 j_7_1248_24 j_7_1272_24
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_288_96 : span (Z 7) 96 288 = true := @span_join (Z 7) 48 288 48 j_7_288_48 j_7_336_48
theorem j_7_384_96 : span (Z 7) 96 384 = true := @span_join (Z 7) 48 384 48 j_7_384_48 j_7_432_48
theorem j_7_480_96 : span (Z 7) 96 480 = true := @span_join (Z 7) 48 480 48 j_7_480_48 j_7_528_48
theorem j_7_576_96 : span (Z 7) 96 576 = true := @span_join (Z 7) 48 576 48 j_7_576_48 j_7_624_48
theorem j_7_672_96 : span (Z 7) 96 672 = true := @span_join (Z 7) 48 672 48 j_7_672_48 j_7_720_48
theorem j_7_768_96 : span (Z 7) 96 768 = true := @span_join (Z 7) 48 768 48 j_7_768_48 j_7_816_48
theorem j_7_864_96 : span (Z 7) 96 864 = true := @span_join (Z 7) 48 864 48 j_7_864_48 j_7_912_48
theorem j_7_960_96 : span (Z 7) 96 960 = true := @span_join (Z 7) 48 960 48 j_7_960_48 j_7_1008_48
theorem j_7_1056_96 : span (Z 7) 96 1056 = true := @span_join (Z 7) 48 1056 48 j_7_1056_48 j_7_1104_48
theorem j_7_1152_96 : span (Z 7) 96 1152 = true := @span_join (Z 7) 48 1152 48 j_7_1152_48 j_7_1200_48
theorem j_7_1248_65 : span (Z 7) 65 1248 = true := @span_join (Z 7) 48 1248 17 j_7_1248_48 j_7_1296_17
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_960_192 : span (Z 7) 192 960 = true := @span_join (Z 7) 96 960 96 j_7_960_96 j_7_1056_96
theorem j_7_1152_161 : span (Z 7) 161 1152 = true := @span_join (Z 7) 96 1152 65 j_7_1152_96 j_7_1248_65
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_384 : span (Z 7) 384 768 = true := @span_join (Z 7) 192 768 192 j_7_768_192 j_7_960_192
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_768_545 : span (Z 7) 545 768 = true := @span_join (Z 7) 384 768 161 j_7_768_384 j_7_1152_161
theorem j_7_0_1313 : span (Z 7) 1313 0 = true := @span_join (Z 7) 768 0 545 j_7_0_768 j_7_768_545
theorem z_7 : span (Z 7) 1313 0 = true := j_7_0_1313
set_option maxRecDepth 1000000 in
theorem h_8_0_12 : span (Z 8) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_12_12 : span (Z 8) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_24_12 : span (Z 8) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_36_12 : span (Z 8) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_48_12 : span (Z 8) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_60_12 : span (Z 8) 12 60 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_24 : span (Z 8) 24 48 = true := @span_join (Z 8) 12 48 12 h_8_48_12 h_8_60_12
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_0_72 : span (Z 8) 72 0 = true := @span_join (Z 8) 48 0 24 j_8_0_48 j_8_48_24
theorem z_8 : span (Z 8) 72 0 = true := j_8_0_72
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 2496 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (3 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok z_0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_3 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_4 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_5 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_6 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_7 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_8 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_9 i (Nat.zero_le i) hi
    )

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 10]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_109345__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_109345__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920910657745248357265143549064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920910657745248357265143549064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109345__k10.upper, PEqualNP.Outside.V_meta_109345__k10.lower⟩
