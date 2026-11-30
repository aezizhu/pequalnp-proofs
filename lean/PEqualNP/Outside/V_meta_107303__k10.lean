import PEqualNP.Defs
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.V_meta_107303__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xfff0f00080800000) 64) 0x8800000000000000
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
def rowsT : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 59, 63, 87, 95, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0xaaaafaaa, 0xafaaaafaaaafaaaa, 0xfaaaafaaaafaaaaf, 0xaaaafaaaafaaaafa, 0xaaafaaaafaaaafaa, 0xaafaaaafaaaafaaa, 0xafaaaafaaaafaaaa, 0xfaaaafaaaafaaaaf, 0xaaaafaaaafaaaafa, 0xaaafaaaafaaaafaa, 0xaafaaaafaaaafaaa, 0xafaaaafaaaafaaaa, 0xfaaaafaaaafaaaaf, 0xaaaafaaaafaaaafa, 0xaaafaaaafaaaafaa, 0xaafaaaafaaaafaaa, 0xafaaaafaaaafaaaa, 0xfaaaafaaaafaaaaf, 0xaaaafaaaafaaaafa, 0xaaafaaaafaaaafaa, 0xaafaaaafaaaafaaa, 0xafaaaafaaaafaaaa, 0xfaaaafaaaafaaaaf, 0xaaaafaaaafaaaafa, 0xaaafaaaafaaaafaa, 0xaafaaaafaaaafaaa, 0xafaaaafaaaafaaaa, 0xfaaaafaaaafaaaaf, 0xaaaafaaaafaaaafa, 0xaaafaaaafaaaafaa, 0xaafaaaafaaaafaaa, 0xafaaaafaaaafaaaa, 0xfaaaafaaaafaaaaf, 0xaaaafaaaafaaaafa, 0xaaaffffff00000ff, 0xfff00000fffff000, 0xfffff00000ffff, 0xf00000fffff00000, 0xfffff00000fffff0, 0xfffff00, 0xfffff00000fff, 0xff0000000000ffff, 0xf00000fffff00000, 0xfffff00000fffff0, 0xfffff00000ff, 0xfff00000fffff000, 0xfffff00000ffff, 0xf00000fffff00000, 0xfffff0000000000f, 0xffff0000000000ff, 0xfff00000fffff000, 0xfffff00000ffff, 0xf00000fffff00000, 0xfffff00000fffff0, 0xfffff00000ff, 0xfff00000fffff000, 0xfffff00000ffff, 0xf00000fffff00000, 0xfffff00000fffff0, 0xfffff00000ff, 0xfff00000fffff000, 0xfffff00000ffff, 0xf00000fffff00000, 0xfffff00000fffff0, 0xfffff00000ff, 0xfff00000fffff000, 0xfffff00000ffff, 0xf00000fffff00000], fw [0xccccfccc, 0xcfccccfccccfcccc, 0xfccccfccccfccccf, 0xccccfccccfccccfc, 0xcccfccccfccccfcc, 0xccfccccfccccfccc, 0xcfccccfccccfcccc, 0xfccccfccccfccccf, 0xccccfccccfccccfc, 0xcccfccccfccccfcc, 0xccfccccfccccfccc, 0xcfccccfccccfcccc, 0xfccccfccccfccccf, 0xccccfccccfccccfc, 0xcccfccccfccccfcc, 0xccfccccfccccfccc, 0xcfccccfccccfcccc, 0xfccccfccccfccccf, 0xccccfccccfccccfc, 0xcccfccccfccccfcc, 0xccfccccfccccfccc, 0xcfccccfccccfcccc, 0xfccccfccccfccccf, 0xccccfccccfccccfc, 0xcccfccccfccccfcc, 0xccfccccfccccfccc, 0xcfccccfccccfcccc, 0xfccccfccccfccccf, 0xccccfccccfccccfc, 0xcccfccccfccccfcc, 0xccfccccfccccfccc, 0xcfccccfccccfcccc, 0xfccccfccccfccccf, 0xccccfccccfccccfc, 0xcccfffffffffff00, 0xffffffff, 0xff0000000000ffff, 0xffffff0000000000, 0xffffffffff000000, 0xfffff0000000, 0xffffffffff000, 0xfffff0000, 0xffffffffff, 0xffffff, 0xffff0000000000ff, 0xffffffff00000000, 0xffffffffff0000, 0xffffffffff, 0xfffff0, 0xfffff00, 0xffffffff, 0xff0000000000ffff, 0xffffff0000000000, 0xffffffffff000000, 0xffffffffff00, 0xffffffff, 0xff0000000000ffff, 0xffffff0000000000, 0xffffffffff000000, 0xffffffffff00, 0xffffffff, 0xff0000000000ffff, 0xffffff0000000000, 0xffffffffff000000, 0xffffffffff00, 0xffffffff, 0xff0000000000ffff, 0xffffff0000000000], fw [0xf0ffef0f, 0xfef0ffef0ffef0ff, 0xef0ffef0ffef0ffe, 0xf0ffef0ffef0ffef, 0xffef0ffef0ffef0, 0xffef0ffef0ffef0f, 0xfef0ffef0ffef0ff, 0xef0ffef0ffef0ffe, 0xf0ffef0ffef0ffef, 0xffef0ffef0ffef0, 0xffef0ffef0ffef0f, 0xfef0ffef0ffef0ff, 0xef0ffef0ffef0ffe, 0xf0ffef0ffef0ffef, 0xffef0ffef0ffef0, 0xffef0ffef0ffef0f, 0xfef0ffef0ffef0ff, 0xef0ffef0ffef0ffe, 0xf0ffef0ffef0ffef, 0xffef0ffef0ffef0, 0xffef0ffef0ffef0f, 0xfef0ffef0ffef0ff, 0xef0ffef0ffef0ffe, 0xf0ffef0ffef0ffef, 0xffef0ffef0ffef0, 0xffef0ffef0ffef0f, 0xfef0ffef0ffef0ff, 0xef0ffef0ffef0ffe, 0xf0ffef0ffef0ffef, 0xffef0ffef0ffef0, 0xffef0ffef0ffef0f, 0xfef0ffef0ffef0ff, 0xef0ffef0ffef0ffe, 0xf0ffef0ffef0ffef, 0xffe000000000000, 0x0, 0xffff, 0xffffffffffffffff, 0x0, 0xffffffffffff, 0xfff0000000000000, 0xfffffffff, 0xffffff0000000000, 0xffffff, 0xffffffffffffff00, 0x0, 0xffffffffffffff, 0xffffff0000000000, 0xffffff, 0xfffffffff0000000, 0xffffffff, 0xffffffffffff0000, 0x0, 0xffffffffffffffff, 0xffff000000000000, 0xffffffff, 0xffffffffffff0000, 0x0, 0xffffffffffffffff, 0xffff000000000000, 0xffffffff, 0xffffffffffff0000, 0x0, 0xffffffffffffffff, 0xffff000000000000, 0xffffffff, 0xffffffffffff0000, 0x0], fw [0xff0fbff0, 0xfbff0fbff0fbff0f, 0xbff0fbff0fbff0fb, 0xff0fbff0fbff0fbf, 0xf0fbff0fbff0fbff, 0xfbff0fbff0fbff0, 0xfbff0fbff0fbff0f, 0xbff0fbff0fbff0fb, 0xff0fbff0fbff0fbf, 0xf0fbff0fbff0fbff, 0xfbff0fbff0fbff0, 0xfbff0fbff0fbff0f, 0xbff0fbff0fbff0fb, 0xff0fbff0fbff0fbf, 0xf0fbff0fbff0fbff, 0xfbff0fbff0fbff0, 0xfbff0fbff0fbff0f, 0xbff0fbff0fbff0fb, 0xff0fbff0fbff0fbf, 0xf0fbff0fbff0fbff, 0xfbff0fbff0fbff0, 0xfbff0fbff0fbff0f, 0xbff0fbff0fbff0fb, 0xff0fbff0fbff0fbf, 0xf0fbff0fbff0fbff, 0xfbff0fbff0fbff0, 0xfbff0fbff0fbff0f, 0xbff0fbff0fbff0fb, 0xff0fbff0fbff0fbf, 0xf0fbff0fbff0fbff, 0xfbff0fbff0fbff0, 0xfbff0fbff0fbff0f, 0xbff0fbff0fbff0fb, 0xff0fbff0fbff0fbf, 0xf0fb000000000000, 0xffffffff, 0xffffffffffff0000, 0x0, 0x0, 0xffffffffffff, 0xffffffffffffffff, 0xfffffff000000000, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x0, 0x0, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x0, 0x0, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x0, 0x0, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x0, 0x0], fw [0xfff0ffff, 0xffff0ffff0ffff0, 0xffff0ffff0ffff0f, 0xfff0ffff0ffff0ff, 0xff0ffff0ffff0fff, 0xf0ffff0ffff0ffff, 0xffff0ffff0ffff0, 0xffff0ffff0ffff0f, 0xfff0ffff0ffff0ff, 0xff0ffff0ffff0fff, 0xf0ffff0ffff0ffff, 0xffff0ffff0ffff0, 0xffff0ffff0ffff0f, 0xfff0ffff0ffff0ff, 0xff0ffff0ffff0fff, 0xf0ffff0ffff0ffff, 0xffff0ffff0ffff0, 0xffff0ffff0ffff0f, 0xfff0ffff0ffff0ff, 0xff0ffff0ffff0fff, 0xf0ffff0ffff0ffff, 0xffff0ffff0ffff0, 0xffff0ffff0ffff0f, 0xfff0ffff0ffff0ff, 0xff0ffff0ffff0fff, 0xf0ffff0ffff0ffff, 0xffff0ffff0ffff0, 0xffff0ffff0ffff0f, 0xfff0ffff0ffff0ff, 0xff0ffff0ffff0fff, 0xf0ffff0ffff0ffff, 0xffff0ffff0ffff0, 0xffff0ffff0ffff0f, 0xfff0ffff0ffff0ff, 0xff0fffffffffffff, 0xffffffff00000000, 0x0, 0x0, 0x0, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0x0, 0x0, 0x0, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xffff3fff, 0xf3ffff3ffff3ffff, 0x3ffff3ffff3ffff3, 0xffff3ffff3ffff3f, 0xfff3ffff3ffff3ff, 0xff3ffff3ffff3fff, 0xf3ffff3ffff3ffff, 0x3ffff3ffff3ffff3, 0xffff3ffff3ffff3f, 0xfff3ffff3ffff3ff, 0xff3ffff3ffff3fff, 0xf3ffff3ffff3ffff, 0x3ffff3ffff3ffff3, 0xffff3ffff3ffff3f, 0xfff3ffff3ffff3ff, 0xff3ffff3ffff3fff, 0xf3ffff3ffff3ffff, 0x3ffff3ffff3ffff3, 0xffff3ffff3ffff3f, 0xfff3ffff3ffff3ff, 0xff3ffff3ffff3fff, 0xf3ffff3ffff3ffff, 0x3ffff3ffff3ffff3, 0xffff3ffff3ffff3f, 0xfff3ffff3ffff3ff, 0xff3ffff3ffff3fff, 0xf3ffff3ffff3ffff, 0x3ffff3ffff3ffff3, 0xffff3ffff3ffff3f, 0xfff3ffff3ffff3ff, 0xff3ffff3ffff3fff, 0xf3ffff3ffff3ffff, 0x3ffff3ffff3ffff3, 0xffff3ffff3ffff3f, 0xfff3ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xffffcfff, 0xfcffffcffffcffff, 0xcffffcffffcffffc, 0xffffcffffcffffcf, 0xfffcffffcffffcff, 0xffcffffcffffcfff, 0xfcffffcffffcffff, 0xcffffcffffcffffc, 0xffffcffffcffffcf, 0xfffcffffcffffcff, 0xffcffffcffffcfff, 0xfcffffcffffcffff, 0xcffffcffffcffffc, 0xffffcffffcffffcf, 0xfffcffffcffffcff, 0xffcffffcffffcfff, 0xfcffffcffffcffff, 0xcffffcffffcffffc, 0xffffcffffcffffcf, 0xfffcffffcffffcff, 0xffcffffcffffcfff, 0xfcffffcffffcffff, 0xcffffcffffcffffc, 0xffffcffffcffffcf, 0xfffcffffcffffcff, 0xffcffffcffffcfff, 0xfcffffcffffcffff, 0xcffffcffffcffffc, 0xffffcffffcffffcf, 0xfffcffffcffffcff, 0xffcffffcffffcfff, 0xfcffffcffffcffff, 0xcffffcffffcffffc, 0xffffcffffcffffcf, 0xfffcffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 2 => 6
  | 3 => 43
  | 4 => 201
  | 5 => 1170
  | 6 => 2474
  | 7 => 1244
  | 8 => 71
  | 9 => 1
  | _ => 0
def HTl2 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfee5fd06efa5e5ae, 0xe766fb6c8bb8e9e2, 0x61102e74244dd1ce]]
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff5acee79, 0xf36faa7ff0f0f2c6, 0xeccd5791ea1f231c, 0xd927196dd04519b6, 0xcfede7a0cf3cbad5, 0xbef3ce62b688d422, 0xb3bf44aab0ffcb5c, 0xb0c9f00db00afaeb, 0xa493ff679382bd10, 0x8bb8e9e28b621b4a, 0x8980b3418746ae9b, 0x817656fe7de96c4c, 0x7a246b0973e319b0, 0x7059d785593deda3, 0x4cbe569b4292a9f0, 0x3ec729b53bb1eb6a, 0x3329b6a632e74931, 0x3220e18b30f022f0, 0x2055a9ec1ec70f3c, 0x1aa1dff11a8a30b9, 0x18166a801314b004, 0x6acb18e01e05358]]
def HTl4 : List ℕ := [fw [0x4dc515394dc48a7b, 0x4a53d0dc485c04b4, 0x4730854946cf86a2, 0x462ea191459c8b66, 0x4564244b452e3369, 0x42a9c68140aab464, 0x3f7bb03b3f75cf4b, 0x3ec94c5b3d9a7b0f, 0x3c8f47b53c87192f, 0x3bfc444c3ad518b0, 0x39e7960e39406723, 0x3930bf7136a5488f, 0x36606a1335aad335, 0x351b37d83474c3be, 0x305128892da2f414, 0x2d41681b2c4d738d, 0x2b7ee57d2a03a123, 0x272db6a3242bd74b, 0x2055a9ec1ffedb54, 0x1e1d734b1be36ea5, 0x1be02f511ba834bf, 0x1b3f805b1af165f6, 0x1a95630a18ab90b1, 0x176bd47c13c8eaae, 0x1371b8981299a5ae, 0x12862c561168fcb2, 0x10d204fc0cacd5b1, 0xc5ce3900be33ad9, 0x61c12f805dc9463, 0x37ffe3b0328cc25, 0x2779f5a01979e3f, 0x1534cd00099cdc4], fw [0x92ea2df88f0dd836, 0x8c78d2238b912e41, 0x8ad32f6c8989027b, 0x888ba7d888446fd7, 0x87c90a4b858db2d0, 0x843b3b4684292030, 0x83506ed6824afaa8, 0x816a179b81457576, 0x7fb0f27c7f35bc5d, 0x7f31907a7f2fdb6d, 0x7bcd2b037a2c8044, 0x784b183b766b1a24, 0x7611139575cd8e70, 0x74a57f817473f3e3, 0x7275178171b682b2, 0x70eeb73f6fe7228d, 0x6eeccfea6e4fe836, 0x6b08562e6907ddc4, 0x6841728a679696cc, 0x675c17c56737ae82, 0x66ba874b66222db1, 0x65cf3f6d64e4428f, 0x642b07706406891f, 0x63d97adf6336e87a, 0x60cdb74e5e707658, 0x5e0e01ac5de53acd, 0x5d7273425b9a3b73, 0x5aedea845a3cf495, 0x5876d1ab5754c2a4, 0x569880f753908e6c, 0x534e2e17522d5c91, 0x4f28fecc4ebe49c6], fw [0xe9c3b8a2e6fa292a, 0xe43aafdce28466ed, 0xdfd239d6de3e3e4a, 0xdca6d356db5ee9d6, 0xdaad8634d9e0d670, 0xd9d7f105d93a74da, 0xd739ba8bd72f69f5, 0xd33b5884d06a5b01, 0xcf3cbad5cd048434, 0xcb968961caca7f8e, 0xc6c3f712c6bda190, 0xc4fa27f1c30a7af8, 0xc1d595dfc16d3d3f, 0xbef3ce62bec0a33b, 0xbe9cffcabda83bfc, 0xbcd23ab6bccf0cbe, 0xbadb391aba81931b, 0xb4b13b7eb43e4580, 0xb400a37aafa12eaf, 0xaf26f0beae80afe1, 0xad5f4f89ab673eb3, 0xab432d7baa8f8f6e, 0xa9a4e5f0a942732c, 0xa7b17009a71dfe30, 0xa6177484a415e561, 0xa394bc05a215f0ab, 0xa06c5ee0a04cf899, 0xa0182db49ff57c50, 0x9db48dab9d9f46ef, 0x9d8854ff9cc1be96, 0x9b49719399602824, 0x966f4b3c95535f24], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffee71d57, 0xfcd5f5c4fc8c46d8, 0xf4839c4ff306e192, 0xef7a4065ede8e7ed, 0xec8ed1ccec83f8b1]]
def HTl5 : List ℕ := [fw [0x11fb98dd11ea9a65, 0x11c5b6e410f6d9e6, 0x10efd65f10d204fc, 0x109ec4bd1058560c, 0x104b8fb30f157331, 0xf0ffb940ebf8535, 0xeb3fc7e0e703302, 0xe2e08080e1c26bd, 0xe05be530de86ab9, 0xddc9ebf0dd733b6, 0xcacd5b10c894b06, 0xc72be780bfdc040, 0xbe11a110b87eb4b, 0xb3465e40b0d6b6d, 0xae1554f0aac34f8, 0xaa161d60a6a4e7a, 0xa2b97b40a1e8ce7, 0x9947b3309528b2a, 0x94af8d508db93a8, 0x8b532a008abffc9, 0x88fe9c6080d9d8d, 0x755b10006ba6568, 0x5e76d4105de2a90, 0x5d6df7f05bd02fa, 0x535eb33038d17df, 0x36fedf8035a8180, 0x302876602779f5a, 0x244743301f13365, 0x18538150183b16e, 0x125d77900a502b2, 0x92e3bb00663361, 0x45225a0011276c], fw [0x1e1e654d1e0def7e, 0x1d95c6151d64a768, 0x1c9f18ed1c7fb27c, 0x1c7223851c2f0f9a, 0x1bf8893a1bf4767e, 0x1bc9f2901ba19e4a, 0x1b9f5cd21b720a63, 0x1b4cd6371b266d0f, 0x1abd8b831a9f9e52, 0x1a650e061a627518, 0x1a410bcb1a2b55e5, 0x198707d2197a46e3, 0x195e6fa61913d222, 0x1908492d18c860f1, 0x18bdfa35189cdc6b, 0x1891cd5818918540, 0x183c22dd17f7415c, 0x1798bc34170adc4a, 0x1663d71b1637acaf, 0x162158fe1616160b, 0x1608310d15a4167f, 0x155fa963151d8a42, 0x150d6d7a14f0aa1f, 0x14e80fb914afe960, 0x1496e5c5143d93c8, 0x142f679f13e0e12e, 0x1375da2f135fa873, 0x13140474130d1e5b, 0x12ecf46312c782e6, 0x12c5648f1299caae, 0x1299a5ae1256b2e3, 0x122bbeff1221b5ad], fw [0x2ece17582ebfca1f, 0x2e679bcc2e5b08c1, 0x2e101ffa2df31aa8, 0x2d79eecc2d66a86c, 0x2d59a0ed2d4fa196, 0x2d018c312cd8b682, 0x2c74cd252c4bad43, 0x2bbe587f2bbaa98d, 0x2bba49dc2b879e1c, 0x2b16278a2af8090c, 0x2ade9cc72ac06eef, 0x2a3fbce02a0d0ae9, 0x28acabc6281fe68c, 0x27c8a40727be80d4, 0x2712477d266a866f, 0x260837e5251582d2, 0x250f079d24a44613, 0x246d51dd245fbcb5, 0x243d6cff23da3f1d, 0x238ab41d2356350e, 0x235386ac231f33d0, 0x22b8e454226c09c8, 0x22513d35221b77f1, 0x21f056f821dc1521, 0x219193d82169d8d5, 0x215ccfcd21486543, 0x205c18b72022b77a, 0x20139cb01fed1f03, 0x1fd7abdd1f1926ca, 0x1f110f821ee2bace, 0x1ec50c411eaa3fae, 0x1e31572c1e254d10], fw [0x3d42100d3d2e16e9, 0x3cf620d13cf052f2, 0x3cb4edfe3c8f47b5, 0x3c58f5f53bac6e52, 0x3b72ff453b64181e, 0x3ac8f1b93ab50fd5, 0x3a14389b39f193fa, 0x39a94021399467df, 0x3949556b39321f6d, 0x391778e339017892, 0x38b2a46338a78473, 0x3860301a380f0d24, 0x37e087283793c3c6, 0x37805879377071a4, 0x372b87be3618e676, 0x35f561f9353d3e86, 0x353726cf34cdb169, 0x348e31503475878d, 0x34596e1c345297bb, 0x3413fb7f33780195, 0x32fe115d32db36ce, 0x32bf8d90329bcc06, 0x3279467e3257a895, 0x32354f45322201dc, 0x3221720631f3b72b, 0x31a9f207319c43b8, 0x319635ad318bc05c, 0x3130a65630ef541d, 0x3010da493010719d, 0x2ff2d83b2fc72b5d, 0x2fa263bf2f27914f, 0x2f05f5112ef37ddd], fw [0x4a91edf84a7327f2, 0x4a66411a4a5366c5, 0x4a010d5c4997b286, 0x495a069e494646ec, 0x48e440d548a3972c, 0x47a0a1ee4758ff96, 0x472d212c47138634, 0x4703cf2e46e76b25, 0x46de106646c9976a, 0x46ac9d1846a705a9, 0x4692bcc646685401, 0x463b20d446231d83, 0x462218f045fee29a, 0x45ee6d1545edfd3b, 0x457db2844565467a, 0x4562e5f145596823, 0x44f480df44d80b79, 0x449964fe44966c56, 0x4463212f443c80e9, 0x440053c743e7b678, 0x436bb9a343342eaa, 0x432acbc4431b8898, 0x42e1bfba429bb450, 0x425d5f8841e700ff, 0x419ac1fb417528dc, 0x40df8bfa40aab464, 0x3fa1838c3f912630, 0x3f7697823f079654, 0x3ec94c5b3eaf627a, 0x3e16ee703e0a5169, 0x3e0126bc3def76c8, 0x3dce73443d98b5d3], fw [0x58d2a404587e62e4, 0x5859d14b584ca933, 0x58063cb457b0bb24, 0x575dcc4957468216, 0x566ed2d1564297c9, 0x561de33d561d76a1, 0x561215025609fd49, 0x55ea1d5255e9f4e5, 0x55e915355521a499, 0x54fc326054ec28a0, 0x545f97345455d5ef, 0x54241d72541b09a6, 0x53db9db453908e6c, 0x538b92a75339bfd4, 0x52fca82252f998d5, 0x5213993851dbc1cf, 0x51c3d1e751bcf98c, 0x51a7030f518d41f0, 0x511a881450deff80, 0x50b0e6085071ac62, 0x5068a1a55030a6a4, 0x4f1e53254f04a502, 0x4eac570b4e5c94cf, 0x4e524dc54e038ad5, 0x4e0324d14de2a0ba, 0x4dd0478a4dcacb55, 0x4db5e9374cf78201, 0x4bead1b94be67531, 0x4bdcb4614bc1fe39, 0x4bb2776f4bad8adf, 0x4ba686644b2504dd, 0x4ac5c37c4aa6b8fc], fw [0x665a8262663b6b83, 0x65f195de658eccc3, 0x64c903fa64b2bffd, 0x6497f36a6467a285, 0x6423acd664102dd5, 0x63d97adf63bdc6ea, 0x62e617a562b3704d, 0x62ab6c0662a92371, 0x61e1d90e61d6292f, 0x61bca0eb61a1443e, 0x618d8fa161711dbb, 0x61321345612072c0, 0x60cd7c1e60cbe407, 0x607c4c9b605cb2c8, 0x602c96a45fe3841c, 0x5fd740cf5fb22464, 0x5f673f985f3d9460, 0x5ee5f7165ee40865, 0x5ec9e67c5e7536e9, 0x5e650e225e1933fd, 0x5def1dbd5deda283, 0x5de188955dd9ef20, 0x5d895e0b5d26d3d4, 0x5d1a65af5c25606b, 0x5bede9ac5be5791f, 0x5b8e84da5b8cf519, 0x5b8c93c95b75e811, 0x5b3d02f85b270ae0, 0x5b1794795aeba4b5, 0x5ade9bad5a70db21, 0x5a689b235a5339d8, 0x5a3b653b5a1f75c6], fw [0x744f967a744abd99, 0x7422bf107416f22d, 0x740733bb73e598e4, 0x731b8c5372db5a7b, 0x72c21b1b72b694bb, 0x72b0b3cb721d21dc, 0x71bb1e1f7180d3da, 0x70ed8a9e70d55f8f, 0x70ad539e709eb006, 0x70987f9170794f4f, 0x7067e7467015581b, 0x6fead42d6fd14480, 0x6fca2c356fb30213, 0x6fa1a2076f474eac, 0x6f3728cc6eb0a98b, 0x6e46612e6e1ff73c, 0x6e1409986e0ffd30, 0x6dc6b1876d6f61f9, 0x6d502ec16d412475, 0x6cc0191c6cb2aef5, 0x6c93b0c66c63b0a3, 0x6b9ad3c66b7bb17f, 0x6b1869656af11989, 0x6a8854276a6e2dda, 0x6a38da4769c6fb71, 0x699b4e9369758272, 0x692e4f1768f81d1d, 0x687e06846879fe88, 0x6814c52267f60ae0, 0x67afa83e676c87ac, 0x6747003e66d5af67, 0x66c998b066b90225], fw [0x81a89c3e81856874, 0x811e4c0280ff6efb, 0x80d2655d8095aec2, 0x8095521480693705, 0x805fdc4680463918, 0x801318a87fc8f810, 0x7fc1c7cd7f634a03, 0x7f3709277f26a5a8, 0x7e5d87db7dc1b0ab, 0x7cc438167c6865f3, 0x7c499e647c41996f, 0x7c01eedf7bbcf7e3, 0x7ba6f4b87b96e934, 0x7a9855797a81c23d, 0x7a7873927a6b69c9, 0x7a65f50b7a5f04e5, 0x7a58f1b67a43abd4, 0x7a29198279e48c47, 0x79e082db7932b0d8, 0x792ea428791f883e, 0x78f8636278e3c08b, 0x78e0103178d76fe6, 0x78c4fcd2789f08cb, 0x788e337a78896234, 0x78251ec877d1ae92, 0x7721a9d477128396, 0x769e5bfa7677ecb1, 0x7668b8ae75e4ab01, 0x75be1f05758aba72, 0x7580f140756946e0, 0x7547227b7521fdf1, 0x74c415927457f47d], fw [0x8dbafd1c8da96bc3, 0x8d8d6d558d85170e, 0x8d3f7c298cb090f6, 0x8c7a9a778be7bc6e, 0x8bd1a8ba8bc5cca3, 0x8baf1c938bab4334, 0x8b912e418b6f671d, 0x8b4c695b8aeeab4a, 0x8ad2db2f8a50c0ae, 0x8a4b8d028a1d81ad, 0x89b2728489774814, 0x895d2bc389205c59, 0x88f9480388c7cf5b, 0x88c0e338888616b9, 0x888232618881e46b, 0x887c484388770bf9, 0x87a09d588799d205, 0x8753d0d8874f9c80, 0x8733d13286cf08c4, 0x8683d715865006d2, 0x862d977485d0986c, 0x8581ae1585684111, 0x8543ca1984d13e4f, 0x84ab36168491fa3f, 0x8452677484478f5c, 0x84081fc883d8dde2, 0x83ca32ba839561e7, 0x836926f883506ed6, 0x832fb3d882e33da5, 0x82bc4060829d9843, 0x824d1d4e8219fa27, 0x8215744b81f098e0], fw [0x9b1e931d9b0f5b81, 0x9b084cc29afef203, 0x9ae8e9a89ad17b4c, 0x9acd89a29ac328de, 0x9a89359e999206a5, 0x991ccf5d986e152f, 0x985e060197fa3529, 0x97de76c997c340f3, 0x971c83b897145f5f, 0x970c588f970aa532, 0x96d1ff0a96ad173e, 0x9694c6819678a5f8, 0x95afa60a959fb1c5, 0x956744ff950e5fa9, 0x94fd5b8d94fb2969, 0x94facecf94eb2fd0, 0x94dfab1e949e5459, 0x948958e1940e52d1, 0x940d1d3f932877f1, 0x931598a992accfbf, 0x9284160191ce7513, 0x91c13d5c9193228f, 0x918eb5f09148e62c, 0x9117026e91104664, 0x90e5ee3490bfbff3, 0x90ad57c290994ef2, 0x8fdb68cc8fc3af7c, 0x8f8ad3cc8f4a6594, 0x8f1fe1a68ee9d356, 0x8e7c5c258e20aeda, 0x8e1275978e0bdd7a, 0x8dd7a1cf8dcfe85e], fw [0xaa5cfb14aa3e583e, 0xa9e9b326a9a5fea4, 0xa9531060a94bf815, 0xa91d13fda8f033b7, 0xa8975050a832756b, 0xa7d0c89ca7aed863, 0xa78a5a12a756f113, 0xa75100e5a6243824, 0xa5b25a12a57271d6, 0xa53b9625a4e55a03, 0xa4518841a393d5bb, 0xa36d083ea322070d, 0xa3029f1da2fff87d, 0xa2c975b9a29e6da6, 0xa297110ba2953ae6, 0xa270fe75a266d242, 0xa1b10736a185cce6, 0xa17db1cea177d6c0, 0xa16aec80a0f4a985, 0xa0bc9782a0a7d0ee, 0xa0a796b4a09cc625, 0xa009b9589fd7f342, 0x9fb6cf429fa34bce, 0x9f6fe4e39f5b1c20, 0x9f374e299e433aae, 0x9d9e692e9d99e744, 0x9d95abf69ce9294d, 0x9cc5632e9c6b8263, 0x9c6733f09c42c244, 0x9c353c2d9c2d37e6, 0x9bf910089bdfeb9e, 0x9b7e1c839b5983c8], fw [0xb8c89750b8b8d507, 0xb8686964b852096c, 0xb842b5d1b7c0386f, 0xb7830f5cb73da58e, 0xb6d451eab68b5356, 0xb6476962b62fd4ff, 0xb5f8e874b53ec3c3, 0xb53afd62b501c8e3, 0xb40923ebb405c9f1, 0xb3eb5c74b3db34fb, 0xb3dabd96b3cb5a19, 0xb399fb7bb35ae1c2, 0xb2cc8698b28c7196, 0xb270a0ddb26abfed, 0xb2583bf7b255de56, 0xb1d3b929b1a75ce5, 0xb13b474cb13a4670, 0xb1006407b0d80fbb, 0xb02027dab011f462, 0xafad7566af96c9ae, 0xaf8c3fb0af4e4d48, 0xaf248b2aaf080f83, 0xae9de626ae1ee0cf, 0xad6f22d5ad6764c4, 0xad5095c0ad478310, 0xad471b42acbe956b, 0xac93931dac791122, 0xac6d8ad0ac5d265b, 0xabc5437dabc337af, 0xabbe8a92aad6ba0f, 0xaad04727aac660ba, 0xaabb7f75aa8176d4], fw [0xc3f1c1f8c3eb0dd2, 0xc3c4a9ebc3b300cb, 0xc394dd8cc38695ba, 0xc3859ee9c384d4e2, 0xc3508bdcc34859d7, 0xc30a7af8c2d18b28, 0xc1e74f6bc18a1779, 0xc0fca8a0c0843bcd, 0xc04a7550c026610a, 0xc022127abf6b981e, 0xbf50fbf6bf3ed5cc, 0xbf17ed4fbecc12c1, 0xbeb14453be78e90c, 0xbe35d141be1bb292, 0xbe0e13ecbdeebe72, 0xbddab73bbdca5e3e, 0xbda26a97bd5e0d70, 0xbd5aa9c2bd33d4a8, 0xbd08a447bcc8749b, 0xbcb17fb8bc8e4417, 0xbc7e80d0bc4e9e8c, 0xbc3c28febc16ec7d, 0xbc118161bbd5d0ce, 0xbbd5aa39bbcf6c70, 0xbbcee92ebb7f5457, 0xbb1568b9bb09995b, 0xbad96284baca02e6, 0xba719c0cba69754a, 0xb9c804f8b9be4317, 0xb9bd1402b9bd02b1, 0xb994e488b94ac3f0, 0xb90b19efb8f055f6], fw [0xd2308e3ed170679e, 0xd16042a9d12fde36, 0xd0ae314cd07054c5, 0xcffca316cfc67840, 0xcf9eb262cf7bfb36, 0xcf3b6835cf217da5, 0xcee282dfcea92025, 0xcea2a3dace9111e4, 0xce845613ce79d353, 0xce6176fece57005f, 0xce511f6fcd9a932d, 0xcd52a1bbcd4069db, 0xcd1ba588cd0cd36e, 0xcc976489cc41d29b, 0xcc3b3715cbfbf89c, 0xcbc840cacba629db, 0xcb608e87cb373002, 0xcb02229ecaf02de0, 0xcad55814cabf3d97, 0xca173940ca0c5d6d, 0xc97365b7c91183c3, 0xc8c79fc4c85ed0da, 0xc8281558c8067a81, 0xc7fdbe1dc7abc505, 0xc751b43ec6fc3c18, 0xc6e2fcb8c67ed57e, 0xc6325cd6c6251278, 0xc6202a29c56d930a, 0xc54b1a2ec533c48b, 0xc52d0f14c505d116, 0xc4ede88ec4c94669, 0xc4a0117cc45a2c2c], fw [0xdd97f3d2dd891065, 0xdd4f3babdcf8eba5, 0xdce9c8a4dcdb9c66, 0xdc430017dc2f545a, 0xdbcdee6bdbc94135, 0xdb9d33cfdb41bc49, 0xdb0faf41dac276c2, 0xdaad9bbadaad35b6, 0xda767565da68a64e, 0xda1c7b62d9a5d405, 0xd98b8538d9832e8f, 0xd971fcead959bf22, 0xd9525904d9211313, 0xd91661afd8e3844d, 0xd8d9d78dd8d76441, 0xd8ce4f19d8c8659d, 0xd85c86f0d842aaa9, 0xd81bdae0d8110fc8, 0xd7780484d756cf53, 0xd750c9e1d7367fb7, 0xd6a929b3d69f8d4d, 0xd66dfeebd6512f6d, 0xd558b54bd5432a36, 0xd5129001d4e37eb7, 0xd48ebae2d47df292, 0xd4671ab5d447c87d, 0xd403aca3d3e30d21, 0xd3be1ca4d3531234, 0xd33060d0d31b5aae, 0xd3093f98d304069e, 0xd2ebc914d2a6c2af, 0xd29e9b3dd27e6978], fw [0xf00c03e4f009f13e, 0xee757cfaee35cab3, 0xedd7b153ed79e059, 0xed752bdbed3db0fa, 0xecc6441fecc08af1, 0xec29c48eebff5866, 0xeb874859eb61396a, 0xeb3540fce9f44b10, 0xe9c09362e99b4577, 0xe8cf7150e8515c72, 0xe845952ae840478c, 0xe80db24fe7b8aabe, 0xe75d22d1e7582354, 0xe73b87fae71fbe45, 0xe659c9a5e5b4042c, 0xe599c19ee54f6aa4, 0xe52873c9e4dc305b, 0xe49356c9e43b42f7, 0xe3f02fd3e3d0c98c, 0xe3794d43e3327426, 0xe2dc132fe2b9ce9f, 0xe288e59ee261d53e, 0xe1f33383e1d837bb, 0xe1385e9ee1372caf, 0xe123348ce10c25f2, 0xe0fb1e02e044328d, 0xe02b090fe0053bed, 0xdfcc24d1df63161c, 0xdf3425f2def43db6, 0xdef3bcccdebd6205, 0xdeb73758de3752d5, 0xde0bade4ddd37bbf], fw [0xfbe3fb80fb691b4b, 0xfb3488cffb298df8, 0xfae3c360fabdf3ab, 0xfa28c1a1fa0ed3e2, 0xf9d33baff9a3de5a, 0xf9935373f966e635, 0xf93dc1abf92cab86, 0xf9285791f91b7c5d, 0xf88eadb7f8850558, 0xf863f56cf8350c71, 0xf7b4e02ff784746d, 0xf77a27a8f742c44a, 0xf71d8accf703e444, 0xf6ea5756f6ea5606, 0xf6c63cc0f6c1e051, 0xf6710c56f65f39cc, 0xf6455f78f5eaa749, 0xf5a30c64f57b7559, 0xf56fc3f7f5337003, 0xf5158b22f5107a5f, 0xf4b0c652f4714ec3, 0xf42a9af5f3dea6cd, 0xf37fc04cf3728305, 0xf36907bef2e10e9d, 0xf2aac1b1f2a1d7d1, 0xf276dae9f238dda8, 0xf21e559ef1fb87bb, 0xf1ea3544f1c481b1, 0xf1bac8e1f1b962d0, 0xf15cd0e2f142044f, 0xf0e3207cf0c93725, 0xf035ab2ef00d1f36], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffa8403aff01324a, 0xfec272b1fe44367d, 0xfe3f9757fe2906ee, 0xfe28ca45fe05640e, 0xfe02b607fdb0bc2c, 0xfd60cf49fce6a528, 0xfc8303f8fc739614, 0xfc71e9defc5fb73f, 0xfc3e9f6dfbf7d0a5]]
def HTl6 : List ℕ := [fw [0x6cbb04906cae818, 0x6c37a6e06a057dc, 0x6632ec905f89259, 0x5cd99d805cd53e5, 0x5c6e55205b47157, 0x56fa2d1056b72c3, 0x52788cf050ff46c, 0x4aac634047c829b, 0x479ef87046305ec, 0x45c416903e1e850, 0x3bef1d403bedd4e, 0x3ba0504039b0f71, 0x336f3db0324b2c2, 0x31e9ae90300bd10, 0x2ff8fb702fb711b, 0x2edf9e102e94358, 0x2e5e95e02d87a92, 0x2d1f02d02cff1e4, 0x2b6dfbb02ab7986, 0x2a6c1f3028f02b9, 0x27a1ae8025a4769, 0x23b012f020bcdf1, 0x20741e801fcba04, 0x1f1336501cb96a8, 0x1c6e69101aca605, 0x1aca15201ac4718, 0x191e4e4018c03f4, 0x171c489016c9103, 0x1385b640135fdc3, 0x12ab74600f1d012, 0xcb6c030088a96a, 0x4b0b72001a65dd], fw [0xd9163c00d86f650, 0xd6e0c1a0d528bb9, 0xd5167a00d42b0d7, 0xd2f095b0cfbd1ff, 0xcdb4dd20caa7dab, 0xc1e6f4d0c045c5e, 0xbe8c3b40be11a11, 0xbd62de60baac851, 0xba894080b5ea03d, 0xb232dec0b1c486b, 0xb14788e0af70bea, 0xaf1a0ce0ade8c20, 0xacdd1290ab5f03b, 0xab5c9a60ab55af3, 0xa8d7b2f0a6f5548, 0xa6a216f0a5d3232, 0x9f5882609e86e3e, 0x9ce612009cca243, 0x9c93e9e09baa3db, 0x9b981f109a8e370, 0x98ef50f095c02f1, 0x9530914094994b7, 0x92a388d08ee51ee, 0x8bfb2e108b5f64c, 0x8ad44f5089d221e, 0x87e0ebb084d7486, 0x823a929081cdc0b, 0x8142a3507eb395c, 0x7c513490785840e, 0x76edeca0753f488, 0x74888d1073228d9, 0x722d53e071f4440], fw [0x134cc7f513422cec, 0x132da6ee12d71cdf, 0x12d1e16512cb2d3f, 0x12bd0f5812a54e9d, 0x12a4c958126653d7, 0x1264f44f1239c5c5, 0x1230ab49122bbeff, 0x1228794411fcb149, 0x11e547f611c715b0, 0x11c0724811b1aa95, 0x11985cbf116218f2, 0x113766ed111ea2dc, 0x111e64251107cb42, 0x10c76ed810c43ad3, 0x10a6d0ca109b018f, 0x1097084c10937971, 0x107736cd1075af17, 0x1056978d100c58aa, 0x1007ba5f0ff387ac, 0xf7e13110f7dc8fd, 0xf590fdb0f4a7e21, 0xf1a311f0f177fef, 0xf0680770f0231e7, 0xefe41510ee45f7f, 0xecfb66f0eb0bfe0, 0xe9bcec00e73fed8, 0xe62755f0e216b29, 0xe1ef5390e1652cf, 0xe09896f0e084ffe, 0xe012b430df80cbc, 0xdf1e1bb0dbb899a, 0xdaa206f0da38ad3], fw [0x1b0f0dd51aeb6894, 0x1a8a08a51a864948, 0x1a7c8a0b1a5caa82, 0x1a1acc251a174f6f, 0x19b5778119a42206, 0x199f5d041994ae2a, 0x199396b41968c7e3, 0x195fde4c1925584d, 0x190a17cb18ec7cda, 0x18d161e418d019a9, 0x18c6a1cb189b9e2c, 0x1891cd58188a26e2, 0x187105991826a77f, 0x1814c41e17eaebad, 0x17b4f84f17a7bf31, 0x1798bc34177fbf27, 0x1755ad1b174c7636, 0x1745942b1720b793, 0x1701755016f401e6, 0x16b431c816a3b261, 0x1688e5ce167d5331, 0x1645a5f415e16ad8, 0x15dc5b8515c31c25, 0x15ad9ed21580ca05, 0x155ef4eb1554603b, 0x14c05a30146381bb, 0x145941eb14550e38, 0x14447b6a14402bc4, 0x142b399b13fcbc6e, 0x13fae6f313f6250b, 0x13b50e2913b2a87d, 0x13888cc41365ed94], fw [0x205ddb24205b5be6, 0x202a00fc201c7226, 0x20121ca22005795d, 0x200340ab1ffa2960, 0x1fe7a1c01fc026b0, 0x1fb25c351f8018eb, 0x1f51bf631f3a3ceb, 0x1ee3c0701ea49ba7, 0x1e9d49ec1e938039, 0x1e8f3e8b1e84ca25, 0x1e84a32a1e7ed1cf, 0x1e65e9c61e1b87a2, 0x1dfa465d1de03bf3, 0x1dd0b67a1dcfa05b, 0x1dc2a24c1da28551, 0x1d90c1591d8d8c7a, 0x1d5a9b131d59f2c0, 0x1d46a9f41d06ff87, 0x1d03456d1cf84158, 0x1cee7ba11cd629fc, 0x1cc008fc1cb149d9, 0x1ca46d001ca12f35, 0x1c8c97011c5c4324, 0x1c503e7b1c375f74, 0x1c36b6511c32d980, 0x1c2089481c0edb77, 0x1bf4767e1be87131, 0x1bce6ad61bc9f290, 0x1bb7edd51b9fabd8, 0x1b8c40f71b67bea4, 0x1b266f021b266d0f, 0x1b21f2081b1b5682], fw [0x273814df2722ca16, 0x26f12f3526ef1a02, 0x26ce580826afbda0, 0x26a3ec43268d8492, 0x26790bbb265451b9, 0x2636eec02634b189, 0x261badc725e5a636, 0x25c5e3db25889abe, 0x256c5a90252d9fd2, 0x24f6976824e9b93a, 0x24e943de24d7a6c5, 0x2479b3252470f89c, 0x246d51dd24412abc, 0x243c27f3242349a3, 0x24041baa23f6e823, 0x23f2af6e23d0b99e, 0x23c604ea23c39e24, 0x23be06a4239de624, 0x236eda4f236dda2a, 0x235e11ff234b60c4, 0x23473a22233df72e, 0x230b7fd522c32c8e, 0x22bbba8122691e84, 0x225730142246ad17, 0x21f965b421e4260b, 0x21cbe8812186e21c, 0x218121d3216c1500, 0x2169d8d5215e88e5, 0x2148654321014d66, 0x20fa29aa20d086bf, 0x20a6d202207fa5b8, 0x207c8f61205fc4bf], fw [0x2d011c172cf09713, 0x2cebcd512cb39b2c, 0x2cace6e82ca31993, 0x2ca145d02c965679, 0x2c78a6302c749577, 0x2c718d1b2c6b2e1b, 0x2c692fd22c67900b, 0x2c6416d42c487a68, 0x2c3f1fa92c2f5b18, 0x2bd90b122bd7e7e4, 0x2bbbbbd32ba6e0ff, 0x2b231f842b16278a, 0x2b0aa0df2b006712, 0x2abf58f22ab73256, 0x2aa9955a2aa960a2, 0x2a1ac0d329f813cd, 0x29efceae29dd5905, 0x29a2962f29a0f40e, 0x298dbb272987b544, 0x2981aff82903dbd5, 0x29018b1c28ffcbd1, 0x28de8b6b28a89f2c, 0x2890a03d2885f372, 0x28634dfc28521c57, 0x2801328027f6811c, 0x27ee163427ebaad7, 0x27c3c43e27c3a3ba, 0x27b9f6fa27b783ae, 0x27ae6e8627956216, 0x278d206227885867, 0x27834c82277c01c5, 0x27657f7a273ca65d], fw [0x33bb9e6933737636, 0x332ed777331b6264, 0x330f93e032f51daa, 0x32e7b5f632db34b3, 0x32b5b05c32b4001b, 0x32a3c9af3281d56e, 0x324907873231297e, 0x322f25cd32129393, 0x31fd573631a719ec, 0x3196acdc317f1b02, 0x3169050b314eeb99, 0x3127fb8b31230d7c, 0x30d352f030d12823, 0x30b8572830b3a2b1, 0x30b019d73096280e, 0x308a7979303e64e7, 0x302a31b23026d2bf, 0x301a097e2ffa1b18, 0x2fee1a502fedf719, 0x2fdb3d6f2fcf2f24, 0x2fc5f05c2f5f0f22, 0x2f2451fa2f0b287c, 0x2ee55b5a2edb002f, 0x2ed235a72ece74e8, 0x2eac443e2e92d68f, 0x2e76146f2e5af666, 0x2e5127b82e433589, 0x2e33eb052e30cf3c, 0x2ddd022b2dd0dc39, 0x2d9756c52d959b38, 0x2d76329c2d63a626, 0x2d44645a2d344d5f], fw [0x3a6767c63a10dba5, 0x39f193fa39c00036, 0x39a88c0b396cb0b8, 0x3944089e3914c7d1, 0x38ebda4b38ea2442, 0x38d46a7d38bfbf3c, 0x38b6647d38995c1a, 0x387f8793383f2544, 0x382ca23737f0303c, 0x37cfd8e037c3ccaf, 0x37af90bd3793685b, 0x378e827b3772a079, 0x377263c0377071a4, 0x3749d1973732eb52, 0x372f0ee0372b87be, 0x3725b497371ff926, 0x371679e43709324d, 0x3690215d368183af, 0x36531c69364dbfd1, 0x363682c9361d18eb, 0x361838e235ffddb2, 0x35ffbd75357f58b3, 0x35760476355f21c5, 0x3539e91235354bf1, 0x352306e434be95ee, 0x34b64d6b349fdf01, 0x34942399349037ea, 0x3483a0e934526560, 0x3443b8ad34388b41, 0x34378b65340cdcfc, 0x3408933633ec2716, 0x33e2c2db33bc4fc8], fw [0x41fee9e741e0cff6, 0x41d7b36d41d49f97, 0x41c12e0a4156fa56, 0x41468862413b57f8, 0x4118fd1541121836, 0x4110d40a410b1e78, 0x40eda30c40d341a5, 0x40b62f4c4099823d, 0x403cf04f40197c61, 0x3fc238e83fb0d580, 0x3f8cfcb03f769782, 0x3f4f65b83f38c124, 0x3f1bfe913f1a07f3, 0x3f18c8e23f079654, 0x3ea6e0513e2ebb82, 0x3e1b45d13df280a3, 0x3dd8aed23dce89a7, 0x3dadb8763daa9592, 0x3d9a52503d559c67, 0x3d5197f13d4f6767, 0x3d1695ba3d15ea20, 0x3d01be4d3cf645e6, 0x3cf620d13cec2433, 0x3cdf9dae3cb07c7e, 0x3ca805783ca066c9, 0x3c9e17933c7d3cfb, 0x3c59ffc63c554b48, 0x3c4714db3c1dd067, 0x3b515c863b3b0b63, 0x3b03bd613ae0c467, 0x3adf77d33ac8f1b9, 0x3ac695423a6a3bc1], fw [0x46c05aa246b0beaf, 0x46b0ba4f469c675f, 0x469720374694ff9c, 0x46917f46468f46bd, 0x4686585946786ebd, 0x46685401465e89bc, 0x465a4715464c7338, 0x463c808146308974, 0x461c59904616c2bc, 0x4602676645fdaa39, 0x45e403b145e3f58c, 0x45dbdf2245ca7573, 0x45a1ffbe4566a37f, 0x4562e5f1455c9a2d, 0x45512bc3453f5939, 0x453049d245257ee5, 0x44f1fff144ef7343, 0x44cac6b644a709ef, 0x44808c274455a3f7, 0x4431be66442c3622, 0x442607c04416b4ae, 0x43f5aa8f43ec2f95, 0x43e7b678436a3a1e, 0x435f31cb435a7100, 0x43516e3043281b45, 0x4314e9674310c0ef, 0x430da49d430aba62, 0x42efe86a42ecc649, 0x42d6ddb942bec63a, 0x428503424281d0de, 0x4262d9fb425fdfb9, 0x4249272b4237c22c], fw [0x4d1fb6c44d09265b, 0x4d0718184cdc0187, 0x4cabfe124cab4015, 0x4ca0d1254c7971d3, 0x4c58177f4c4b4714, 0x4c36fd284c362990, 0x4c2e2b364c0f1e9b, 0x4c0b1e2a4bc1fe39, 0x4bbac9324bb41295, 0x4badeeec4b7e7d29, 0x4b6886694b53b581, 0x4b52094b4b1ebeda, 0x4ae613504adbee78, 0x4ad7f0124ac5c37c, 0x4ac41aed4a8dc6b8, 0x4a84547d4a7c9c4c, 0x4a2789184a24fd4a, 0x4a14a83c4a0e9e40, 0x49c3e2cd49b43357, 0x4989863f49714b64, 0x4912667e490b0d77, 0x48b9bc2648b35b1c, 0x48a6a680487372e0, 0x484e5f9348369895, 0x481de11848147f90, 0x480876fe47ddaca5, 0x47dc710b47a07bc3, 0x476ecd24474368c1, 0x473f4e134739b03b, 0x4719668047138634, 0x4712740846ee9ee4, 0x46e76b2546de1066], fw [0x544a524a54369362, 0x542295b054160a9b, 0x5411b8ce53f6d13e, 0x53be120b53a04a29, 0x5396fd37537d1264, 0x5365e3b853473041, 0x5328038352ee825a, 0x52eaf2b35294bb05, 0x526d37475268e8fd, 0x525f65635232bd4b, 0x52327e18519c8d30, 0x519b01aa518ad2fa, 0x5189f44c516c3bac, 0x5148d3fe50d152cd, 0x50c93f0850b89642, 0x5065577d505d0904, 0x503ad4385030a6a4, 0x502a394050293280, 0x5005f6e14ff68f6b, 0x4fcdef774fad2568, 0x4f8f17944f4652c9, 0x4f2541c24f0c2097, 0x4ef359514ef17b1d, 0x4ef146d44eef68bb, 0x4eddf96d4ed6a122, 0x4eb88e464e913c60, 0x4e7cba044e7ab409, 0x4e6526424e15fb89, 0x4de151b74dbf41dd, 0x4dbdcd364d9fad98, 0x4d9d59984d64e7e0, 0x4d57e49c4d571a23], fw [0x5b696a6e5b65bba7, 0x5b52dde05b0c7dec, 0x5adddfa85ac13979, 0x5aa79e555a28749b, 0x5a14854c59ed8ad5, 0x59d99b3c59ce5ef7, 0x59c174b759aa9073, 0x5981813e597e1ec0, 0x59666351590bb71c, 0x59079f5258c2013c, 0x58bcb72158b688bd, 0x584ca933583c69be, 0x58110a6b57fbc7ac, 0x57e80d7d57e542dc, 0x57ce6993578d424c, 0x578c1f31577e5b8e, 0x5770092e5761afb0, 0x5757d578574f6a90, 0x571c52b85704e659, 0x56c76bcc56a19fda, 0x567a0d385663a324, 0x5635d068562ac6c0, 0x561d9ba1561d76a1, 0x55c8f68955ba3333, 0x55b52e07559a84d0, 0x5590a7575586271c, 0x552b3b7854c78ca9, 0x54be49f85497c9c3, 0x5497b44d5490d9b5, 0x548bc4645483c01d, 0x5470f8a6546d3474, 0x546a596a5455d5ef], fw [0x622e625d620c6a7e, 0x61f423dc61cfb3b1, 0x61a7a24e61a2804c, 0x6197e774618d8fa1, 0x612e6051611e0726, 0x610bde6761051862, 0x60fdcda560b336c5, 0x6088fda2607e0e4b, 0x606ae09d60253dfb, 0x6014faf5600fd333, 0x5fba00f95fb2214d, 0x5f746a735f4909bc, 0x5f3c5e705f387574, 0x5f2baf1b5eee97be, 0x5eb26eb25e4dd65b, 0x5e24d1785e2199b9, 0x5e0b81d95df59299, 0x5df01afc5ddebd69, 0x5ddb85785dafd6ac, 0x5d941be65d7b6474, 0x5d7321cd5d726b28, 0x5d5cb6645d3fd284, 0x5d1a65af5cedc89f, 0x5ce5ddbb5cdfa30b, 0x5cc80cd75cb7531e, 0x5ca71d2e5c8c1a20, 0x5c7269385c455f27, 0x5c350bd25c28b4ac, 0x5c1ee00c5c1cdaa3, 0x5bff6b3d5be5791f, 0x5b9f5cf65b9abc3c, 0x5b8c93c95b6be2d5], fw [0x68720b4f6867a730, 0x685b89fd683e8f0e, 0x682fdff3680cf7c1, 0x67fb123167f60ae0, 0x67f3f18a67eeba5d, 0x67e8689567e16ad8, 0x67a880596771ecc0, 0x6771a9c76771a4a8, 0x675bfb226743ea63, 0x67409f0b67325f68, 0x671c4245670e8510, 0x66ec172b66e95e5d, 0x66c0262a6678db9c, 0x66745b8c666ebcbe, 0x662dca1965fa7210, 0x65b93e5c65b794ea, 0x65a7485b6582e146, 0x65814263657e1326, 0x657427eb6517cc17, 0x6501786664e85075, 0x64c1b05c64bd78fc, 0x64b3ae926498186a, 0x6497f36a644e77ce, 0x643fc8cb6438bfaa, 0x64289bfc642480bc, 0x63e1300c63c82f21, 0x63c404a06377052d, 0x631f22ee631db330, 0x62c1009662b3704d, 0x629d8e776294e075, 0x6260574b6249f6e0, 0x623fc7db623d024b], fw [0x6f4229726f3c381f, 0x6f34b00b6f2fef72, 0x6f0f45b96f0c4a31, 0x6f069b796ef3bc18, 0x6ee752d26eb68d5b, 0x6eb0a98b6eaaea42, 0x6ea814da6e99f87d, 0x6e2c374d6e291899, 0x6e2688966e0bae9b, 0x6df946326da52ba9, 0x6d8c44b26d7378ad, 0x6d3f85a36d056c78, 0x6cfe84b56cee0ee6, 0x6c637f306c5a67ae, 0x6c5a573c6c3d673e, 0x6c35cbfb6c3145cd, 0x6c2e4c9f6c24f1e0, 0x6be919a06bcddd8b, 0x6bb2f55e6baf357b, 0x6b7f38556b5d4f9b, 0x6b3207946b0f2f02, 0x6b0194af6af0ea1f, 0x6aab56246aa9c76b, 0x6a81bdb26a7f7c3a, 0x6a72d4926a669c52, 0x6a2cf59f69cc4212, 0x697ee291697e7c8d, 0x696fe630694bfb32, 0x693d50d369263a9e, 0x6915aeba690b754d, 0x68beb79b68a658dd, 0x689c1a896876b011], fw [0x75fd177175f67ca3, 0x75f32d0e75b92038, 0x75b495a775ab9742, 0x7577881e7552a91a, 0x754aa5d7752bc669, 0x7529f73f750807ef, 0x7501b0fc74a3fafd, 0x7491066b747df24a, 0x745d9c45740733bb, 0x73f9baa073f5a23a, 0x73ef270573e598e4, 0x738809c47384657b, 0x7382542173526ce4, 0x7350b2e8734d7145, 0x7341cc167330f7a1, 0x731d8c6772db5a7b, 0x72ba5e857273febb, 0x72439b127221ee68, 0x721e8d2f7211a039, 0x71ff533871eb6cbf, 0x719903bc7193f0ed, 0x718387a771678b91, 0x714c2930711922f5, 0x710f5d3e710c5277, 0x7108dfb370fa32ac, 0x70bc34897071b340, 0x7049f83d702fbd14, 0x702b3772700ca4f6, 0x6ff334c66fdf1e83, 0x6fd09b016fcfd635, 0x6fca2c356f8191f8, 0x6f612a506f4a1f67], fw [0x7c799ada7c46c7d4, 0x7c3c29517c39c055, 0x7c3711a47c2fc0fe, 0x7c2920f37c1f2555, 0x7c1457707bb8d5ea, 0x7ba93a047b9ce362, 0x7b6a194b7b6974d1, 0x7b64581b7b54ec8d, 0x7b50c67d7b459b89, 0x7b069f3d7af355ee, 0x7ae1bacd7ad39c40, 0x7a9e77e77a93e416, 0x7a846aae7a81c23d, 0x7a7771587a58f1b6, 0x7a443ce17a14435a, 0x79f646f279f51fe4, 0x79be7ac7799cb769, 0x7992ad2c798a8421, 0x798591cc797e6b20, 0x790a435078dac404, 0x78c98e4678c3de79, 0x789dca71786b041a, 0x7828ac31782872cd, 0x780aef6c77dee841, 0x77db3bff77a0b827, 0x77a07b4e778ccb2e, 0x77878fb9777eedad, 0x772c617277229af8, 0x770ff41a770005f4, 0x76ff1e9476a8c36f, 0x769e5bfa768ce2f1, 0x76572acb76516031], fw [0x8221d24b81c9edee, 0x81a7744b815965e6, 0x81552efc8137c7fd, 0x8136d955812c5a99, 0x812bd0fa8121dbbf, 0x810a247f8101fb74, 0x8101916e80ef3aca, 0x80d37543809987cd, 0x808a116f807c6320, 0x8076551580507460, 0x80463918802e17b9, 0x80134b26801318a8, 0x80006ac87ff45f41, 0x7fd235017fce3f18, 0x7fb70f827fb25554, 0x7fa83c757fa609f8, 0x7f8dc8a17f687fad, 0x7f5dab027f5a4b74, 0x7f3e6ee17f3987c1, 0x7f3709277f00b767, 0x7ee86f5f7e9b53dd, 0x7e7ddea07e07b0b7, 0x7e00a7fc7deb3a68, 0x7de614797dd1f538, 0x7daf52f27d9fe987, 0x7d938aad7d83974b, 0x7d78a7f47d4afe00, 0x7d3f860c7d3bf1dc, 0x7d3b28297d3902f9, 0x7d2b06e07d163ad1, 0x7d1092f17ce4e425, 0x7cba27867cb6f4fa], fw [0x8896efee88895f89, 0x8887e65b882974d3, 0x88123ed5880f0882, 0x87fa51c787eb83c8, 0x87e6f22287e197fa, 0x8792c3cb8787a3db, 0x87873a5e8716ec8a, 0x8716823486ef2c8c, 0x86e65a1a86d4e1b8, 0x86d4711b86a72bed, 0x86935cc3867899fa, 0x8673e32e866077e1, 0x865dcd678655b8c8, 0x860ba72685f95cd4, 0x85aff7168593bb5d, 0x85773019856ac89b, 0x8542532d85390285, 0x852092578516a64f, 0x84f64e6084ee4bd5, 0x84edecc084e7a5f8, 0x84b76fb484779c78, 0x845280d3841d5dee, 0x84174637840efbed, 0x840ed8b683ebca88, 0x83d5198283a50af6, 0x835da97583398d84, 0x82b4bbd2829a6750, 0x826dc177826adfc6, 0x82614729825820fd, 0x82543067825350a9, 0x82510723824d1d4e, 0x8248cf878233336d], fw [0x8effb4438efe56a8, 0x8eb5ded68ea8d5d0, 0x8ea7a4d88e75a78d, 0x8e7145988e64fceb, 0x8e56b6ea8e4953c2, 0x8e4157aa8e19802d, 0x8deca1a48de7b5bc, 0x8de0e1d38dcfe85e, 0x8dba6a938d6ae55d, 0x8d448cec8d3cec5a, 0x8d093b0f8cf70dd8, 0x8ce146248cdb02e6, 0x8ccf96308cb8cbb8, 0x8c78d53b8c56d318, 0x8c2824928c222f75, 0x8c0e36518c004605, 0x8bd640398bd0725a, 0x8bab43348ba1b7d6, 0x8b950d668b6f671d, 0x8b1369558b04b566, 0x8af523748ad38119, 0x8ad2db2f8ac04787, 0x8ab0f21f8a9ca568, 0x8a673b158a4d685d, 0x8a1b763d8a1a123e, 0x89ee717289ded4e4, 0x89b6cae089ad2371, 0x89ac052089aafe60, 0x89a91121899f5c4c, 0x899a36a389952f3d, 0x894cf98288e4d274, 0x88d772c188c0c09e], fw [0x959fb1c5958f95e8, 0x956494c395589e13, 0x953da2bc951b403c, 0x95110daf94f7856b, 0x94e0141094df0202, 0x94cdba0e945dd1ec, 0x9452d8ea943c547b, 0x943a5dfe93f78b05, 0x93f57d5593d4a047, 0x93cbf07793c92d99, 0x93c6c65093c14d9f, 0x93b82ae1938e6f40, 0x93768bbe9373ccb2, 0x933ce02e933ae990, 0x9330c3bb932c5c53, 0x931ca05192e0732f, 0x92dcd81392ccfd9c, 0x92c7c1ee92a22418, 0x9281dfb292144e12, 0x920aeb2c91fba800, 0x91f5689791ec3c74, 0x91e20d6f91ccd292, 0x91c1df2291897ef2, 0x917bd3b8916671ad, 0x9154187d91377757, 0x9128870390e1af30, 0x90c27a37907ae163, 0x904e306e903d2586, 0x8ffbd9188feb986e, 0x8fbfab628fb3ec8a, 0x8f64ca8d8f6375b9, 0x8f50d2d88f2b15c0], fw [0x9b6312bb9b525b5b, 0x9b4ff83b9ae13c3f, 0x9ad1f0db9acaf121, 0x9abcd3c99ab260e3, 0x9aae1f9b9aa9c166, 0x9aa21da19a86a5cc, 0x9a6d54d59a5aa48e, 0x9a516b119a3d3b2d, 0x9a05244599fcc0bf, 0x99b7e3b199a5e2e4, 0x9993c007999311e5, 0x9987851c99720d60, 0x994e153599460d91, 0x9933862d992c7a5e, 0x991ccf5d98f63653, 0x98e12cc498bb5797, 0x9877d1ee9870639e, 0x98223bf597ff2db9, 0x97dec6e597de76c9, 0x97d2ff6d97c4603d, 0x978aae299783b694, 0x976c188f97608949, 0x97574802974ac5ed, 0x9734721f97145f5f, 0x9713f5ba9713ea3c, 0x96faa57996ec45fa, 0x96da6ae496ca6986, 0x9680c15696616eeb, 0x96510e6b960d4094, 0x95f3a59c95c78a8d, 0x95c147ab95be2fce, 0x95a9b6d295a0abec], fw [0xa343e62fa33fb69c, 0xa335f557a32ddd6c, 0xa32bb4dca3000716, 0xa2cdc712a1e8df15, 0xa1d9b83da1b63cfa, 0xa1a0ce30a10d92a0, 0xa0fd05d1a0fce324, 0xa0f4a985a0e23e0c, 0xa0b634b1a0aaa4c7, 0xa0a6cd53a09d18f4, 0xa08a3c75a057dec5, 0xa041f20aa0300038, 0xa009b9589fed9375, 0x9fe786f39fce9546, 0x9fce1e739fc8a3b7, 0x9fbf1ee89fb5955d, 0x9f9fd3309f67203d, 0x9f48c10d9f10c60c, 0x9e9097599e8d9267, 0x9e6d41fd9de4c46a, 0x9dca12b39dc978a7, 0x9d9f6ba59d99e744, 0x9d8c76739d8c0c4b, 0x9d73bec79d72786e, 0x9d48e7fb9d2147b2, 0x9cebc3a39ce3aa3d, 0x9cb066f29c9b1082, 0x9c96089f9c5da07c, 0x9c3c08ff9c347a81, 0x9c27d9e29be53d74, 0x9bdbf4189bd7a169, 0x9bb8eb049b908460], fw [0xaa40bd7baa299497, 0xaa1b09e8a9f7b3e1, 0xa9f39412a9f0bad9, 0xa9ae96c4a9988c86, 0xa98fff8fa9335940, 0xa92a9692a91b84a3, 0xa8ff952ea8d36d33, 0xa891ab78a8909669, 0xa85ce271a83690f0, 0xa81bc45da7fefa12, 0xa7f5ce17a7b470c2, 0xa793fec8a763142a, 0xa75e824ca7485eae, 0xa72cc89ba70f63f7, 0xa6ff63dfa6e46362, 0xa69f336fa66a0306, 0xa63debb1a63123c9, 0xa612d8c8a609ef31, 0xa5c49954a5b25a12, 0xa58d1a92a58321bd, 0xa57f3127a57271d6, 0xa559fa22a53f273f, 0xa53b9625a53437c7, 0xa4f4eeaea4f2346a, 0xa4ca144da4c9349d, 0xa4a73bada4a47bc2, 0xa49e2864a47deaa1, 0xa44b1adda44a141d, 0xa4286f1ea4274011, 0xa3ffbe00a3f4a072, 0xa3e083bba3dff8f1, 0xa3b06797a3440966], fw [0xb1674ac3b10118db, 0xb0f224aeb09cc053, 0xb084ddb5b06daf09, 0xb03fc1a9b03b1fa7, 0xb019bca9b019ac15, 0xb0071360b0009228, 0xafd0b7b3afc53348, 0xafc03e93afad9b86, 0xaf725633af5803d9, 0xaf3cd230aefc9108, 0xaee0a129aec3a384, 0xaeb8c0a8ae6fb227, 0xae358022ae2a2bb4, 0xae28d976adf1fecd, 0xadcb7210adc6167e, 0xadc02ad7adad8f9d, 0xadaa05e4ad50e2e7, 0xad452d8aad15ef4c, 0xad09d5a4acf95365, 0xaccdc1ebacc2da71, 0xacb2d885ac697d73, 0xac4b5ad1ac3a751d, 0xac2a29d0ac06f33c, 0xac01d777ac00e103, 0xabc7215caba05ce5, 0xab5fb439ab475ad1, 0xab3478acab0c5edf, 0xab057fd3aace0914, 0xaac5bd50aac59887, 0xaa9b3962aa9aeed5, 0xaa95e545aa6ea442, 0xaa6cb331aa560779], fw [0xb78273dcb713c262, 0xb6d62a48b68b5356, 0xb64ca714b6343f13, 0xb62c6007b6271fa6, 0xb60936e1b609171c, 0xb6074463b5b5cecf, 0xb5b476ccb5a9b818, 0xb599218db58136d6, 0xb5626316b521cbf9, 0xb516a1f9b504a4cd, 0xb4efd8ceb4e380be, 0xb4a3cf83b4a17ced, 0xb4909169b475cb12, 0xb4706bc8b46eec2b, 0xb4610d8eb4593082, 0xb44ec3afb4115cca, 0xb3cf3869b3ceac5a, 0xb3bfa382b3a33331, 0xb39b03c0b3954c10, 0xb392df65b36f6b77, 0xb34dfd28b33e98af, 0xb33e758ab3372981, 0xb316c9d8b30f795b, 0xb307620eb2fe629e, 0xb27fe1acb27295e4, 0xb271eda7b26ff709, 0xb25294e4b244149c, 0xb1ff9f06b1fa6691, 0xb1eccffab1d7b0b7, 0xb1b7ee17b1a83e4d, 0xb19c4658b1938fb5, 0xb18b8b6eb18942d9], fw [0xbddab73bbdc77cc7, 0xbd90c8f3bd770a1a, 0xbd6cdccfbd493af6, 0xbd471c3bbd268096, 0xbd255843bd0016a4, 0xbcb681cbbcb02f06, 0xbca35931bc5b40d9, 0xbc4e1ef0bc4a4b72, 0xbc304e29bc2143dd, 0xbbb44b66bba8efbb, 0xbb92ce5dbb73d02e, 0xbb557f85baf66ad9, 0xbae6933fbae107c7, 0xbabd17c9baa3a79f, 0xba95fb2fba8e2097, 0xba7af32eba7aed1e, 0xba69427bba68631e, 0xba231d01ba15b950, 0xb9fb5dfbb9f888cd, 0xb9e76e5cb9d5c75e, 0xb9cec116b9a64a15, 0xb9a2624eb99aa7f8, 0xb986788ab9762b21, 0xb974ad10b9687bf4, 0xb951985cb94d2a78, 0xb931ce38b90e27b9, 0xb8f18dfab8bc9295, 0xb8bab5b0b8a71ad9, 0xb8686964b850c338, 0xb81d1fbdb7f467f5, 0xb7e9e878b7d83c85, 0xb7c0386fb79a0203], fw [0xc37f2196c37b07cd, 0xc34cc903c33f7e85, 0xc33813e5c32fb5e2, 0xc32b9494c2f71195, 0xc2ea1fa8c2e45954, 0xc2e0c8bec2e093ae, 0xc2c5b84cc2bada1a, 0xc298bc0ac254cc59, 0xc2526e93c23b0591, 0xc23ab1eec2151761, 0xc1e74f6bc1db32cc, 0xc1d1d80dc1bb79e3, 0xc1b7af6dc1a23a83, 0xc16908b2c15c469d, 0xc1488c37c129c334, 0xc0fd4144c0fca8a0, 0xc0a1b997c09b3d87, 0xc060f342c031f09d, 0xc022127ac00eaafd, 0xbfbec516bfb57ef7, 0xbf91c6dbbf8cec3e, 0xbf7ecf6ebf789ef9, 0xbf650db1bf4806ae, 0xbf3413bdbf2be653, 0xbf13bf44bedf7bd9, 0xbecc37c1becc12c1, 0xbeaa4b9dbe93b62f, 0xbe93217bbe81c16f, 0xbe78e90cbe63b0d7, 0xbe515288be35d141, 0xbe2bd947be29efca, 0xbe138b2cbe102751], fw [0xca89830cca871420, 0xca82779fca58040c, 0xca528a8bc9e7fbbe, 0xc9cffc4ec9b38a78, 0xc99a388bc97874e1, 0xc95892fac9539160, 0xc9461473c939111e, 0xc923cb3cc887a281, 0xc87e7de2c8451aac, 0xc82f5cd9c812d040, 0xc7ffa7a6c7e10f37, 0xc7a8eb61c7a18823, 0xc79e5bd6c770042d, 0xc76e6d84c76e52e2, 0xc7542fa5c73553b3, 0xc723386ac7021350, 0xc6f24dbbc6e67138, 0xc66ee6efc6531056, 0xc63b8affc601c93c, 0xc5fcce90c5f9ea83, 0xc5f2a2fec57e7b62, 0xc5664b30c55ac9d7, 0xc5509ad2c53a5c6c, 0xc511135fc50b1e72, 0xc4e93629c4a3b3ad, 0xc49e3e6dc47abc8a, 0xc46ad9dac45023f7, 0xc42741e3c4021d59, 0xc3f3e27cc3f17c9e, 0xc3e906f5c3d91fc5, 0xc3ca0a0bc3a82563, 0xc3a434fac3802856], fw [0xd134ac7fd12d3cb6, 0xd11a0eedd10af2e4, 0xd0af09edd0a54aee, 0xd09f1921d0953492, 0xd088bba6d07a8c30, 0xd031db5fd02c8209, 0xcffe6b6acfb284c5, 0xcfa2eee7cf98e9c6, 0xcf75ce2acf74cf22, 0xcf61647ccf265880, 0xcf1e814acf17d7e0, 0xcf1161c8cefb2dfb, 0xcef54c0ccef33810, 0xceb689f8ce9d15a0, 0xce66cef7ce5030d8, 0xce47de54ce308093, 0xce281c9fce17288f, 0xcdecc4a4cdd8dd26, 0xcdd88412cdb3db28, 0xcd604031cd3da743, 0xcd007f89ccfe714e, 0xccf59892ccea6fe3, 0xccde1e24cc8be5b7, 0xcc85efd1cc672cae, 0xcc5ec416cc58f41a, 0xcc3b3715cbe9af5e, 0xcbc767a3cb9bb127, 0xcb437c95cb20ced7, 0xcb0b1996caf93b8c, 0xcaf46434caf02de0, 0xcae20e47cab95350, 0xca9d174bca8eaa90], fw [0xd8637c11d857677c, 0xd83d4b2bd83255a9, 0xd7eb63d0d7e0984e, 0xd7d9676bd799eceb, 0xd785ff5dd75c67ab, 0xd759bf8bd710e11d, 0xd700c7e0d6f3e332, 0xd6e42f66d6d4cba8, 0xd6bde025d6adb22c, 0xd68577f0d683cbee, 0xd63bebf1d63adcfd, 0xd62691f2d613f09a, 0xd5e4cd06d5c4974a, 0xd5bc7763d5b8b1f7, 0xd5af5738d5af282c, 0xd563f67dd55dd697, 0xd5399ad3d530263a, 0xd51286e3d4e0a97a, 0xd4b0b7d4d487bd8a, 0xd47155fdd43b212a, 0xd4342cc3d41c74f3, 0xd41540ded40a4cb4, 0xd3ebddcfd3e8d89f, 0xd3be7fa9d3b15db7, 0xd3523c18d341311c, 0xd34070dad2ca5989, 0xd2bc357ad2b8fd4a, 0xd29600a0d25c38d7, 0xd2494660d24486d4, 0xd2218999d20fd340, 0xd19c5fc8d17db7ab, 0xd167b91cd13910eb], fw [0xdf2513e6df115d03, 0xdf01ed76dedd54bb, 0xdeb603a7dea4db9a, 0xde9ed0eede881cb2, 0xde7aec42de5cc941, 0xde428a2ade119e8f, 0xde01453addc9f2be, 0xddc8c3a8ddaf4ade, 0xdda737f4dd891065, 0xdd8189e0dd685069, 0xdd5685c1dd223128, 0xdd0719e9dcebfce2, 0xdcb349b8dcb007c6, 0xdca1ea48dc7c29b4, 0xdc653676dc00b158, 0xdbfa90d3dbdc1b19, 0xdbd6de35dbd234d0, 0xdbd21b99db90b05e, 0xdb845e9edb7b90b9, 0xdb6047a0daf33149, 0xdaecfefddac7dbd6, 0xdaad9bbadaad35b6, 0xdaa7c567da9cf163, 0xda93450bda8b629c, 0xda770996da2c88c3, 0xda289933da17380f, 0xda161540d9b77150, 0xd9970a4ed95550fa, 0xd93f3c9fd92382b8, 0xd91f5600d8e0cf8f, 0xd8e03a75d8ba29c8, 0xd8a0d4ccd86ee122], fw [0xe5581463e52873c9, 0xe51d6aafe4eebd73, 0xe4c926b1e492b2b5, 0xe47fd12de4787a78, 0xe46fd801e4696012, 0xe43b4887e4156345, 0xe412f43be41131bf, 0xe40bc095e3db48d1, 0xe3daee37e3bfca86, 0xe3aef73ee3845756, 0xe37cb2bbe37286b9, 0xe371b475e3697849, 0xe33aa035e33524f9, 0xe3271cc1e32198b5, 0xe31a1a64e2ed3ca7, 0xe2ea2bdbe2e9d287, 0xe2c779b1e2b7ecfe, 0xe296892ae2900e71, 0xe27ec422e26b1e6b, 0xe2140c48e2123c9d, 0xe1f75103e1f5b811, 0xe1efe793e17bc3c8, 0xe1643569e1590a57, 0xe15522d4e12a1cac, 0xe11ff344e1146a4f, 0xe0feba0ae0f088b0, 0xe0c5f425e0a6062c, 0xe07341f7e02165e8, 0xe0162cefdff721d6, 0xdff065ccdfc60d9c, 0xdfb9cb21df9fdf5b, 0xdf9e6efedf8bbb11], fw [0xeb597c97eb54998f, 0xeb475358eb1615c2, 0xeb093c57eaf86c92, 0xeaf7e740ead92f70, 0xeabdf3dceab6bff1, 0xea788a0eea5dda9b, 0xea55ca1fea31ff8d, 0xea257559e9feb285, 0xe9e86c2ae9e22948, 0xe9df116be9c90910, 0xe9bc2b49e9a47132, 0xe989b3f0e939ee9c, 0xe8e5f8bbe8ddaefa, 0xe8cf7150e8c6eb88, 0xe8c0e930e8824880, 0xe87f9e0ee87a7443, 0xe872260de8568ded, 0xe84f6f66e84bf731, 0xe849606de80fcc8c, 0xe7ff1ecce7fceec5, 0xe7b74c02e7b38b5b, 0xe79426c6e75242a3, 0xe73e2569e72e30e5, 0xe71df005e6ddf8da, 0xe6da5491e6d84337, 0xe6d2aec7e6be9631, 0xe6bcfa33e6a3605b, 0xe6a149c6e649a2da, 0xe6438a1ae6317b91, 0xe61af7b6e5abf5b0, 0xe5aa608fe5769d3c, 0xe56c1221e568f3f4], fw [0xf30eed7cf30cfe98, 0xf28be076f279ba4c, 0xf273f523f257c980, 0xf24d8643f238dda8, 0xf2204cccf20230f8, 0xf2015c4ef1f142f3, 0xf184b71ff182188f, 0xf17e8d0ef17914b4, 0xf1755a4ef15cd0e2, 0xf1569712f142294f, 0xf142044ff0de0a46, 0xf0ce91a1f0a13d0c, 0xf0958e42f091269e, 0xf06e1585f05ed673, 0xf035d5bff00ae413, 0xf003587defe080c7, 0xefd4c8edefa913e8, 0xef9cb6eaef4c65e1, 0xeefc63eeeef407c5, 0xeee9d8c0eeb812aa, 0xee96eeaaee88e2ee, 0xee4bea2bee41f859, 0xee3b3b88ee0547c7, 0xeded287bedcf2222, 0xed05d3f1ed033726, 0xeccfc908ecc76af3, 0xec802e7eec7d3001, 0xec603266ec5055f0, 0xec1f7d5cebebac81, 0xebc948b5ebc0f330, 0xeba78e9ceb894a70, 0xeb71af86eb6e4415], fw [0xfb6dd40bfb6ccdef, 0xfb4daa38fb3a00bf, 0xfad0997bfab5bf80, 0xfaa35717fa9ea9fa, 0xfa33ba65fa2ad0ce, 0xf9e1dda3f9b6d977, 0xf9b3a5f2f9a8c2ea, 0xf96f3fc2f961963c, 0xf9551964f93ef47e, 0xf93dc1abf93d1a7c, 0xf92bc105f91af01f, 0xf91392bbf8ff4f23, 0xf8b98a06f8adb233, 0xf8ad59e8f834dd90, 0xf8209f9df814e0f7, 0xf7daf5fcf7d0531f, 0xf7c2f3f4f78d0d4a, 0xf75f05eef6c751b2, 0xf6710c56f6455f78, 0xf631204df619e983, 0xf5a9092df598dd67, 0xf55b8b77f55069c2, 0xf54cb95df52e743d, 0xf4d92a81f4c7aef0, 0xf492797af4733112, 0xf452913ef41bb58d, 0xf4061d57f3f50464, 0xf3dddf91f3c98777, 0xf3babfbbf3800e91, 0xf37fc04cf3693a3c, 0xf34a4e57f33b7534, 0xf31e6c71f31c73d8], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff47d34fff41730, 0xffe9dfb5ffe0836f, 0xff683c6eff17d325, 0xff13ba70ff03254a, 0xfef956cbfee27f84, 0xfedfab3dfed2466b, 0xfebc284cfe9b7307, 0xfe9939acfe8d94ce, 0xfe8cea52fe78a122, 0xfe76e916fe167ba4, 0xfe119c76fdfa2217, 0xfdf5ac81fdf2dc96, 0xfdbd2a2bfdb96e23, 0xfd81f05dfd7e058e, 0xfd4bd5ebfd473f1e, 0xfd21f82efcff0037, 0xfcfcd3adfcf44ed0, 0xfcce94e3fcad6074, 0xfc625f8efc5d09a1, 0xfc4c6843fc273aaa, 0xfb874da2fb73b285]]
def HTl7 : List ℕ := [fw [0xbe11a110b96a138, 0xb83789e0b2e3e5d, 0xa946ad309d68a46, 0x9c1273409bf5bf7, 0x9baa3db098ef50f, 0x9761a9c0952a214, 0x948828b091f15e7, 0x9033c6e08f5d8bd, 0x8c78dc908866982, 0x87ac765086697f7, 0x8142a350811eda5, 0x79ad51d074888d1, 0x73c4af106ca07e5, 0x6a057dc065b4bce, 0x5f3e1cf050c7f74, 0x4e9564e04949639, 0x46156430401eb66, 0x3f6c16603f04dce, 0x3e4c43a03c3a02b, 0x383eef003819c5a, 0x3412cfb03394fef, 0x336f3db032ee31c, 0x2fb711b02af57d6, 0x2aecbc70283529e, 0x27b232d0259509b, 0x24dfb68022e1c95, 0x1fcba0401ef98c8, 0x1e00e7601de820b, 0x16feaba01600119, 0x1520d140132b451, 0xdfbe7300b7d024, 0x701d18004c77d7], fw [0x1688e5ce1650239a, 0x16157320160357d7, 0x15e232bd15cea21e, 0x15c690a515965abb, 0x158b6b64154f2993, 0x15332fc314da09f0, 0x143ae944141a7bd9, 0x13f132cc13eb3ddf, 0x1388d9d8135adbf7, 0x12c26f0e12aa2978, 0x128844d0126047c3, 0x125f4103125b273a, 0x120bb40111d9b573, 0x11c478c111c0b31b, 0x119af98711985cbf, 0x118c32471178db77, 0x10c76ed810bb5239, 0x10b1f77a107736cd, 0x103ec8bf103c660a, 0x1028aba41009e2a1, 0x1007ba5f0f12100a, 0xf0231e70efe4151, 0xed0956f0ec5a618, 0xe9ee4830e73fed8, 0xe71e6480e3f9aae, 0xe0c05c00de72f8e, 0xd73d59c0d6c9ab4, 0xce761ec0ce1c8d3, 0xcdd11080cd1eed3, 0xcc3bcab0ca79c34, 0xc60b7a40c4cfc3c, 0xc295a630c045c5e], fw [0x24a4b6b7248c5432, 0x247d0dd42407ef94, 0x23c0c8e723be06a4, 0x2367dcf723587df5, 0x230b7fd52306e725, 0x22fc946022f5604b, 0x22ea6c2122209047, 0x21c66e672176200d, 0x2124a6412101a906, 0x2047d88920193058, 0x20177afa2014cbec, 0x1ffe47381ffca0ff, 0x1feb12511f856a5b, 0x1f7553ff1e54ee8f, 0x1e50fa471dfea0b7, 0x1ddb4d681d96a965, 0x1d46ee641d083c0c, 0x1cf841581cee7ba1, 0x1ccce4111c0edb77, 0x1be09ef61bde90bb, 0x1bbe3d911b6c0524, 0x1b474c1b1b3ee383, 0x1b1b56821b0f0dd5, 0x1aeb68941ab6df82, 0x1a974b411a7bd094, 0x19eb3903196ec9fd, 0x195455dc193b7481, 0x193881ec19382379, 0x1833b0cd18150f5e, 0x179238c11767c1ee, 0x17253a19170f7c46, 0x16c12ea416890ace], fw [0x31a7991e314b3dd8, 0x3127fb8b30f452a8, 0x30d7707030d00700, 0x307f34682fee1a50, 0x2fedf7192fded977, 0x2fa613922f862599, 0x2f78142a2f018555, 0x2ed5d6892e7e8e6b, 0x2e0533532df17c70, 0x2d683c1f2d5b0baf, 0x2d3ce8ae2d344d5f, 0x2cf1bdfc2ca8e315, 0x2c8757612c78a630, 0x2c692fd22c025095, 0x2bf28e892be73956, 0x2bbaab572b936925, 0x2b9198b72b8209b5, 0x2b3cee652b16278a, 0x2adab0402abc3a86, 0x2ab6fda22a5bb026, 0x2a40670d2a056f61, 0x29cd1e6a298dbb27, 0x28f7577c28f634ad, 0x28de8b6b28425295, 0x283570672803a225, 0x279a4935277c01c5, 0x27439b7e26c0b7bb, 0x26661eca2639def8, 0x25f1008a25d4029f, 0x25b4eb15256f2901, 0x2563eb5b251c0b5e, 0x251b0bae2506b15f], fw [0x3e067f4d3d2217c6, 0x3ce567343caf418f, 0x3c2229be3c09ca4d, 0x3be5f35e3be35693, 0x3bdb1c7b3babbbf8, 0x3b5d4f6e3b4051d3, 0x3b30755d3afb70a7, 0x3aa1129d3a6969dd, 0x3a4e63823a18a1a8, 0x39e95bc439d806ad, 0x39c00036399e1349, 0x3935e98c3931803b, 0x390594c638c201b0, 0x389c4ab63884909f, 0x3869d35d381a0e09, 0x3808dd8b37bdce67, 0x37b4333937af90bd, 0x37a1089d372c169e, 0x36df3e3935be1847, 0x359d19a0358b4883, 0x358a41c335816933, 0x354e9bd934fb1723, 0x34db3608349fdf01, 0x3456bca934089336, 0x34057e9e33fd8a1c, 0x335899e5334ff76e, 0x33497f7f331b67f4, 0x32ebe00232d104d7, 0x32b4001b328aea30, 0x326476c3323d10ca, 0x321abfa231fa39d1, 0x31ca4b4831c9f1f4], fw [0x49b0b8e84995deed, 0x494fc316490af03b, 0x4904e81e4893c55f, 0x486beecf4852614f, 0x483538d1481de118, 0x47df6e9047bd7b7d, 0x4799a973478d7955, 0x4700bf0a46917f46, 0x464c733846308974, 0x45dbdf224566a37f, 0x45512bc344fa08f0, 0x4489289a4484a682, 0x4478fcd4444fa701, 0x4430892f442cd8ca, 0x43b949ee43a7ce5d, 0x433fccac42d523d1, 0x42bdfefe425fdfb9, 0x423f22d2422a6dc4, 0x421f43ff421b94a1, 0x42028d5742018697, 0x41ef0ce941ed1e05, 0x41cfa975417fef4f, 0x4159d9b94155bcf1, 0x4137e8ed4130b455, 0x412da5b04118fd15, 0x40e2506540a8f78e, 0x405934214055ef4f, 0x403cf04f4036b67f, 0x40324a0e40197c61, 0x3f1bfe913f1a07f3, 0x3f0b9fb63eb4559e, 0x3ea6e0513e2c854e], fw [0x58987a41586f1477, 0x583c225957fae195, 0x57ce7156579fd249, 0x575e2e23572d93ee, 0x567a0d38564efe32, 0x55ead1075534fbca, 0x54d8b1c154c2f276, 0x54ad734d54a8bdcb, 0x53fb07c0535ca203, 0x535a0eef529f113c, 0x529b50e2527b2ed9, 0x51feba5151fcdb6b, 0x51db908351ce1949, 0x51bf87aa51b1da85, 0x50d152cd50c6ebd5, 0x505d09045051e3f1, 0x502a394050293280, 0x4fd3e3d54fb71180, 0x4f2b2ada4ead0a75, 0x4e630db24e256ce5, 0x4dfd2d2a4df73423, 0x4dd976384dc29ef1, 0x4d7959194cf69b11, 0x4cf1bbe34cdc0187, 0x4cda41844cd5cbee, 0x4cc2e33f4c9d4998, 0x4c5634ee4c36fd28, 0x4c275e8b4c21356d, 0x4c0f1e9b4c02179b, 0x4bd46e3d4b82e48a, 0x4b77f5334a4df378, 0x4a4ced5c4a1a202c], fw [0x6600d6fb65e194b8, 0x65605ddb65556e84, 0x648dbe3a6462e00b, 0x6460e96d63edc1cb, 0x63b1f05163a07998, 0x6361b73f63590461, 0x63249ad263204b2c, 0x62dcdbd662db065b, 0x62d6447362952d91, 0x6292c7e562460cfc, 0x622ce75d61b0232a, 0x619d2ec06146733f, 0x60dcd0b160a091b0, 0x60724c946042385a, 0x5ffec2445fa45a3b, 0x5f86f0325f7b20f7, 0x5f7727b45f746a73, 0x5f2cacb35f06e1b0, 0x5eee97be5eec7812, 0x5ee7d9c75ed3a714, 0x5e5de8655ddebd69, 0x5dcc135d5d90df48, 0x5cd201235c9ba902, 0x5c6715b85c4b28a9, 0x5c3187085c1ee00c, 0x5bca676c5b9f5cf6, 0x5b244f495ae0c971, 0x5ac139795ab64d4e, 0x5a034d5459f497f6, 0x59aa9073593d519a, 0x58e9190758c88da6, 0x58acc1ab58a92d52], fw [0x71ccb358704c3468, 0x7049f83d6feb60fe, 0x6fe5b1266fd8fc13, 0x6fc84a586f86f16a, 0x6f5fc5206f3b7b4e, 0x6efc918e6ef23c0a, 0x6ea046186e99f87d, 0x6e7182386e603853, 0x6e1a5c536dc3dfd8, 0x6d739fa16d6f5df3, 0x6d64e98d6cc05b5b, 0x6c82a4b96c62cd38, 0x6c26c95c6be71eef, 0x6bd860c06b9354b2, 0x6b9169416b848c68, 0x6b776aee6b305de3, 0x6b22c09c6b177edc, 0x6b16d5b96b12f8e8, 0x6aeefadf6ad8407b, 0x6ac890996aad84f9, 0x6aab56246a72d492, 0x6a43583169ef2d3d, 0x69cb87fc694bfb32, 0x693cc9ea69263a9e, 0x68faeb8d6874cd92, 0x6873b61c683ffdb4, 0x682697d167f4c98f, 0x67b1814c678596de, 0x677bbd946771ecc0, 0x676a464a66cb0b15, 0x66c0262a66574634, 0x6635cc83662c959e], fw [0x811148e680d61bb1, 0x8087395480134b26, 0x80081af37ff4db27, 0x7ff45f417f90393f, 0x7f0a511a7efa28e6, 0x7ef171ed7eda3a80, 0x7ece39b87e9b53dd, 0x7e0bca317e00a7fc, 0x7d133f307d10eea4, 0x7c75baa07c602dec, 0x7c5652047c3f8f2c, 0x7bd0b67b7bc0eeb2, 0x7b58c5987a870067, 0x79f646f279eac047, 0x79c92e17799751be, 0x78fae03b78d4dbf5, 0x78c98e46786b041a, 0x785afac777e1aa84, 0x77beaad3779bd24c, 0x7788be9477229af8, 0x766d3fca766877cf, 0x765c212d76459ee2, 0x75840bab75711aba, 0x757013fa756da3fa, 0x74fbcd2f749196c3, 0x7468ba26745d9c45, 0x744c79f8740dbf3a, 0x73de10ff73c96346, 0x738809c4734d7145, 0x7349c14f72fa2fd6, 0x72dd076c72b0d906, 0x729e260c7222e301], fw [0x8e92dcac8e75a78d, 0x8e6d1c188e56b6ea, 0x8e18e08c8dfc1df9, 0x8d86ffb98ce760ec, 0x8ce2e34d8cd2a00b, 0x8c8ab4fa8c0707a4, 0x8bf6b5228bd6654e, 0x8bd640398b8824e0, 0x8b6afe748aaf7c45, 0x8a95470a8a673b15, 0x8a317bee8a1b2acb, 0x89e3dcc989c0e3cf, 0x89a9112189a1e052, 0x898706578960cd43, 0x894a5b2988f0fb0d, 0x88a01f9e8888ab73, 0x8824280687f4e739, 0x87797b82875fa6fb, 0x870cc19f86fd5b47, 0x86a3ec1786528328, 0x860ba7268607dc96, 0x8600188e85f6994c, 0x857040c58561a317, 0x85333bd18516a231, 0x84bb4bed843f412d, 0x843579388421b099, 0x840fd0dd83705752, 0x83259ee382c2e243, 0x8214d7d581efb348, 0x81d53d1281c7d55e, 0x81941f838183e917, 0x8165c1868161f4d6], fw [0x9c9f61459bc90ef0, 0x9bbc20ef9b8b5f7d, 0x9b80f08d9b0e4a9e, 0x9ab260e39aa21da1, 0x99c632b899bc0de0, 0x99a5e2e4995cbbb4, 0x9907a88098eebda8, 0x98ceeb3e98af0c6b, 0x98a5881f98603be1, 0x98516acc97e24348, 0x9799db8e9738bffa, 0x972e7efb9716b7fd, 0x970c8bde96bdcc0d, 0x96809b2b95f985e8, 0x95f3a59c95f29370, 0x95d8121795c78a8d, 0x95be2fce957c86c7, 0x95719eae95588e25, 0x953ea924952c92a0, 0x9510a8dc94fc78f8, 0x94e286ce94bbfe8a, 0x9446c2e793e0d9f7, 0x930c558a93062728, 0x92cc4efd92b1f22a, 0x927f216a92083aad, 0x91edc40591cce5b1, 0x91ccb7ed918b3913, 0x916522aa9142f963, 0x90c0ef5e90b7d2d5, 0x905a1ebc8ff2379e, 0x8feb3de08fb9b60c, 0x8f51ca1c8f50d2d8], fw [0xa9988c86a987bdbd, 0xa92b194ea9089403, 0xa8dc1710a88ca3d7, 0xa88aafdba841a2f1, 0xa7e7bebaa79cd689, 0xa72cc89ba71ef7a2, 0xa6dbe714a6ae88fb, 0xa641cf18a62f89f8, 0xa612d8c8a609ef31, 0xa5fc7220a5d10894, 0xa5622f3ba55a2ca0, 0xa543c28ca53b40bb, 0xa53437c7a526513f, 0xa4f2d61ea48cf596, 0xa4664684a3ffbe00, 0xa3e23557a3b004ce, 0xa3478976a29e3173, 0xa2771c9fa1cb121b, 0xa174da6da1129d80, 0xa10d92a0a0a6cd53, 0xa06af262a028f366, 0xa00dd4399f3d286c, 0x9f2936fe9f1af3a0, 0x9f0a58a89f0951e8, 0x9efbb73b9ed90131, 0x9ed6aed39e8d44d0, 0x9e027de79dec3fff, 0x9dd19a859dcf8823, 0x9db6c08a9db1e594, 0x9d98adae9d715bc8, 0x9d5ad3719d4545aa, 0x9d2147b29cf61af1], fw [0xb7afd23db79ed703, 0xb7867845b77c39f1, 0xb7522ab7b73ba965, 0xb70fff5bb6d62a48, 0xb651c92fb64d4897, 0xb5a2f979b5a25e22, 0xb5a04592b54edc26, 0xb503e8abb4b8e7c5, 0xb497b452b46161cb, 0xb34dfd28b318df12, 0xb308bb64b2fe629e, 0xb28f4d76b1dcc6a7, 0xb1d7b0b7b1b7072b, 0xb1938fb5b17daddf, 0xb16a1af2b1043a6a, 0xb0ec89e6b0afd319, 0xb07806dcb06daf09, 0xb00e7fb9afae1c8f, 0xae5489dbae1c7dd8, 0xadceb726ada629ef, 0xad50e2e7ad09d5a4, 0xaceba141acda7760, 0xacd11370acbedcd1, 0xac5b83dcac3cd5cc, 0xac2a29d0abc9882a, 0xabbfc273ab72fc0f, 0xab6c3988ab475ad1, 0xaafeff74aae02249, 0xaac59887aa9b6baf, 0xaa7adba4aa6cb331, 0xaa6c2db5a9f0bad9, 0xa9e054a7a9bcaf66], fw [0xc5edaecdc5d292c2, 0xc57e7b62c5317f99, 0xc4e93629c4dd36d9, 0xc40be5d1c40a16a7, 0xc3f3e27cc3ca0a0b, 0xc3841a65c37125d3, 0xc35e11b2c32b9494, 0xc2e093aec268292c, 0xc2328c4cc1bb79e3, 0xc18546edc13b0a36, 0xc123ba7ac1020dd0, 0xc047aaf9bff9425d, 0xbfda5214bf91c6db, 0xbf2be653bf0fdc7c, 0xbf0b56dabebf6122, 0xbebf3debbeb6603d, 0xbeaa4b9dbe61b160, 0xbe2a3ecfbe2248da, 0xbe100edabdec6999, 0xbd90c8f3bd7a17e5, 0xbd0c56b5bd06a7fe, 0xbcebce03bce70ea0, 0xbc35daebbb7ba685, 0xbb49ed02bac93908, 0xba7aed1eba41b8bd, 0xba3d6f03b9e8cccd, 0xb9e76e5cb9e1b417, 0xb99aa7f8b952f3fa, 0xb94d2a78b90e27b9, 0xb8ba9191b8ac617a, 0xb82c1a9ab7f5ce22, 0xb7da9598b7c0386f], fw [0xd2852a5ed250b71e, 0xd23dc8ddd194db3a, 0xd17a86b8d1710b4a, 0xd08e3c4bd016f8bd, 0xd001fb27cfcf5a32, 0xcf79a735cf379c53, 0xcf265880cef33810, 0xceeac333cee08a30, 0xcedf6e00ced47ea9, 0xceb25469ce972eea, 0xce6de809ce1e8e49, 0xce17288fcded4563, 0xcd7b7345cd782723, 0xcd604031cce0c764, 0xcccb59d0ccb214a0, 0xccaf2804cc8f725a, 0xcc59f633cc2b1d68, 0xcc1c1144cb6b4e5f, 0xcb59ba42cb50d0ab, 0xcb2da511cb17310c, 0xcaff44bdca89596c, 0xca7d02caca7b1941, 0xca499439ca30e5e5, 0xc9d989bbc9c1da35, 0xc96ccfd8c95e5374, 0xc95790c0c9469f7a, 0xc939111ec9245c49, 0xc8cc3749c8914708, 0xc7ea62b8c7a3fde1, 0xc74b2382c7254a39, 0xc6bf07a9c6b8fd91, 0xc667af21c66011a1], fw [0xde439521ddde7610, 0xdd88f538dd87c440, 0xdd451c53dd29732a, 0xdd217712dd0719e9, 0xdceea74edcb007c6, 0xdc9a89fbdbbb224e, 0xdbad4859db947f60, 0xdb620807db36f280, 0xdb1242b3db0843fa, 0xdae0656ddab17905, 0xda8b629cd9e4d4ce, 0xd9a066efd9911187, 0xd95550fad9475a7d, 0xd92d87c5d92382b8, 0xd8fb95a5d8fa31a6, 0xd8e03a75d8ce90da, 0xd894dea2d8454418, 0xd82d18ead7ffe31c, 0xd785ff5dd7770f56, 0xd76805c3d732681e, 0xd71e9231d66759c6, 0xd650ce8fd5f70bf2, 0xd5e414acd5bc7763, 0xd5b50120d5737c2b, 0xd562c618d558b962, 0xd531ce9dd51dba0a, 0xd501d046d4e0a97a, 0xd4d97c3cd4ad25f4, 0xd487bd8ad437ea51, 0xd3d66dc8d3a3079c, 0xd3978f1cd357bbe0, 0xd2ef1b55d297c461], fw [0xeaf7e740eaf026de, 0xea85adffea70a3c8, 0xea327ac3ea3017a3, 0xe9b21043e992804b, 0xe98e3f03e989b3f0, 0xe93ac3f6e9318a79, 0xe91d5a95e910eb85, 0xe8dce027e87bd745, 0xe872760ee85c8059, 0xe8277528e8262cf9, 0xe7fceec5e78ada56, 0xe77cdb2ce728bdd9, 0xe6df4d21e6be9631, 0xe6b31ed5e6b17e98, 0xe64c37f7e5f41522, 0xe5ba8a4ce5aa88ee, 0xe54b540ae5312dd3, 0xe4d8a855e4787a78, 0xe472c7cde41dc224, 0xe40bc095e40095b4, 0xe3d7a4d3e3aef73e, 0xe372abb9e31c73e3, 0xe2a94d01e253ec1a, 0xe21cff96e1a7e156, 0xe1146a4fe0d587ff, 0xe03437e5e031a8be, 0xe01a4c70e01796bf, 0xe016cec3e008a66b, 0xdfc1ce98df3cbbf7, 0xdf2e4fd6defb8012, 0xdefa7952dee18972, 0xde940bf2de44e9f5], fw [0xf8d0da41f81d4204, 0xf80ab5faf7b38c9b, 0xf770b5d1f75dc087, 0xf73d01d9f716b058, 0xf6f60014f6df197a, 0xf5916cfcf57f52d7, 0xf568c99df55069c2, 0xf4f6eefbf4ea0e99, 0xf4d3c52df4a4b8bc, 0xf492797af452913e, 0xf41bb58df414572f, 0xf37e47ccf32b3a45, 0xf32a3385f31e6c71, 0xf2dfdd68f2c0a323, 0xf22428cef20dfcd4, 0xf1a0d7adf142294f, 0xf142044ff0ce91a1, 0xf0c8fe7df0965c62, 0xf080ed98efe9f08d, 0xefdd028cefd4c8ed, 0xefc25d74ef8ac42f, 0xef86ecbbef5c68c2, 0xeef407c5eee9d8c0, 0xeecdb2ddeeaeb4ae, 0xee473fa5ee45b145, 0xee41f859edf9769a, 0xedbfde90ed4d6165, 0xecb0043beca8ed92, 0xec8e1397ec832440, 0xec7f8b0dec6c2bb3, 0xec290763eb3dbfe4, 0xeb1499e9eb07f94a], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffe048effe13843, 0xff1fe111fee732c8, 0xfea552b0fe9c3274, 0xfe6a6432fe382341, 0xfe119c76fdb96e23, 0xfd6b3f4ffd159f8a, 0xfccce0d7fcab9178, 0xfca04a3ffc31024f, 0xfbc0c250fba2f9d9, 0xfb1a9485fb0a4938, 0xfad0997bfab5bf80, 0xfa278af4fa277a39, 0xf9ce9f04f9441b64, 0xf909b3fff8d3b37a]]
def HTl8 : List ℕ := [fw [0xe78ada56dd0719e9, 0xd9475a7dced47ea9, 0xcce0c764c74b2382, 0xc268292cbd7a17e5, 0xb952f3fab82c1a9a, 0xb7c0386fb5a04592, 0xadceb726acbedcd1, 0xaafeff74a9988c86, 0xa88aafdb9f0a58a8, 0x9f0951e89d2147b2, 0x9bbc20ef95719eae, 0x9510a8dc94bbfe8a, 0x8dfc1df98d86ffb9, 0x81941f837ece39b8, 0x7b58c59879f646f2, 0x77beaad3765c212d, 0x729e260c6bd860c0, 0x6aeefadf69ef2d3d, 0x69cb87fc5ee7d9c7, 0x5ac1397951db9083, 0x4cf1bbe349b0b8e8, 0x4995deed46917f46, 0x4484a6824430892f, 0x3d2217c63869d35d, 0x335899e532ebe002, 0x2be7395628357067, 0x26661eca23c0c8e7, 0x2367dcf712aa2978, 0x120bb40111c0b31b, 0xe71e6480e0c05c0, 0x87ac76506a057dc, 0x22e1c9500b7d024], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffc31024f, 0xfb0a4938f8d0da41, 0xf4ea0e99f414572f, 0xf2dfdd68ef86ecbb]]
def NB : ℕ → ℕ
  | 2 => 1
  | 3 => 1
  | 4 => 4
  | 5 => 19
  | 6 => 39
  | 7 => 20
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 2 => 0x244dd1ce
  | 3 => 0x1e05358
  | 4 => fw [0xec83f8b195535f24, 0x4ebe49c60099cdc4]
  | 5 => fw [0xfbf7d0a5, 0xf00d1f36ddd37bbf, 0xd27e6978c45a2c2c, 0xb8f055f6aa8176d4, 0x9b5983c88dcfe85e, 0x81f098e07457f47d, 0x66b902255a1f75c6, 0x4aa6b8fc3d98b5d3, 0x2ef37ddd1e254d10, 0x1221b5ad0011276c]
  | 6 => fw [0xfb73b285, 0xf31c73d8eb6e4415, 0xe568f3f4df8bbb11, 0xd86ee122d13910eb, 0xca8eaa90c3802856, 0xbe102751b79a0203, 0xb18942d9aa560779, 0xa34409669b908460, 0x95a0abec8f2b15c0, 0x88c0c09e8233336d, 0x7cb6f4fa76516031, 0x6f4a1f676876b011, 0x623d024b5b6be2d5, 0x5455d5ef4d571a23, 0x46de10664237c22c, 0x3a6a3bc133bc4fc8, 0x2d344d5f273ca65d, 0x205fc4bf1b1b5682, 0x1365ed940da38ad3, 0x71f4440001a65dd]
  | 7 => fw [0xf8d3b37aeb07f94a, 0xde44e9f5d297c461, 0xc66011a1b7c0386f, 0xa9bcaf669cf61af1, 0x8f50d2d88161f4d6, 0x7222e301662c959e, 0x58a92d524a1a202c, 0x3e2c854e31c9f1f4, 0x2506b15f16890ace, 0xc045c5e004c77d7]
  | 8 => 0xef86ecbb00b7d024
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 2 => HTl2.getD b 0
  | 3 => HTl3.getD b 0
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl2 : List ℕ := [fw [0x1a213000, 0xd223001122300072, 0x3002a213000f212]]
def PTl3 : List ℕ := [fw [0x19213001721, 0x3007620400712140, 0x2a2240002213001, 0xba03000422400512, 0x400442040033224, 0x3c214003820400, 0xb420300aa2130029, 0x214001a213001b20, 0x3001a20400192040, 0x1820400b7214000, 0xd204006730300c72, 0x24008d2230030304, 0xb421200b220400, 0x58213007b2340072, 0x224001b60300aa21, 0x400b7204002f3030, 0x8d213008d214009, 0x9204005822400912, 0x40083204007b224]]
def PTl4 : List ℕ := [fw [0x41420500f821503, 0xb421401b5a030167, 0x21501d3215026b22, 0x301ae30303ac2150, 0x782140472204004, 0x121501f6234003c2, 0x2502a621500fa604, 0x231231016420401, 0xe321201de22403af, 0x205036321401ac21, 0x403a830402552350, 0x1062140363215039, 0x62050383215022d2, 0x25048f2150234214, 0x37820501ca21401, 0xca03033f20500fa, 0x303010cb020107b0, 0x200fab0303012230, 0xe82150436225019, 0xa21201d7241008d2, 0x15014022401b5a04, 0x12d225017421300, 0xbe30400e821302a6, 0x21302a621400ec21, 0x50303213018a2050, 0x1672140166a04012, 0xd21402ae20501ac2, 0x300dd214035e205], fw [0x42f231030321501, 0xf030403682140363, 0x234010621503cc21, 0x4034e225019b2140, 0xfa70300ec214007, 0x8215033622303012, 0x40166a0303dd225, 0x30620503ac23501, 0xca21301592150314, 0x225014421503b421, 0x501b5604033e2310, 0x202050329204008, 0x1205046821301272, 0x14019b213048f213, 0x363225046821402, 0xce23403962040107, 0xa0302fe231043522, 0x303012130043a430, 0x1666040342214022, 0x6214002e20502342, 0x1502353030435224, 0x42f23500e821404, 0x4f2050248a0200c0, 0x225030122501d321, 0x3031820501d32140, 0x303214043120501e, 0x730303dd22301852, 0x1503dd22401ca215], fw [0x1f6215022621502, 0x14205021830400c0, 0x22401c8215012721, 0x500d121504723140, 0x14e21400ec21300c, 0x721200bb21504513, 0x4043921501c8214, 0x1b520401ac20503, 0xcc215019f205019b, 0x2150164213008121, 0x50041214003c2240, 0x172205016620401c, 0x9205016420503433, 0x30440214043e214, 0x401203015520500, 0x2e21503cc2130425, 0x234048f214039f30, 0x3043921402fa3030, 0x1c821300c7214035, 0xe204040120500d12, 0x14037e30400c7215, 0x1c920403d923400, 0xc7203033f2040468, 0x215014e21503c822, 0x30472205003aa400, 0x4362240342215023, 0xd304033930403292, 0x504012040435225], fw [0xd023500c72240, 0xc42240268205008, 0x620500d721401f62, 0x1401272130378204]]
def PTl5 : List ℕ := [fw [0x7af20403b521507, 0x22140299234075c, 0x22405bf213063170, 0x3071c20608592050, 0x79e206083520508c, 0x1204086721604c52, 0x30043720504ff230, 0x65aa0401b231407, 0x206027621505bf, 0x214003a226071322, 0x102972040701a420, 0x3283300640206057, 0x8330030921406fca, 0x2304f22050179304, 0x6e8350070221303, 0xaf21604852120433, 0x203034720506ce21, 0x602ca205039f2040, 0x765214059733007b, 0x434002f0a5008813, 0x400380215084d205, 0x2d5214063620503, 0x8d206039221405bf, 0x61305d0205069120, 0x6040f20602882050, 0x20e2340904206091, 0x62240296214067e3, 0x5002982060288206], fw [0xaa204000133009, 0x35215059020508a1, 0x36004b520400d421, 0x600ea22107652160, 0x5a20206c6203032, 0x83500723206013f2, 0x30160205046f206, 0x456216069f21402, 0x74204030321505fc, 0x2040723205098921, 0x6087f32001fa2160, 0x8292240640204071, 0x3226071a213061b2, 0x1504e6206042f224, 0x1a7205042b21502, 0xa6204034d2040299, 0x21404a3215024020, 0x604cb21208152260, 0x69f21604f220407d, 0x2204044520407f82, 0x406e8360030f204, 0x27e350008e20402, 0xd920602df2130353, 0x231042f226007e20, 0x503bf225074ca140, 0x2ad2140916223074, 0x7a54035221303cf2, 0x402a622402a4224], fw [0x14b240045424204, 0x5123106e120505bf, 0xa14009e204015c21, 0x402ca20606702050, 0x302040208203077, 0xe204078c20603b02, 0x15016e22108ff205, 0x52c203004620307, 0x1a51022e2300527, 0x20600ea204024020, 0x40998215021b2060, 0x3952060240205073, 0x2206067e33007232, 0x40733304012c216, 0x67e340027420606, 0xc6205077d2040246, 0x204031820403ea21, 0x3079e20400a92240, 0x74a203054f21604d, 0x22160527205024a2, 0x1603d42310636206, 0x7a0216040f20403, 0x4721508ad2030950, 0x2210771203064020, 0x303c4231086ea030, 0x93e35007c4a54047, 0xc21604a321605272, 0x402503140245216], fw [0x8f321604f220600, 0x9b20406322210635, 0x20604d9231071a21, 0x4043721506442060, 0xb5205037220506f, 0x721304da20408ad2, 0x608cb21604bd213, 0x632225041520405, 0x3120504b52230553, 0x2130957205030f20, 0x506e323204b12140, 0x36d2140297205041, 0x3215062d20607272, 0x1401562060943225, 0x49023104da20503, 0x47204071f215054d, 0x214090420506af23, 0x7d7225074ca510, 0x2d22603e222501b, 0xd203084b330082b3, 0x4005bfa13074ca53, 0x7e204072721504, 0x4a206030a21606dc, 0x205050d20408d620, 0x4091b216000b2210, 0x69f21302d9204057, 0x4203022c203054d2, 0x16080020603bf214], fw [0x3cf206069520305, 0xe922506de22604c8, 0x21408f3215082d20, 0x304cb21504b82140, 0x5e3a03031222604a, 0x82350631a41062d2, 0x405d0a050693330, 0x97b203055021407, 0x4ca5006072150131, 0x203040f203040134, 0x920216084d2210, 0x8cb2150102a03002, 0x4214063222601ee2, 0x3092ba43061b216, 0x56820500aa20600, 0x226007f82050537, 0x21405dc204084c33, 0x48821500d62140, 0x80020503be21507b, 0x436006f721500a22, 0x160574205042d206, 0xea205060721208, 0x7620500b2215003d, 0x20400c6226083734, 0x84620305bf2150, 0x5002140829225016, 0xc204039520504013, 0x3000c120307b4350], fw [0x16c206075c22502, 0xd920302b020306a8, 0x2030813340098c20, 0x600cb21404072050, 0xd42140654215092, 0xba51074a204045d3, 0x4063c3300791340, 0xc4215073036006, 0x8020600a63300942, 0x205084620404b720, 0x5038021605312140, 0x443303099f230046, 0xab01094722608fb2, 0x1507122060633215, 0x841230047235001, 0xa720402bb20404d7, 0x205058320500b2a1, 0x405af21302452150, 0x8462050443b0304b, 0x5206058f213029b2, 0x40348203050d205, 0x271240059021404, 0xeba5109162260401, 0x35006ae205082922, 0x6034720603283400, 0x4e6204002e20404d, 0x721506ee216057c2, 0x1204d3224004c304], fw [0x989214042b21602, 0x28216016e22504fd, 0x216075c221092ba5, 0x2053621306072130, 0x72721604e8303014, 0x4214047b205010c2, 0x408eb20405fe205, 0x5d9204064a23105, 0xb82350502b01040f, 0x2050651224071f21, 0x6009a34008fb2160, 0x67020401ef20602e, 0x633005bfa1505bb2, 0x15052720308b9214, 0x4e8b03090120409, 0x821501a433000ea, 0x232057c330063821, 0x4096da5108ff2040, 0x58d215098720402c, 0xa2040381a0406242, 0x42010c203075c226, 0x8a134002b020401, 0xdc21508b92150494, 0x2060672305053621, 0x6085920406e12060, 0x6442040574225047, 0x2330046aa0300382, 0x406de2240297206], fw [0x6020505a220303, 0xa12030876206062d, 0x20302a620606ae20, 0x401db20401842050, 0xb224029921601d, 0xf215072d204077f2, 0x4206da24104eba50, 0x84d206006020607, 0x3a20500a9226012d, 0x204039b2040108a2, 0x3077d20501a86150, 0x24620607f820607a, 0xf206066f33003722, 0x301a7206047f204, 0x8c9230057420408, 0xf23008ff2030011, 0xa050294206055c22, 0x6081522104d96150, 0x30f206081621604b, 0x921206a123200242, 0x15053021606a4214, 0xb2614050d20607, 0xa226072a2410786, 0x2040728232055ab0, 0x4040922103312030, 0x4e62030983206027, 0x42050369a50042f2, 0x25010f20600e9a04], fw [0x6ea21404a720404, 0xe86050437206021b, 0x20500ea206084d20, 0x408c434002082040, 0x1a86140072a51077, 0xd214002e20500da2, 0x501a8a530813360, 0x798205074c61400, 0xb20504b720400cb, 0x21505ca330072820, 0x5012d20605bb2160, 0x5d0a0306f721603e, 0x7320009a33005312, 0x6093620400b5206, 0x494204073e21400, 0xa43040166204015c, 0x2160735214050020, 0x50631a5000a63500, 0x70221504c421205b, 0x93030024216000b2, 0x6003a22500b8204, 0x72c214072921402, 0x9820400a2214010c, 0x20602d9205032a35, 0x1b220407762050, 0x74a20606fc623022, 0xd2040871206066f2, 0x12066c2150325205], fw [0x6e320408b921603, 0x5261308dc21608be, 0xa03012d205055a60, 0x5094322605302140, 0xa02240018206037, 0x2206074c21407de2, 0x310950226070a225, 0x1db20302c1a0203, 0x8d20400cb2160987, 0x20306a1206053f20, 0x5065530309492050, 0x30b2500144215093, 0x52160392215002e2, 0x607a021500d4215, 0xa022508b422303, 0x3a20308313300930, 0x2040201216071c20, 0x5036d21602502040, 0x9c216070a245057, 0x4206071220509492, 0x608cd2040447206, 0x23da0306ff22507, 0x20506fe215002f, 0x20404fd214083520, 0x606fc22308322060, 0x7652150440360054, 0xd2150846206029b2, 0x3036c2040160204], fw [0x6a1205064420500, 0x135002c0a5306e8, 0x3300352615053f20, 0x4029b206074a2050, 0xdc20502b0206093, 0x5214029420406e32, 0x601db205016e226, 0x6020406d730304, 0xfd215095ba030106, 0x22407ba214014421, 0x607b8214071a2160, 0x84622304e220506c, 0x72060998216027e3, 0x3006702060607216, 0x83f214035a20405, 0xfe204041621503be, 0x2160264a5308eb20, 0x50106225052b3400, 0x4e220408fa216079, 0x820604eb70301722, 0x603cf205067e360, 0x5d9206095720603, 0xbf226096a216021b, 0x204050020403b521, 0x604c3204016e2240, 0x6a322508d6206091, 0xe230022d20600712, 0x400b82050494205], fw [0x382050352a5403, 0x6721405d06050987, 0x20503d3615099720, 0x60318205085e2240, 0x5a220408fe215032, 0x6206077d206071a2, 0x15027e360038d203, 0x1db20602b020509, 0x7b204099821401c1, 0x2260635205098c20, 0x401ef20405362140, 0x96d7030798204093, 0x205006820302882, 0x403b02160166205, 0x643204010f20401, 0x37230071220408bc, 0x21401a8613072820, 0x6055c22405312040, 0x4b7206097b206077, 0xe2050631a4001682, 0x1401662060726330, 0x35020306fca5007, 0x221602fc20306a1, 0x204065b204088733, 0x7a3204027d2160, 0x983204034d205015, 0x62040881350020d2, 0x30168215087c215], fw [0x44370303d3a5406, 0xc6206072d2060832, 0x205003c210097624, 0x108f5236044a2050, 0x2a620306e8340097, 0x3214024120403672, 0x16002d2250568204, 0x328360008e20508, 0x7520305bf61406c7, 0x20406ea204070d33, 0x39520402e63500, 0x800204000b226051, 0x21604403400627a, 0x402412050068204, 0x44a204055da0308, 0xb521508b3215034d, 0x206096a21407d220, 0x6098830500182040, 0x8a1330078e230093, 0xd215003020507d72, 0x26044033004d7206, 0x530215035a20604, 0x4035000da20400c4, 0x21604072060369a1, 0x304092040502a040, 0x4e335000c8216096, 0xf221098722308732, 0x36000b20300c6221], fw [0x71c20404d963109, 0x4220606dc2040588, 0x23002f8225001720, 0x50648330063c3500, 0x47234000b2214043, 0x5a1304e620508352, 0x40494203087b204, 0x7b4330036d21503, 0x7220404cb216093d, 0x226093c215094322, 0x4092ba41002f2050, 0x12214009b203092, 0xd235000b21409492, 0x4046f203065b205, 0x4cb21300bc34009, 0x272150887360036d, 0x2130472360009e20, 0x6025923008c23500, 0x920215050e34003f, 0x8a53091c214030c2, 0x4065b20600dc204, 0xb820609a221509, 0x9b21402903400415, 0x205091b21507bc20, 0x400c6225098d2240, 0x87120400a0226090, 0x420302a5a5109872, 0x240776206047b206], fw [0x34214059020404, 0x9205072820407eb, 0x320058320406e230, 0x4035020507bc2050, 0x633216071322500b, 0x8214090420401f72, 0x1507263400979206, 0x8f730407d220500, 0xaf234000b23500b2, 0xa150168216086133, 0x4d9630026aa020, 0x5002060156205040, 0x1360062d20503526, 0x1409a2226073a206, 0x86231081621501, 0xf7214008c2140957, 0x20404b520308c433, 0x653a500352a130, 0x4e870301df216018, 0x4204046ea4305e92, 0x2603e320302f8224, 0x6c7205051222504, 0xb520501dc2160367, 0x21505bf61502bf20, 0x406fa20302462050, 0x8b422605a2206044, 0x720505d0a0401062, 0x2609612130881330], fw [0x759330010c20504, 0x35a5007bc206052c, 0x20405d920506f721, 0x4006720301332140, 0x21d21603af214099, 0xe204012e21406e32, 0x5009b20507d9220, 0x3d3614008022501, 0x67a03010f2050208, 0x2060143240009a35, 0x98921506012040, 0x73a2040415206007, 0x1206056820604a53, 0x40007e20604da206, 0xdc206027e34001, 0x6213063520403af, 0x215058d21305b830, 0x401f7216069f2150, 0x78c20401c1221088, 0x7340094220404e86, 0x15004c2250871205, 0x63c360008e20604, 0xd963505742230813, 0x33005dc206065421, 0x603bf22301b22060, 0x5362150416216072, 0xd205007120508592, 0x604e220600f9205], fw [0x15c215043720403, 0x1820603d0203084b, 0x340078c205072822, 0x105f1226047c2150, 0xb2a0205bfa02051, 0x2221090a21308873, 0x5000453040583206, 0x5bfa53069120402, 0xfc205022821505fe, 0x2060017206071f21, 0x400da20600c62240, 0x7f0230070a22106d, 0xc206019723100f92, 0x6098320501bd205, 0x2fc204051b21407, 0x9e205039f2050241, 0x2060590206025020, 0x608a135001ef2050, 0x16c20502c4a40099, 0xc30306e120406ed3, 0x400340a500711204, 0xd6215098720608, 0xdc215063620400c0, 0x215077e20606a322, 0x606de22504092060, 0x4e22030512224020, 0x82050809205080e2, 0x402e4b020038206], fw [0x881360071220303, 0x9f206076a2030184, 0x206053021301c221, 0x5034d20305122260, 0x5a220505f122501b, 0xd2040072614055ab, 0x3029820508b4224, 0x5dc20501bd20600, 0xdd22603262160930, 0x20600b261502e035, 0x24121306ae2060, 0x7cda0400f9204053, 0xf20607a320500302, 0x6009b20600aa205, 0x2a6205002f20602, 0xf822600132300776, 0x20407002030631a5, 0x10299215018c2140, 0x8322040312221016, 0x206097b20503922, 0x1604d9a310908216, 0x9030307a320602, 0x9420506c62040018, 0x205060120608ff20, 0x6009e20506322240, 0xa221502fc206070, 0x1a30090d30301632, 0x15096a21504d7204], fw [0x87620407d7221, 0x1ef21301ec23406, 0x3c340009a3600640, 0x205059c206044720, 0x4074c613024a2150, 0xd6216035020608e, 0xb20608cb21408133, 0x50098c20501df214]]
def PTl6 : List ℕ := [fw [0x21a216019d20502, 0xf03030025000017c, 0x2410367a2401b7a5, 0x13b6003202030, 0x3a4206034820702d, 0x52040018350017a2, 0x15020821401ceb60, 0x16db50034ab4001, 0x6c624043420501ac, 0x232004c20302c320, 0x401b4204021b2030, 0x21a2150476b4000f, 0x8a03048c2140170b, 0x41014a3300317370, 0x1d420600f320301, 0x9060301522060406, 0x207001a20502c0a6, 0x3047fb50002a3300, 0xac204035020500d, 0xcf0202623300301a, 0x61021620602bea62, 0x35822102f636003, 0xa220500c6204016c, 0xb61016ca060357a2, 0x100ac205039d3500, 0x492a050356a54035, 0x32140394330016fb, 0x20003f505042ba04], fw [0x1ad20603b1b6003, 0x87a24032b21604b5, 0x33003ce3300386a5, 0x4014823604c93400, 0x4ae206037122403c, 0x520403372040380a, 0x42040ab6002a3205, 0x3b5370011136002, 0x3b4003ff3500091, 0xb300378a64014021, 0x502f030503173400, 0x30420504ae20701a, 0x920401deb3002402, 0x5023f2070270b50, 0x1932150476a6002, 0xea2040013603016c, 0x6040373330038a20, 0x604246060380e200, 0x407b4004b532001f, 0x1226002720500bab, 0x50020233001b7b40, 0x1a6203013120303, 0xb662600dce500017, 0x20501ea215021b20, 0x40065207005e2030, 0x460340003fe51008, 0x82040002207003b2, 0x700c6206036aa52], fw [0x3a5a5101d020500, 0xc5204049fe320030, 0x20503e9631038ba0, 0x301b7b61015a2070, 0x25e60604a7330033, 0xb20504a2360016c2, 0x2403b535004c6a40, 0xba23044fa3003, 0xb11000399a24017f, 0x20303b2b50017d20, 0x40091b40020a2070, 0x49f50403ee206003, 0xfe5004c6b6001c5a, 0x301df2320424623, 0x301a6300b7b6103, 0x9321400f8a050380, 0xf5404c7100027d20, 0x301a1a03021a2170, 0x296204025a217038, 0xb615033720603392, 0x503ee20302f9a61, 0x48215048db6003, 0x6b205033fa61027c, 0xa620085330015321, 0x60240206027ca520, 0x38ba640355204015, 0xc22501d32320389a, 0x53029120500a3214], fw [0x380502043810100, 0x7420400412070470, 0x2070179330003ff0, 0x300b521601692050, 0x3a220303d6203040, 0xa616020d232032fa, 0x6200dc4000418216, 0x4b20604aba6001, 0x55203012bb4000ab, 0x206003ff40027920, 0x60327a2104732040, 0x49fe5003b7a54003, 0xfe54024ca0602772, 0x17016c2040417205, 0x322a6103b2a5301, 0x83206045cb5003b1, 0xa51034ab50023c20, 0x702402070438a400, 0x57a030320204036, 0x7a03040122603d62, 0x604332040417204, 0x274217016fa3001, 0xf623204a32050076, 0x22100c333001d660, 0x40216a0502aa2060, 0x318a61014a230027, 0x9a040141a50003f1, 0x404a2340016da52], fw [0x43d34003b2a6000, 0x1c20301323300318, 0xa060416330028b21, 0x6048c21700873300, 0x48d603043220400d, 0xc501036aa6000f86, 0x50092b40044f105, 0x34aa620459a6102, 0x47b500367a0500fd, 0x6150088206035760, 0x3002c226049fe530, 0xf8a0601de100001, 0x204013120404591, 0x24b204027ca42, 0x336330009620600, 0xdc4030357a600299, 0x2030380400033fa6, 0x3044620401ff2050, 0x31f30404d6304002, 0x72060296207028b2, 0x15003fe03025ea06, 0x19eb600203b3003, 0xe96300380f520037, 0x202032e624035020, 0x4036720301152070, 0x424a210218206018, 0x9205032b217024c2, 0x6037c3700495206], fw [0x2c220702c735004, 0x9b20502642040104, 0x20303a220600dce1, 0x50459a6000eb2040, 0x36aa630448213025, 0xe6030459b30015b3, 0x303d323000fdb03, 0x4723040367a6102, 0xbea41016c7060091, 0xa600394360047fa2, 0x1020a22403672050, 0x36ab60022c20403f, 0x261601b7a5202483, 0x3001b8226025e706, 0x6120200e820604, 0x38a610456a0304a2, 0x370005760301d420, 0x7041a20503e96360, 0xb7b51033f620046, 0x720700b7a3102352, 0x3004b32060048216, 0x3ff02003b20601, 0xc820600d72070039, 0x34002aca60021620, 0x4020f20604562030, 0x4b320300ff21200b, 0x122100dcf5302f9a, 0x300792050356a63], fw [0x1fe2240389a6102, 0xf5b0201b12070486, 0x2040387a63018420, 0x401832270380e430, 0x2962050036b30043, 0x3203021b206039fb, 0x30386a6302ca350, 0x44c2250399a6000, 0x8820701842030465, 0x206003f501002120, 0x50380a510427b400, 0x7203016c606020, 0x3a4001deb4002932, 0x1703fa33003bba03, 0x22d215049922400, 0x17206021761501d9, 0x20600e5a03020372, 0x2cf207040aa640, 0x2082160380102040, 0x7a14028b217021d2, 0x6023824001d8360, 0x41205038a20704, 0xb207034aa50027c, 0xb4201c8207043420, 0x703cd35001d12070, 0x211230016ea0604d, 0x3b600036a4002552, 0x2104c760601ff207], fw [0x222204007920601, 0x81330035520604c2, 0x2040057a0500dc10, 0x402e22040190a030, 0x380401048da4003a, 0x5a63044b22402471, 0xb7a510101360, 0x36b51041bb4004, 0x9f500016c60302e3, 0xa5003ce3600438a5, 0x301fc20600142050, 0x1d4204001d350004, 0x120400d110300d62, 0x1702d020403e5620, 0x279a0301f522604, 0x2040318a040380, 0xf320002203011c21, 0x60465205038b6140, 0x36b40049c20501e, 0xc216006820702a62, 0x7049f1050009206, 0x4ce227025a21504, 0x8620600b7a410167, 0x204001122602ae20, 0x4032760502282160, 0x3fd20500b020601c, 0x5a060427a52047fa, 0x500424a640273204], fw [0x1352130092a6004, 0x562060380e40045c, 0x625000b614031860, 0x4045c70402cf2050, 0x473020440207030, 0xb350048820504d3a, 0x610322a5000e8205, 0x459a51010133001, 0xb6305034fb5002fd, 0x206049fe43007620, 0x40218225016db600, 0x21721501f1225007, 0xe204035120403182, 0x6047b20700dce14, 0x16d62401b522604, 0xc7a0503b2a6100e6, 0xb6003fc20403b1a6, 0x301ea21402586150, 0x10207043c204044, 0x6207020f2050389a, 0x50025c241044fa42, 0xb6224027070301, 0x134001d9203020f, 0x20703a5b4003a220, 0x7027cb62040b2060, 0x2cc204007fa3202a, 0x620502fd205034aa, 0x40016ea050405205], fw [0x17d20701c510000, 0x9aa05015a2050133, 0x21702d120600df22, 0x600f220300022050, 0x247a510417203032, 0xeb4001d520700a52, 0x500d234001e0216, 0x2fd207033fa1201, 0x28217006d21503f9, 0x203041b340049fe4, 0x2acb3003804040, 0x2204047fa54042, 0x4203038010102642, 0x5037c3300279604, 0x328207006020300, 0xdf2250476a54023f, 0x206030c207031733, 0x32c21704d31000, 0x36c2040313204027, 0x624005720403122, 0x4021820503f2b03, 0x40a10000b7b4102, 0x3a226027cb12006e, 0x206003a2210456a0, 0x60474227034f7300, 0x1ceb30025ea04038, 0x9b60040122101c52, 0x50272b61032eb60], fw [0x3d305000b61602, 0xc2205045cb6001b8, 0x305014b207002561, 0x3020404246040, 0x1411030216203048, 0xda5002f436003805, 0x1c42050170b51, 0x2b7304018121204, 0xc6a5104d42070093, 0xa0500506140380e3, 0x1041a20701ae2070, 0x380f40049fa43040, 0x620401d920701e42, 0x602e0a0302d5206, 0x169204049ea5401, 0xad20701062050206, 0xb010037a02016ca0, 0x304c6b5000bab600, 0x36a620498a6101c, 0x5706025821500b7a, 0x610354217041ba20, 0xc6205034820404, 0x992250036a4103b1, 0xa40030922100d720, 0x403a5b6003642040, 0x24220701c5606033, 0xb204048da51017f2, 0x603e9a31049ff30], fw [0x4a235001d837003, 0xe2030380f210014, 0x2040427a61016e60, 0x50424a2303342070, 0x3b933003c5203042, 0x1a630476b3003392, 0x30036a610279204, 0x1bb20403b820400, 0x3fe0204ba214047f, 0x1000125207011921, 0x50189206003f1000, 0xdc5050277215027, 0x22400f03700389b, 0x2000c8205041ba60, 0x2f3232012120503, 0x55207021f3040256, 0x2070417206049ff5, 0x4003f10500562240, 0x32fa410407a61040, 0x122704d820404742, 0x260391304040aa13, 0x1c9615000720602, 0xd32060407a6304d4, 0x205032eb50046720, 0x600b6223004b2050, 0x14c20703b6100031, 0x82040113304019d2, 0x6034f33004c7203], fw [0x27d2040110a0404, 0x5c70302eb2150143, 0x20500f0340021660, 0x503aa20403186050, 0x24433001d0206035, 0x4215005061602562, 0x40389b400389b30, 0x49c20600cd20404, 0xc0330044f102003f, 0x4000092a20004821, 0x4025e10003342050, 0x23c314034fb60038, 0x820700e5a0400522, 0x602cc2060438a62, 0x46304042420503, 0x801040380e320131, 0x207016e606002720, 0x30459b6001612230, 0x4c136002d320701c, 0xea60047020504c7a, 0x6402cc207020a203, 0x36ab4004c6a5300, 0x57a060092b60016f, 0xb30025ea050476a6, 0x1016e60400992210, 0x34fb400121206046, 0x1204027ca5102152, 0x701b021601fc205], fw [0x1b322704cd20400, 0x2c22100f320602d2, 0x2050025a5302ac10, 0x33c23204a32070, 0x43b3300174214023, 0xf20503022150438b, 0x5103f62060142203, 0x20d203001836003, 0x3723201b8304048d, 0x10001e6330016e20, 0x30076205001c2140, 0x3a6104013f204003, 0x520400dce1302b82, 0x1602e52060077226, 0x3552050459a6303, 0xa420404cf3300013, 0xa540253305010620, 0x403b7a030380e300, 0x13b204044e34000a, 0x2330000ba65049fa, 0x51001c205046bb01, 0x77223008735004, 0x9ff5301ce100005c, 0x61602f8a6000f035, 0x8734001b7b500, 0x49f503004c206043, 0x2205048c215007f1, 0x2044fa510424204], fw [0x16ca2101c5a0401, 0xd1206045c10002d7, 0x215009c616048da6, 0x30216205040ab300, 0x1c20702d5215049, 0xfe3000cca400246a, 0x401842050183225, 0x424a03009620504, 0xae204027520601d5, 0x205016ba040380e5, 0xa5204041b7400, 0x3020700d7206038, 0x4030242204047fa, 0x6304b934000d7205, 0x407b60007920700, 0xc82060438b410039, 0x3500036a5200e021, 0x701a1b0300092050, 0x174215048db50007, 0xfa62009a2030318a, 0x304ada050476a63, 0x32c21502c421604, 0x92b0100f860603bf, 0x207012120403a420, 0x5008a2150438b210, 0x3a2040007207016, 0xe204034920303221, 0x25e206017d225], fw [0xba61600d621404, 0xc6100028521703a5, 0x1000422204044f10, 0x1027920300c02250, 0x27210004a320401d, 0x204002c22703ee2, 0x70092a300396225, 0x47b204018e20403, 0x27603041a2040264, 0x2060272b6002cf20, 0x402aa20403805030, 0x2d520500e820400d, 0x1105016fb60049fe, 0x410062a64041e203, 0x33d225024220504, 0xc6a50012bb3004a0, 0xa6103ca21602a320, 0x700b4227022e2030, 0x4cf35000b1205005, 0xca65049fa5204d52, 0x403f62050091b60, 0x3ff51049ea6301, 0x883300018370003a, 0x20502c73600054a6, 0x401d420502f32040, 0x9a20404c6b30005, 0xa65049f10300562, 0x2503962270115205], fw [0x367606016222101, 0x2b1000092a510366, 0x2130091a53033420, 0x404a320301deb600, 0x25a21601c5203020, 0xf204039d34003804, 0x504c3330012ba60, 0x4c7a1304c6a6101, 0x5636003ca217017d, 0x224016fb4001c820, 0x402a921701e42050, 0x19b33002ad20403b, 0xf205034820601042, 0x5049f4020215205, 0x3fa34000ab20403, 0x9022102ae2060085, 0x21302c2203010137, 0x2706250272a310, 0x20722103b2b3001b, 0x52240301a51007fa, 0x5403173600035207, 0x380f5300d621502, 0x422060427a60030e, 0x20601cf230049ff1, 0x3038322103a03400, 0x672030279605003, 0x520604c6a3000dc1, 0x10279100004c207], fw [0x203b6002ca33000, 0xb62270424a0403d9, 0x3400036a6004d520, 0x6000ba1400352050, 0x3b92320322b4003c, 0x9207025f63000f81, 0x30e20403b3232, 0xc303031820304, 0x33205022b21704c1, 0x350016c2060438a4, 0x102c32070272a600, 0x1cea4002b8217000, 0x220601b7a5101d52, 0x602aa20500f8204, 0x30c2050246a0304, 0xd3a6203a5b300374, 0x225001c206004b20, 0x304d2a6104232170, 0x424a05030c20400d, 0xce5303e3217009da, 0x53009ca650143207, 0x32820504c533004, 0x9c207007b2170388, 0x20504d3b61019060, 0x5031f225047fb600, 0x14c204003d304041, 0x821700dc615020b3, 0x403382240318100], fw [0x32fa0102e520701, 0x2ba6104bb2060141, 0x10501ae20502bea4, 0x3b2a50034ab300, 0x68205003ff5000c, 0xca53044020503413, 0x30007fa61006e207, 0x44223001b120401, 0x12630041bb20040a, 0xb400223204024a22, 0x10217a2300163040, 0x20332004cf230025, 0xe2040190a04015f2, 0x40025a62015f205, 0x92b2004d520501, 0x282150144a030189, 0x204044f104032e10, 0x2e720404952030, 0x4c6b40049f404038, 0xf43049f102036aa, 0x50026120300baa64, 0xb615043320602, 0x7f33002912070092, 0xb300062a5000b7a5, 0x4033fa5100172040, 0x350207016fa4002a, 0x3206009a20604402, 0x4038a2040013a63], fw [0x4603300050a1402, 0x5ea0300d23300401, 0x22500c235000ba10, 0x221205008a2160, 0x476100014c205036, 0x760301d1205048db, 0x400306207003fe14, 0x3a4207030321700, 0x10206006e20500dc, 0x61404332070170a4, 0x3fa51025e6050, 0x438b6103ed232016, 0xfa41016da60027cb, 0x520215206016a330, 0x427a42015a20404, 0x9fe1201312060322, 0xb60034ab6000dca5, 0x304cd20501b7b510, 0x380e1000df227042, 0x2170380e410190a, 0x500ac2070327604, 0x322b3003a924202, 0x2120401842070183, 0x22103de232007620, 0x601cea5000142060, 0x41c227043d330032, 0xfa4000d23500036a, 0x630125204005a330], fw [0x318705011921700, 0x343300499226038a, 0x20502f9615015220, 0x501b522700b7a620, 0x3d62230428213016, 0x920603b210003b1a, 0x500272b500017232, 0x110a030107a5302, 0xc22060326305034f, 0xa400190a06033720, 0x502d2206049ff320, 0x5c615049520700e, 0x670500b7b3101ad2, 0x50106207044c227, 0x30e207033b20604, 0x8620704062060405, 0x2320062a23043220, 0x60272b40009a6050, 0x4b27200050615015, 0xc22603c324100f8a, 0x5100f7a24016ca05, 0x2ba03041ba3000, 0xdcf15042021503b2, 0xa400427100030b33, 0x41c22501522030, 0x992260054a2303a, 0x671002a620604242, 0x600b62260036b60], fw [0x8a217008930303, 0x2e7030389a60040a, 0xb50021332001f122, 0x700dc50300c93500, 0x427a400091a62049, 0xff400272a4000ce2, 0x4012ba24025e205, 0x19f105018320701, 0xea216032820400ad, 0x20400c0226035020, 0x601ceb50037c3400, 0x4bb2040087360019, 0x604002720401292, 0x1703f62070406203, 0x1d9205049922101, 0xc52060183204049b, 0x20703e9231007620, 0x7044233001212070, 0xdf22100f820300e, 0x6100019ea61044c2, 0x260438a5101d6a60, 0x279a0501a530404, 0xc7a03007fa6300b1, 0x206026c230049f10, 0x4049fe1303392060, 0x19d204023f203002, 0x1204021660600453, 0x20024f204036b204], fw [0x42422301b7b3001, 0x8a63002e92040057, 0xa04037c35001a161, 0x60270a600203a200, 0x11921602c3205049, 0x9227031c20304542, 0x320146a540275204, 0x16fa60043420600, 0x9b204035760404af, 0x223005fa0301e420, 0x7049b20400a52060, 0x247a60003ff10014, 0x4a2401deb50007fb, 0x52046720500d3340, 0x49f100009c61501, 0x41a42036db030427, 0x70300ac206036121, 0x6008737003fa2300, 0x1422050488207010, 0x6206002120602562, 0x501e0217012bb60, 0xe6a61003f50001, 0x6da51011520404c2, 0x2070207206009da6, 0x2039d330049f4000, 0x43420400eb206021, 0x820300dcf1303a5a, 0x50013e2030116240], fw [0x272a51016e70602, 0xc220401e230500cc, 0xa6200c0227031735, 0x170a5304c76050, 0x17421703ee205001, 0xe217016fa5303bf2, 0x4016ea1402f9b03, 0x43d212016da5400, 0x720503e4225022e, 0x20402bb204016ca2, 0x4036b20703bf2030, 0x270b600011227021, 0x8207016e20601b7a, 0x6103dd2150330203, 0x129216049ff1001, 0xb420501d6b50028a, 0x20400f8205031870, 0x603d721500b12070, 0x46ba0404c7604007, 0xfb12038fa0304322, 0x302bca02036d303, 0xbaa13048820601, 0xe320302e0a0202ac, 0xb500203a60030922, 0x700b7a6304071000, 0x498a51049520504c, 0x8340006e204017f2, 0x40425215007fb32], fw [0x24a224015a20600, 0xce20501901000065, 0x20504182150212a4, 0x3b1a60012d2160, 0x3b1b4001d6b60027, 0x320304062250190a, 0x5200dc6130443304, 0x1b021400e6a6203, 0x80f3103b536004a3, 0x2060096204049f50, 0x10187a2404c72060, 0x279606041c22300d, 0xce54033420602b43, 0x20044020602ae205, 0x3062050322a6002, 0xa921600ce206024c, 0xa040323330036d70, 0x503d620702912040, 0x2ea2070057606019, 0x203044d213040c2, 0x20016c6050116230, 0x3b2a300025a4103, 0x2c21603fd20603f3, 0xa6100d6216037c36, 0x216604017d2210, 0xdc10304c6a60015, 0x2207014b20404d42, 0x6039fb04012e203], fw [0x320207005710003, 0xc9206001420704b5, 0x2300380402039320, 0x40025a4002176140, 0x1b12050341230001, 0x122502d2207019ea, 0x50017d22700f8706, 0x92a50019060604, 0x9f405016da5003fd, 0x20404d420404d520, 0x7005220700562260, 0x33b20302d920403d, 0x6204017421602d32, 0x403a5a600406205, 0x189207003320402, 0x553200380e5101ce, 0xb4000f820601a161, 0x5014320601fc2040, 0x16e20500fda61016, 0xca0404c72040380f, 0x510374214004b204, 0x7135001ef21601, 0xd120403c9204036d, 0x70401a1a64003f10, 0x1019ea5101de6260, 0x183300170a21049, 0xff51041bb60036a1, 0x424a0600dcf43], fw [0x32c21403b670402, 0x75207045723603f7, 0x330038820601cea5, 0x304c220501b42030, 0x4566030459b4001d, 0x835003e121701411, 0x201cca53012d217, 0x4b9330016db4002, 0xf6330021520402a7, 0xa03045a216034aa6, 0x4c134000533300, 0x2082150077227012, 0xba6201c5a1401332, 0x1600dcf5004b1204, 0x2072320380f4204, 0x9d215012ba630301, 0xa020176a61044821, 0x6041bb3001bf3300, 0x344a050262340040, 0x7a60038050504902, 0x4203f2b040068204, 0x128216021660302, 0xf22040380f100493, 0xa03004c205005622, 0x7010135000376020, 0x2d9205014c20301b, 0x7a54049720402742, 0x1603c520704bc306], fw [0x49fe420476a5103, 0xee204016c20302c3, 0x20600db34000d1a4, 0x335a6000212320, 0x5e2040258614039, 0x62260369303021d2, 0x70206a050322a30, 0x1ff2040318a0503, 0x4fa60019ea6202fa, 0x2040389b500216a0, 0x6016e10004882040, 0x34a10001ae204024, 0xa22600dcf3000e6a, 0x60015b3040319630, 0x122120318a2102, 0x3f20400e67040091, 0xa5001dea64005622, 0x10146a630380e540, 0x14c206015ea0300f, 0xf3300306206003f4, 0x402282150380f20, 0x367a060456a0500, 0xdc405024a22501c5, 0x60401c420401d6a5, 0x40184206049ff410, 0x380f41003b204049, 0xc2040296206021b2, 0x50125205047b206], fw [0x24c2030013a6003, 0x3920400102050212, 0xa530322b500210a5, 0x3026420701b42060, 0x3ba205048da6002a, 0xe20704d3a60041f3, 0x3003c2320389a20, 0x1a3a0602d120702, 0xacb60047fa6000b4, 0x22103e961601b7a6, 0x200dcf4004d52240, 0x3f504001c204024, 0x423103b2b6000092, 0x300b521701d9204, 0x24ca03038bb0301, 0xf204041f3040424, 0x60304cd2320170a6, 0x202b821502822040, 0x2e221016fa62038, 0x501016ea63007fb, 0x62016fb50023c204, 0x46520402d920301, 0x6da6103522030079, 0x204016ca6300f320, 0x403fd20703672060, 0x4862050272a41003, 0xc3300057604003a2, 0x320025210042bb01], fw [0xdce430247b6001, 0xb7b60021d2050316, 0x20601c42060170b2, 0x100eb20700072040, 0x3677060240203043, 0x8b3102d5207003f4, 0x5041bb50024c606, 0x9a60300c820400, 0xef33002082170279, 0x205034fb3004c760, 0x3027320504a66300, 0x256206009aa03009, 0x1a2000d110403d42, 0x40277216025e203, 0x6b330003b20500, 0x692420190a6101c5, 0x20404b32070203a5, 0x3f3a6003801030, 0x13120501c4207004, 0x12060187a63022c2, 0x504182140438a31, 0x139330047f60402, 0x17a15049fa410265, 0x616003ff5402aa20, 0x700a5207000b2140, 0x22120704aca03005, 0x7203006520401962, 0x302cf206021a214], fw [0x104204045a21700, 0xab20500f8705039e, 0x2040272a5201b7a6, 0x3016fa5004702060, 0x2120701d8340009, 0xa100014d20503c52, 0x500442150245304, 0x1b6304000e30304, 0x27a50003e2150498, 0xa6001973030247a5, 0x4008a21403702030, 0x247b30049fe2001b, 0x3226036ab50005b2, 0x301cea30009aa04, 0x228217019070502, 0xea205007522101a1, 0x61402d320500f320, 0x704d370401e02150, 0x21b207033b207024, 0x20400ab20703a5a, 0x4002022300247a50, 0x38820403b533000, 0x6520604d3b50004b, 0x20702d820400e820, 0x704b921204952040, 0x1e2304007fa52012, 0x72040380e5302b42, 0x3004b621600dc105], fw [0x1d6a6300ce20700, 0x3610001ab304041c, 0x22601d66030387a5, 0x190706001a2150, 0x26c331042a20300b, 0x120403f260602912, 0x601ad2040051330, 0x20720701cea6100, 0x4c204026561501d6, 0x100048c216049ff2, 0x3b160300a42240, 0x1c9a610091b2003e, 0x12150091b10034fb, 0x2002023500104206, 0x2513040265a6404, 0x7b30020a20404d3, 0x7030353204037332, 0x7420601c5a630, 0x389a400260214025, 0xfa540057605003ff, 0x1400092070389a30, 0x459a50036aa4003, 0x1820502d1204030e, 0x20503676050258a1, 0x504b3205019eb500, 0x1b42070385203005, 0x214003a20602212, 0x6022c207016d100], fw [0x247a6104cd20704, 0x1a2060272b3001e4, 0x204019f730015f20, 0x602ea20603805040, 0x7b2160190704014, 0x110401422040476b, 0x60034fa200247b40, 0x10420700eaa0303, 0xb534000c3232034f, 0xa5000e670300f8a2, 0x1014b20500f32050, 0x3cc33002fd203013, 0x234002a620402882, 0x170030206034aa30, 0x4c2203033720703, 0xb67030170a6101da, 0x2170170a51020720, 0x502c7330027ca540, 0x216a040279a64019, 0xe100016c10000f76, 0x3003d0204015f207, 0xdb330045730501, 0x6e60301dea230272, 0xa5300232160203b5, 0x6020400c82070, 0xdc4040270a2400c, 0x6207039d37004202, 0x1600b830403b1b50], fw [0x13100001360402, 0xa2060217a61049f, 0xf5201b7a60006622, 0x602aca1401522040, 0x36d7060051340032, 0x76060217a6404ce2, 0x2600dcf140417207, 0x9a604009a20502, 0x7ca32006d21600a9, 0x21300dce300025a1, 0x1c820501c5a050, 0x3c52060212a62029, 0x2224011c21702bca, 0x30203a3002acb40, 0x3a5b50021820404, 0xb3204022c206012b, 0xb50032710003b6b6, 0x36a603009aa060, 0x15c227005720503e, 0x5220014220600eb2, 0x500522050339207, 0x272a50016222704, 0x9ff12013223000dc, 0x504019e703004622, 0x50380e2103186030, 0x380f500088205044, 0xc22100642030407b, 0x5000f03300354216], fw [0x3c9203019020404, 0x27b50027ca61034a, 0xa41021d20400ce21, 0x40380e52010c2320, 0x36760401d6a50018, 0x3203007fa5103202, 0x60170a3102c7340, 0x4bb20700cb21500, 0xc30400fda030115, 0x203049f40302c822, 0x4047b205019ea600, 0x142207020a205024, 0xc60304c7a0603612, 0x1702161000279603, 0x91a4001d520402, 0xbea530143204040d, 0x220030620403e121, 0x6032020501c56050, 0x12520600dcf1001d, 0x8330041035000772, 0x250074205024d204, 0x456606038010003, 0xa220402992040279, 0xa060270100007420, 0x702b433004241000, 0x36b20604c1370046, 0x52070203b2001692, 0x70367100049fe52], fw [0x49ff420258a6102, 0xc621700a322600f8, 0xa04024ca050380f3, 0xf0360032e6260, 0x40b2050258a64002, 0x7207016ea04009e2, 0x403da30404cd206, 0x19b360020720402, 0xdfa6400183400476, 0xb5001c56030170a4, 0x10322a40044f1030, 0x270b40019020502e, 0x5204034fa3000156, 0x3002d220402b8214, 0x1ff206031c20403, 0x2b21504c7a040009, 0x20402a320404d520, 0x302d920703152210, 0x253304016d703019, 0xd20702d120503282, 0x6040b2040247a63, 0x1720700dce0204, 0x9ff430273206016e, 0xa03024a227036d10, 0x3c920503062030, 0x3f62040092b50049, 0xf50503d6205041ba, 0x5004573040275205], fw [0xbab3000dce4002, 0x17a600013a50049b, 0x20603576050459b5, 0x36720401542240, 0x91b500296221027, 0x2a62034820503bf2, 0x6014b2060013b50, 0x2cc205019020602, 0x70a610301a540380, 0xa3000a720401a720, 0x3000f33000b7a520, 0x4a420502e520504c, 0x220603c620400f86, 0x300482170456a04, 0x26561404c133000, 0x3a2070322a510183, 0x22402fd204017f20, 0x700682060498a500, 0x17d2030432207017, 0xb31003933003186, 0x603e020400f8604, 0x91a30035710004, 0x9fe5401ba230036a, 0xa410427a4100dc50, 0x367a0401f12240, 0x34820304ae20500d, 0xcf540040a030427b, 0x60032630304d3625], fw [0x41ba40018123203, 0x35a24032e6250170, 0xb610438a2103ec36, 0x1f2217032fa530, 0x32ea6401b0217017, 0x722103a5a6101732, 0x401b522301f1221, 0x327a64016ba0300, 0x3f61401b1206006d, 0x2170216a03049f10, 0x1026320300bab400, 0x7fa420476a5001e, 0xa2170322a5301b71, 0x36b50030c206, 0x842040036a5004, 0x2460500522040057, 0x206016c20502c737, 0x16a23203b2b400, 0x383040467204038, 0x105025e60404012, 0x240459a400318a54, 0x27320704bb20502, 0xd9206017f20502ea, 0x20301792300357b6, 0x1d0207017d2060, 0x272a3004c7205027, 0xca630279a13019e7, 0x40388203049f502], fw [0x11520, 0x603e5a20023e3040, 0x10a216034aa53016, 0xfa2001b02150258a, 0x6002a53030092a40, 0x4a2330001630503, 0x46214038b61602ac, 0xa610096207034321, 0x402cf22101853060, 0xdc1000380e42009, 0xa606040830401fc2, 0x702aca63033fa54, 0x47020401ae20604, 0x9fe5103b670503a6, 0x1050099227033b21, 0x4003fe40049ff500, 0x27cb32007fb42047, 0xf603036d703039d3, 0x60041263001ef217]]
def PTl7 : List ℕ := [fw [0x35a420011a7000, 0x17a700020a40003d, 0xb700022f50001950, 0x5003ee6300343300, 0x35e200007b70001, 0xea410022f020039a, 0x7100426030001704, 0x2aa730020a1000, 0x25020029a74001d, 0x2040028a71004060, 0x300002070014f540, 0x1a6050002000003, 0xe1000010a620021a, 0x500036b70001f703, 0x41a400040a0600, 0x45a70002cf50002d, 0xa720003b600037a0, 0x700291000022f400, 0x23a70001d203000, 0x17030014b410020a, 0x200040a210023705, 0x1ba60001ea5200, 0x3ef100002e65002c, 0xa6100194050030f6, 0x5001eb40002cf640, 0xa070022406002, 0xf6050032a650002f, 0x52002c504001ba51], fw [0x3ea400039b4000, 0x186030031a40001d, 0xa050020720002b70, 0x60030e62003ca210, 0x2cf140020b10001, 0x7705002b6040004a, 0x50000ba200039a60, 0x1eb410017b6000, 0x1aa040002e640034, 0xa3000221060022e5, 0x40039b700002f200, 0x2ce510000707000, 0x2f31001940600162, 0x30005720000bb60, 0x3c2060045b4000, 0x16604002ca63003e, 0xf40001ba30002110, 0x500426040035f540, 0x2ba71002f205003, 0xc203001ea51001eb, 0x720034a600030a61, 0x2104002c10400, 0x2e310030f640019, 0xf650014e20003050, 0x4003aa030020a520, 0x14e520030502001, 0x8a700013a400036a, 0x640041b60003a204], fw [0x41b30003040300, 0x2c405002c1030002, 0xe60003ea610002e5, 0x3ee5300306200, 0x29a210037a05003, 0xca75002d10000296, 0x40030f140034b60, 0x22405003ba2500, 0x177040006b60001e, 0xb710032a74003da7, 0x1003ee2100087030, 0x32604002b707003, 0x1a720030e5100321, 0x6604001bb30, 0x1bb20002d70400, 0x354000030a630009, 0xb400035f52002fa7, 0x40003a50001a6060, 0x19f150003a40000, 0xea60004020600355, 0x2003e1010030104, 0x3e106000060600, 0x2db6000281000020, 0xa510024a03001ea6, 0x20024706001d1000, 0x2c403002c500000, 0xf7030039703000ca, 0x6000047030039a65], fw [0x1ba50003a60400, 0x3ea530030405002f, 0x6060022f10003010, 0x30035f3200002030, 0x24603003ca07003, 0xb1000014f420034b, 0x30003ee300000100, 0x18100001860500, 0x3da25001d6040001, 0x7070024204004260, 0x70022f15001d6050, 0x35e43001d206002, 0x2e40002aa5200024, 0x10015a41002fa06, 0x29a630036a7300, 0x2ce130035a510034, 0xa40003db500004b6, 0x421000008b700, 0xa03001da07001, 0xa2060045a2000225, 0x50035102001eb51, 0x2e32001eb7000, 0x9b6000202210039, 0xa72002e740000250, 0x5002b70500261050, 0x10b700039b50003, 0xf1010020a300045a, 0x60003f1060024a21], fw [0x30f300002f3000, 0x4060700246050014, 0xf530018a03001ba4, 0x46100002ce020, 0x3fa53000ca51002, 0x25000000a0500145, 0x60022f65000cb70, 0x176260014f2000, 0x24a05001eb500035, 0xe4000436270029a0, 0x50000a0400437040, 0x144030010b60002, 0xf6040002e400041a, 0x500010b61003bb50, 0x30e13002b20600, 0x45a400016a050016, 0x6030039a740029a0, 0x4002c105002ce140, 0x1100003ef65001, 0xcb600014e62001a2, 0x3000ba60002b205, 0x14f62000cb6000, 0x2e630020b300000, 0x6050032a600002e3, 0x14e2100354010, 0xeb610019e03002, 0xcf43002da700016a, 0x70037100003c604], fw [0x2f600002e2100, 0x29b710043a75003e, 0xe610004a72001450, 0x20030e200042a750, 0x196150032603002, 0x9a03001fb500010a, 0x600041a640002610, 0x355000014b5100, 0x35e310035f40001a, 0x2070020a700007b5, 0x2101000f7040, 0x2cf100002106003, 0xa605000ea500040a, 0x650032a210003a20, 0x46b70001620600, 0x3e400003ca240014, 0xe65002d705003010, 0x50030e14001fb400, 0x22e500014f30003, 0x1a510018a60003ef, 0x6300466060030100, 0xeb60000020500, 0x1bb600014f520018, 0xb60003e503002b20, 0x7003ba71003e5010, 0x30a120035404000, 0x2040039b610030f, 0x4300351010041a62], fw [0x30501001ea4000, 0x9b50003e402001f, 0xb60000bb20000862, 0x70022e600035e300, 0x19e61002fa21003, 0xef430000a250004a, 0x710018b700016a03, 0x2c4060031b7000, 0x28b600036a300014, 0xe6400246040010b5, 0x14f210002f400, 0x1cb30003ee54001, 0xeb4200372070030f, 0x10003ea620046a21, 0x351040035e3200, 0x2cf610030f120019, 0x5060036a52001410, 0x4003e103001ea420, 0x30f320015703001, 0xca50003da7200221, 0x2e530035f21, 0x1d607002870300, 0x20a21003da740013, 0x104003a203000870, 0x6002c501002f2030, 0x51060019e50003, 0xf52002fb71000ba, 0x500020a500043626], fw [0xfb600006a6200, 0x30e120039b71002b, 0x603003e405000060, 0x4003e1020014e610, 0x36a40002ce53001, 0x4e5100326050037a, 0x60040a71001ca30, 0x3ca050026a6000, 0x191050028a620004, 0xa620040a030022e0, 0x2003a6070015a500, 0x61000030406000, 0x7b60001bb500019e, 0x600015b70002fa04, 0x36a700035e5000, 0x32a03003ee500035, 0x4030024a060002f6, 0x500161000022e030, 0x3eb41002cf51001, 0x1b700036b500003a, 0x640006b700030f61, 0x34b20003eb2100, 0x2c10000312030036, 0xa51003fa620002a5, 0x3000ab700034b500, 0x1bb40003eb51003, 0xbb60002c4000010a, 0x700018604003f103], fw [0x30f62003da7000, 0x372050001b030014, 0x1000030e530039a6, 0x10022f640019e020, 0x7a700045b20004, 0xa07001160400354, 0x5003f1020022501, 0x24606001cb5000, 0xea720039b600000, 0xa060024a07000e10, 0x1da0400224040, 0x46a700002e10003, 0xe500003b704000c7, 0x4001eb610019e04, 0x3ee42003aa0700, 0x2db700034b400002, 0xf63002ba03004362, 0x5003ef50002ca510, 0x35f530030f51000, 0x2503000250100362, 0x210003b200007203, 0x19f04000a62700, 0x20b5000224000014, 0xe320014f60000660, 0x3001da030019f500, 0x3c2070042a21001, 0x9e65003550300145, 0x50041a720007a64], fw [0x391000041a6100, 0xbb500014a40000d, 0xa64003f105003eb6, 0x10021104003ca040, 0x46604003ef51004, 0xa050002f430035e, 0x10003fa410035e41, 0x14f31004260600, 0x2fa070034720000c, 0xa620030e520003a7, 0x1003ee400002e540, 0x195010002a62000, 0xcb500014f400034a, 0x500045b30002ce60, 0x402030035f4300, 0x14e41000aa750002, 0x1030037a040009a2, 0x50030a510029a070, 0x17b700002500001, 0x66070022e16003e1, 0x5003ee43000ea70, 0xeb400007a0300, 0x19f0300013030008, 0x7040000a71003fa1, 0x1ba70003ea410, 0x2060014e63003, 0x5000014e31003a7, 0x70002e61003ef32], fw [0x36a21001b32000, 0x7603000b350003d, 0xb400002405000210, 0x2001aa030014e530, 0x3c6050010a65003, 0xe5040017100003b6, 0x25001a205000a100, 0x2ce630004b6100, 0x2cf63003ea510045, 0x7400031b40003aa0, 0x50003b70002f2060, 0x14f61001ea32004, 0x1a530043b70001ca, 0x70001ea60000f626, 0x40605000f70500, 0x17a710041a60000e, 0xa62003f7100045b6, 0x28b7000402070, 0x2cf130022e15002, 0x86250016a060007a, 0x720023b700006a74, 0x3ee600003a6000, 0x3e4040014106002b, 0xa040004b50003ef4, 0x10029a0600131060, 0x37603001aa06002, 0x210500024020011a, 0x50003ef210004a74], fw [0x45b50003040400, 0x2f32000ca710029, 0x6060010b400014a5, 0x3003c20500191000, 0x22506003b225000, 0xba700020b7000287, 0x4003ee41002ce65, 0x13a530014e3000, 0x191060030e630009, 0xa72002cf53002370, 0x3000aa240030f630, 0x9a740043b60000, 0x8100004020500437, 0x30041a510045340, 0x16204000fb7000, 0x240000261040011, 0xa60001e1000002f5, 0x177030015a620, 0x2e42001eb60003, 0xe4060015b60001fb, 0x70002f707002cf54, 0x30f13001d60300, 0x6a500004b700014, 0xf41002c506002f60, 0x70011a62002f1000, 0x1da060041a41003, 0x9a620043b50003ef, 0x64002c4040011203], fw [0x2a40003d10000, 0x2ce610036b30002c, 0xf600007a530002f5, 0x10006a510036b600, 0x111000029204004, 0x1b7100051050022e, 0x14000ea74000bb30, 0x203200035e5100, 0x18a650037a030024, 0xa04001ea50004660, 0x3003ef610035f510, 0x30e65002c101000, 0x4a5100311000014a, 0x21003ee200030f53, 0x3ee52003760600, 0x406060003b500003, 0xb400019400002420, 0x30035f31003a1000, 0x45b700030f20000, 0xda730030f54003b7, 0x300021050002e43, 0x2c5030014f6500, 0x29607000eb700030, 0x5060031a700016a7, 0x5003c6030015a640, 0x3ef54001aa07001, 0xcb70003aa060010a, 0x720002a410029605], fw [0x141030015a4000, 0x22101003c100001f, 0x6270015100000410, 0x3c204001ca400, 0x206210013103003, 0xe61000250400211, 0x60007a510030f42, 0x116030015a6000, 0x35e54001bb700019, 0xf610035f20001ea7, 0x200106300035f410, 0x9a71001d205001, 0x5b4000301010030e, 0x42002fa05000f100, 0x11a74003720600, 0xab40003ee51001e, 0xa70000b750000240, 0x4002cf020035f420, 0x2ca020009b70004, 0xa04002cf300002f, 0x410022f030011b60, 0x35505001440000, 0x10a7400305030024, 0x6070035f100002f2, 0x10014f6300292050, 0x2ce400041100003, 0xa207002ce5000354, 0x20014503001e102], fw [0x3ef420011a0300, 0x1d2070018a740037, 0x2040034b700020a6, 0x41b5000402040, 0x35e530024100001, 0xa6030036b400014b, 0x21003eb310002e41, 0x31a50002420500, 0x14402000ea710017, 0xa720004b400022e6, 0x4001ea64000ab300, 0x35103003ea31001, 0x7b71002b6060014f, 0x430000603002ce43, 0x22616000c70300, 0x401000000607001c, 0xa61001ba64002f20, 0x400024060009b300, 0x16a240015a72002, 0xc505002cf40003fa, 0x400014e540036100, 0x1a204000aa6300, 0x3b6260009a630014, 0xa620007b40003550, 0x10002f6400292030, 0x322030034730000, 0xca700002f10003c6, 0x60013a620002210], fw [0xba400039a0300, 0x22f160007a50000c, 0x100003e506003ef2, 0x1f10000101000, 0x11b500019e15003, 0xe40300226150019a, 0x610010a23003a606, 0x304020002f6100, 0x36a600028a70000c, 0xa520041b700022a6, 0x40014405001ea300, 0x141020034320000, 0x2e52002ba0600426, 0x5003aa040041b40, 0x137100036a5000, 0x31a6000131020020, 0xb20003ee620030e4, 0x300261060007a600, 0x19f600020a64003, 0xef62001cb200003a, 0x30002ce64000ab50, 0xea53003050500, 0xba30001ea31003a, 0x205002ba050030f6, 0x14e5000431000, 0x15b500002f54001, 0x3a10001fa750010a, 0x71001cb400010a61], fw [0x4a60003d70300, 0x3a70000ab600022, 0x504000ca50001ba7, 0x30002a1000131050, 0x3a206002e106003, 0x1b600014f320030f, 0x500030400002b605, 0x30e30003a60300, 0x2f603002c106002f, 0x2070003b30002310, 0x2da710035e210, 0x2e510032a70003, 0x5f50003ca0600237, 0x400062030016a04, 0x3ee65003ef3000, 0x376070016a210035, 0x5040040706000eb3, 0x3ca03003ef520, 0x71000030e64000, 0x6a60000ea51002b2, 0x30025a640045a50, 0x2a620002ba0700, 0x571000145000014, 0xf510014a61002370, 0x60014e420014a510, 0x14f500020b60001, 0x1a53001d60600127, 0x300024a61003ef53], fw [0x35f30001eb3200, 0x30e5000316030029, 0x70700376040020a7, 0x3002aa6400166060, 0x14a410040604002, 0x9a250019f02003ee, 0x640028a65001eb62, 0x1eb310018a2300, 0x3ef31003bb700029, 0x2070002100003010, 0x200301060032b600, 0x242060040707003, 0xe400016605001fa, 0x24003db600034a70, 0x14e40000910000, 0x3e1040035e52003e, 0xe31001aa050014a3, 0x10006a03003ba700, 0x1304002ce54002, 0xb4000466050039a, 0x700019f100026a53, 0x351000045a3000, 0x23a710016a630011, 0xa5100195000015a5, 0x10028a61001a6040, 0x1b04001ea73001, 0x41050014e43003e5, 0x200296030022f14], fw [0x2403003662100, 0x1ca20002da600024, 0x707002ce30001ca6, 0x2b6070015a610, 0x28a600014504000, 0x4a70002cf6500351, 0x50030f400002e62, 0x18a210031b5000, 0x2420700292060016, 0x2050002f62000170, 0x50019101002da610, 0x372030002e20000, 0xbb700022f54002b1, 0x1b720002ca54, 0x35a30001820300, 0x6a700006b500032, 0xb700030e54002ba6, 0x20022614002d7030, 0x23a720002f42003, 0xf104002b20400162, 0x7003c6070022e65, 0x41a700014e6000, 0x14b31002fa030014, 0x4040001706001eb5, 0x20010b710030e320, 0x15b71001a607001, 0xba200007a4000376, 0x500221040015a70], fw [0x31, 0xa0300087050031a6, 0x4000eb5000261030, 0x3ee32003ef60002, 0x8b500035e420030a, 0x5400144060010b30, 0x3e505002fa2500, 0x22f600002f530030, 0xe60000bb400009a7, 0x25060014b610, 0x3ea21001ea71001, 0xeb30001ea610014f, 0x64001a1000034a20]]
def PTl8 : List ℕ := [fw [0x1000000a1000, 0xe510000f610000, 0xe520000f540000e4, 0x100004060000f640, 0xf100000210000, 0x50400004040000f, 0x410000f210000a40, 0xf51000010500, 0xe430000a410000, 0xf3200004000000f5, 0xe4200004050, 0x1020000402000, 0xf430000e540000a, 0x6200001030000500, 0xe610000e1000, 0xf6300005030000, 0x5010000f650000a5, 0x30000f400000e530, 0xf600000e21000, 0x610000010100001, 0x60000f300000e40, 0xe630000e3000, 0x4010000e320000, 0x5050000e600000e5, 0xe640000f200, 0xf310000104000, 0xe31000050200000, 0xe650000f52], fw [0xf530000506000, 0x4030000e620000f, 0x620000e200000f42]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 2 => PTl2.getD b 0
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 2160 (Sgen 2160 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_2_0_6 : span (Z 2) 6 0 = true := by decide +kernel
theorem z_2 : span (Z 2) 6 0 = true := h_2_0_6
set_option maxRecDepth 1000000 in
theorem h_3_0_12 : span (Z 3) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_12_12 : span (Z 3) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_24_12 : span (Z 3) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_36_7 : span (Z 3) 7 36 = true := by decide +kernel
theorem j_3_0_24 : span (Z 3) 24 0 = true := @span_join (Z 3) 12 0 12 h_3_0_12 h_3_12_12
theorem j_3_24_19 : span (Z 3) 19 24 = true := @span_join (Z 3) 12 24 7 h_3_24_12 h_3_36_7
theorem j_3_0_43 : span (Z 3) 43 0 = true := @span_join (Z 3) 24 0 19 j_3_0_24 j_3_24_19
theorem z_3 : span (Z 3) 43 0 = true := j_3_0_43
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_12 : span (Z 4) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_24_12 : span (Z 4) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_36_12 : span (Z 4) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_48_12 : span (Z 4) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_60_12 : span (Z 4) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_72_12 : span (Z 4) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_84_12 : span (Z 4) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_96_12 : span (Z 4) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_108_12 : span (Z 4) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_120_12 : span (Z 4) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_132_12 : span (Z 4) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_144_12 : span (Z 4) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_156_12 : span (Z 4) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_168_12 : span (Z 4) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_180_12 : span (Z 4) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_192_9 : span (Z 4) 9 192 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_24 : span (Z 4) 24 24 = true := @span_join (Z 4) 12 24 12 h_4_24_12 h_4_36_12
theorem j_4_48_24 : span (Z 4) 24 48 = true := @span_join (Z 4) 12 48 12 h_4_48_12 h_4_60_12
theorem j_4_72_24 : span (Z 4) 24 72 = true := @span_join (Z 4) 12 72 12 h_4_72_12 h_4_84_12
theorem j_4_96_24 : span (Z 4) 24 96 = true := @span_join (Z 4) 12 96 12 h_4_96_12 h_4_108_12
theorem j_4_120_24 : span (Z 4) 24 120 = true := @span_join (Z 4) 12 120 12 h_4_120_12 h_4_132_12
theorem j_4_144_24 : span (Z 4) 24 144 = true := @span_join (Z 4) 12 144 12 h_4_144_12 h_4_156_12
theorem j_4_168_24 : span (Z 4) 24 168 = true := @span_join (Z 4) 12 168 12 h_4_168_12 h_4_180_12
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_48_48 : span (Z 4) 48 48 = true := @span_join (Z 4) 24 48 24 j_4_48_24 j_4_72_24
theorem j_4_96_48 : span (Z 4) 48 96 = true := @span_join (Z 4) 24 96 24 j_4_96_24 j_4_120_24
theorem j_4_144_48 : span (Z 4) 48 144 = true := @span_join (Z 4) 24 144 24 j_4_144_24 j_4_168_24
theorem j_4_0_96 : span (Z 4) 96 0 = true := @span_join (Z 4) 48 0 48 j_4_0_48 j_4_48_48
theorem j_4_96_96 : span (Z 4) 96 96 = true := @span_join (Z 4) 48 96 48 j_4_96_48 j_4_144_48
theorem j_4_0_192 : span (Z 4) 192 0 = true := @span_join (Z 4) 96 0 96 j_4_0_96 j_4_96_96
theorem j_4_0_201 : span (Z 4) 201 0 = true := @span_join (Z 4) 192 0 9 j_4_0_192 h_4_192_9
theorem z_4 : span (Z 4) 201 0 = true := j_4_0_201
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
theorem h_5_480_12 : span (Z 5) 12 480 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_492_12 : span (Z 5) 12 492 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_504_12 : span (Z 5) 12 504 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_516_12 : span (Z 5) 12 516 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_528_12 : span (Z 5) 12 528 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_540_12 : span (Z 5) 12 540 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_552_12 : span (Z 5) 12 552 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_564_12 : span (Z 5) 12 564 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_576_12 : span (Z 5) 12 576 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_588_12 : span (Z 5) 12 588 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_600_12 : span (Z 5) 12 600 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_612_12 : span (Z 5) 12 612 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_624_12 : span (Z 5) 12 624 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_636_12 : span (Z 5) 12 636 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_648_12 : span (Z 5) 12 648 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_660_12 : span (Z 5) 12 660 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_672_12 : span (Z 5) 12 672 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_684_12 : span (Z 5) 12 684 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_696_12 : span (Z 5) 12 696 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_708_12 : span (Z 5) 12 708 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_720_12 : span (Z 5) 12 720 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_732_12 : span (Z 5) 12 732 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_744_12 : span (Z 5) 12 744 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_756_12 : span (Z 5) 12 756 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_768_12 : span (Z 5) 12 768 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_780_12 : span (Z 5) 12 780 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_792_12 : span (Z 5) 12 792 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_804_12 : span (Z 5) 12 804 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_816_12 : span (Z 5) 12 816 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_828_12 : span (Z 5) 12 828 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_840_12 : span (Z 5) 12 840 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_852_12 : span (Z 5) 12 852 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_864_12 : span (Z 5) 12 864 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_876_12 : span (Z 5) 12 876 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_888_12 : span (Z 5) 12 888 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_900_12 : span (Z 5) 12 900 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_912_12 : span (Z 5) 12 912 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_924_12 : span (Z 5) 12 924 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_936_12 : span (Z 5) 12 936 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_948_12 : span (Z 5) 12 948 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_960_12 : span (Z 5) 12 960 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_972_12 : span (Z 5) 12 972 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_984_12 : span (Z 5) 12 984 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_996_12 : span (Z 5) 12 996 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1008_12 : span (Z 5) 12 1008 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1020_12 : span (Z 5) 12 1020 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1032_12 : span (Z 5) 12 1032 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1044_12 : span (Z 5) 12 1044 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1056_12 : span (Z 5) 12 1056 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1068_12 : span (Z 5) 12 1068 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1080_12 : span (Z 5) 12 1080 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1092_12 : span (Z 5) 12 1092 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1104_12 : span (Z 5) 12 1104 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1116_12 : span (Z 5) 12 1116 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1128_12 : span (Z 5) 12 1128 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1140_12 : span (Z 5) 12 1140 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1152_12 : span (Z 5) 12 1152 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1164_6 : span (Z 5) 6 1164 = true := by decide +kernel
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
theorem j_5_480_24 : span (Z 5) 24 480 = true := @span_join (Z 5) 12 480 12 h_5_480_12 h_5_492_12
theorem j_5_504_24 : span (Z 5) 24 504 = true := @span_join (Z 5) 12 504 12 h_5_504_12 h_5_516_12
theorem j_5_528_24 : span (Z 5) 24 528 = true := @span_join (Z 5) 12 528 12 h_5_528_12 h_5_540_12
theorem j_5_552_24 : span (Z 5) 24 552 = true := @span_join (Z 5) 12 552 12 h_5_552_12 h_5_564_12
theorem j_5_576_24 : span (Z 5) 24 576 = true := @span_join (Z 5) 12 576 12 h_5_576_12 h_5_588_12
theorem j_5_600_24 : span (Z 5) 24 600 = true := @span_join (Z 5) 12 600 12 h_5_600_12 h_5_612_12
theorem j_5_624_24 : span (Z 5) 24 624 = true := @span_join (Z 5) 12 624 12 h_5_624_12 h_5_636_12
theorem j_5_648_24 : span (Z 5) 24 648 = true := @span_join (Z 5) 12 648 12 h_5_648_12 h_5_660_12
theorem j_5_672_24 : span (Z 5) 24 672 = true := @span_join (Z 5) 12 672 12 h_5_672_12 h_5_684_12
theorem j_5_696_24 : span (Z 5) 24 696 = true := @span_join (Z 5) 12 696 12 h_5_696_12 h_5_708_12
theorem j_5_720_24 : span (Z 5) 24 720 = true := @span_join (Z 5) 12 720 12 h_5_720_12 h_5_732_12
theorem j_5_744_24 : span (Z 5) 24 744 = true := @span_join (Z 5) 12 744 12 h_5_744_12 h_5_756_12
theorem j_5_768_24 : span (Z 5) 24 768 = true := @span_join (Z 5) 12 768 12 h_5_768_12 h_5_780_12
theorem j_5_792_24 : span (Z 5) 24 792 = true := @span_join (Z 5) 12 792 12 h_5_792_12 h_5_804_12
theorem j_5_816_24 : span (Z 5) 24 816 = true := @span_join (Z 5) 12 816 12 h_5_816_12 h_5_828_12
theorem j_5_840_24 : span (Z 5) 24 840 = true := @span_join (Z 5) 12 840 12 h_5_840_12 h_5_852_12
theorem j_5_864_24 : span (Z 5) 24 864 = true := @span_join (Z 5) 12 864 12 h_5_864_12 h_5_876_12
theorem j_5_888_24 : span (Z 5) 24 888 = true := @span_join (Z 5) 12 888 12 h_5_888_12 h_5_900_12
theorem j_5_912_24 : span (Z 5) 24 912 = true := @span_join (Z 5) 12 912 12 h_5_912_12 h_5_924_12
theorem j_5_936_24 : span (Z 5) 24 936 = true := @span_join (Z 5) 12 936 12 h_5_936_12 h_5_948_12
theorem j_5_960_24 : span (Z 5) 24 960 = true := @span_join (Z 5) 12 960 12 h_5_960_12 h_5_972_12
theorem j_5_984_24 : span (Z 5) 24 984 = true := @span_join (Z 5) 12 984 12 h_5_984_12 h_5_996_12
theorem j_5_1008_24 : span (Z 5) 24 1008 = true := @span_join (Z 5) 12 1008 12 h_5_1008_12 h_5_1020_12
theorem j_5_1032_24 : span (Z 5) 24 1032 = true := @span_join (Z 5) 12 1032 12 h_5_1032_12 h_5_1044_12
theorem j_5_1056_24 : span (Z 5) 24 1056 = true := @span_join (Z 5) 12 1056 12 h_5_1056_12 h_5_1068_12
theorem j_5_1080_24 : span (Z 5) 24 1080 = true := @span_join (Z 5) 12 1080 12 h_5_1080_12 h_5_1092_12
theorem j_5_1104_24 : span (Z 5) 24 1104 = true := @span_join (Z 5) 12 1104 12 h_5_1104_12 h_5_1116_12
theorem j_5_1128_24 : span (Z 5) 24 1128 = true := @span_join (Z 5) 12 1128 12 h_5_1128_12 h_5_1140_12
theorem j_5_1152_18 : span (Z 5) 18 1152 = true := @span_join (Z 5) 12 1152 6 h_5_1152_12 h_5_1164_6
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
theorem j_5_480_48 : span (Z 5) 48 480 = true := @span_join (Z 5) 24 480 24 j_5_480_24 j_5_504_24
theorem j_5_528_48 : span (Z 5) 48 528 = true := @span_join (Z 5) 24 528 24 j_5_528_24 j_5_552_24
theorem j_5_576_48 : span (Z 5) 48 576 = true := @span_join (Z 5) 24 576 24 j_5_576_24 j_5_600_24
theorem j_5_624_48 : span (Z 5) 48 624 = true := @span_join (Z 5) 24 624 24 j_5_624_24 j_5_648_24
theorem j_5_672_48 : span (Z 5) 48 672 = true := @span_join (Z 5) 24 672 24 j_5_672_24 j_5_696_24
theorem j_5_720_48 : span (Z 5) 48 720 = true := @span_join (Z 5) 24 720 24 j_5_720_24 j_5_744_24
theorem j_5_768_48 : span (Z 5) 48 768 = true := @span_join (Z 5) 24 768 24 j_5_768_24 j_5_792_24
theorem j_5_816_48 : span (Z 5) 48 816 = true := @span_join (Z 5) 24 816 24 j_5_816_24 j_5_840_24
theorem j_5_864_48 : span (Z 5) 48 864 = true := @span_join (Z 5) 24 864 24 j_5_864_24 j_5_888_24
theorem j_5_912_48 : span (Z 5) 48 912 = true := @span_join (Z 5) 24 912 24 j_5_912_24 j_5_936_24
theorem j_5_960_48 : span (Z 5) 48 960 = true := @span_join (Z 5) 24 960 24 j_5_960_24 j_5_984_24
theorem j_5_1008_48 : span (Z 5) 48 1008 = true := @span_join (Z 5) 24 1008 24 j_5_1008_24 j_5_1032_24
theorem j_5_1056_48 : span (Z 5) 48 1056 = true := @span_join (Z 5) 24 1056 24 j_5_1056_24 j_5_1080_24
theorem j_5_1104_48 : span (Z 5) 48 1104 = true := @span_join (Z 5) 24 1104 24 j_5_1104_24 j_5_1128_24
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_96 : span (Z 5) 96 192 = true := @span_join (Z 5) 48 192 48 j_5_192_48 j_5_240_48
theorem j_5_288_96 : span (Z 5) 96 288 = true := @span_join (Z 5) 48 288 48 j_5_288_48 j_5_336_48
theorem j_5_384_96 : span (Z 5) 96 384 = true := @span_join (Z 5) 48 384 48 j_5_384_48 j_5_432_48
theorem j_5_480_96 : span (Z 5) 96 480 = true := @span_join (Z 5) 48 480 48 j_5_480_48 j_5_528_48
theorem j_5_576_96 : span (Z 5) 96 576 = true := @span_join (Z 5) 48 576 48 j_5_576_48 j_5_624_48
theorem j_5_672_96 : span (Z 5) 96 672 = true := @span_join (Z 5) 48 672 48 j_5_672_48 j_5_720_48
theorem j_5_768_96 : span (Z 5) 96 768 = true := @span_join (Z 5) 48 768 48 j_5_768_48 j_5_816_48
theorem j_5_864_96 : span (Z 5) 96 864 = true := @span_join (Z 5) 48 864 48 j_5_864_48 j_5_912_48
theorem j_5_960_96 : span (Z 5) 96 960 = true := @span_join (Z 5) 48 960 48 j_5_960_48 j_5_1008_48
theorem j_5_1056_96 : span (Z 5) 96 1056 = true := @span_join (Z 5) 48 1056 48 j_5_1056_48 j_5_1104_48
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_384_192 : span (Z 5) 192 384 = true := @span_join (Z 5) 96 384 96 j_5_384_96 j_5_480_96
theorem j_5_576_192 : span (Z 5) 192 576 = true := @span_join (Z 5) 96 576 96 j_5_576_96 j_5_672_96
theorem j_5_768_192 : span (Z 5) 192 768 = true := @span_join (Z 5) 96 768 96 j_5_768_96 j_5_864_96
theorem j_5_960_192 : span (Z 5) 192 960 = true := @span_join (Z 5) 96 960 96 j_5_960_96 j_5_1056_96
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_384_384 : span (Z 5) 384 384 = true := @span_join (Z 5) 192 384 192 j_5_384_192 j_5_576_192
theorem j_5_768_384 : span (Z 5) 384 768 = true := @span_join (Z 5) 192 768 192 j_5_768_192 j_5_960_192
theorem j_5_0_768 : span (Z 5) 768 0 = true := @span_join (Z 5) 384 0 384 j_5_0_384 j_5_384_384
theorem j_5_768_402 : span (Z 5) 402 768 = true := @span_join (Z 5) 384 768 18 j_5_768_384 j_5_1152_18
theorem j_5_0_1170 : span (Z 5) 1170 0 = true := @span_join (Z 5) 768 0 402 j_5_0_768 j_5_768_402
theorem z_5 : span (Z 5) 1170 0 = true := j_5_0_1170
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
theorem h_6_1848_12 : span (Z 6) 12 1848 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1860_12 : span (Z 6) 12 1860 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1872_12 : span (Z 6) 12 1872 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1884_12 : span (Z 6) 12 1884 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1896_12 : span (Z 6) 12 1896 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1908_12 : span (Z 6) 12 1908 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1920_12 : span (Z 6) 12 1920 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1932_12 : span (Z 6) 12 1932 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1944_12 : span (Z 6) 12 1944 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1956_12 : span (Z 6) 12 1956 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1968_12 : span (Z 6) 12 1968 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1980_12 : span (Z 6) 12 1980 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1992_12 : span (Z 6) 12 1992 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2004_12 : span (Z 6) 12 2004 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2016_12 : span (Z 6) 12 2016 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2028_12 : span (Z 6) 12 2028 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2040_12 : span (Z 6) 12 2040 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2052_12 : span (Z 6) 12 2052 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2064_12 : span (Z 6) 12 2064 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2076_12 : span (Z 6) 12 2076 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2088_12 : span (Z 6) 12 2088 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2100_12 : span (Z 6) 12 2100 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2112_12 : span (Z 6) 12 2112 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2124_12 : span (Z 6) 12 2124 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2136_12 : span (Z 6) 12 2136 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2148_12 : span (Z 6) 12 2148 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2160_12 : span (Z 6) 12 2160 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2172_12 : span (Z 6) 12 2172 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2184_12 : span (Z 6) 12 2184 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2196_12 : span (Z 6) 12 2196 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2208_12 : span (Z 6) 12 2208 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2220_12 : span (Z 6) 12 2220 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2232_12 : span (Z 6) 12 2232 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2244_12 : span (Z 6) 12 2244 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2256_12 : span (Z 6) 12 2256 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2268_12 : span (Z 6) 12 2268 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2280_12 : span (Z 6) 12 2280 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2292_12 : span (Z 6) 12 2292 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2304_12 : span (Z 6) 12 2304 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2316_12 : span (Z 6) 12 2316 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2328_12 : span (Z 6) 12 2328 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2340_12 : span (Z 6) 12 2340 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2352_12 : span (Z 6) 12 2352 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2364_12 : span (Z 6) 12 2364 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2376_12 : span (Z 6) 12 2376 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2388_12 : span (Z 6) 12 2388 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2400_12 : span (Z 6) 12 2400 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2412_12 : span (Z 6) 12 2412 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2424_12 : span (Z 6) 12 2424 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2436_12 : span (Z 6) 12 2436 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2448_12 : span (Z 6) 12 2448 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2460_12 : span (Z 6) 12 2460 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2472_2 : span (Z 6) 2 2472 = true := by decide +kernel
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
theorem j_6_1848_24 : span (Z 6) 24 1848 = true := @span_join (Z 6) 12 1848 12 h_6_1848_12 h_6_1860_12
theorem j_6_1872_24 : span (Z 6) 24 1872 = true := @span_join (Z 6) 12 1872 12 h_6_1872_12 h_6_1884_12
theorem j_6_1896_24 : span (Z 6) 24 1896 = true := @span_join (Z 6) 12 1896 12 h_6_1896_12 h_6_1908_12
theorem j_6_1920_24 : span (Z 6) 24 1920 = true := @span_join (Z 6) 12 1920 12 h_6_1920_12 h_6_1932_12
theorem j_6_1944_24 : span (Z 6) 24 1944 = true := @span_join (Z 6) 12 1944 12 h_6_1944_12 h_6_1956_12
theorem j_6_1968_24 : span (Z 6) 24 1968 = true := @span_join (Z 6) 12 1968 12 h_6_1968_12 h_6_1980_12
theorem j_6_1992_24 : span (Z 6) 24 1992 = true := @span_join (Z 6) 12 1992 12 h_6_1992_12 h_6_2004_12
theorem j_6_2016_24 : span (Z 6) 24 2016 = true := @span_join (Z 6) 12 2016 12 h_6_2016_12 h_6_2028_12
theorem j_6_2040_24 : span (Z 6) 24 2040 = true := @span_join (Z 6) 12 2040 12 h_6_2040_12 h_6_2052_12
theorem j_6_2064_24 : span (Z 6) 24 2064 = true := @span_join (Z 6) 12 2064 12 h_6_2064_12 h_6_2076_12
theorem j_6_2088_24 : span (Z 6) 24 2088 = true := @span_join (Z 6) 12 2088 12 h_6_2088_12 h_6_2100_12
theorem j_6_2112_24 : span (Z 6) 24 2112 = true := @span_join (Z 6) 12 2112 12 h_6_2112_12 h_6_2124_12
theorem j_6_2136_24 : span (Z 6) 24 2136 = true := @span_join (Z 6) 12 2136 12 h_6_2136_12 h_6_2148_12
theorem j_6_2160_24 : span (Z 6) 24 2160 = true := @span_join (Z 6) 12 2160 12 h_6_2160_12 h_6_2172_12
theorem j_6_2184_24 : span (Z 6) 24 2184 = true := @span_join (Z 6) 12 2184 12 h_6_2184_12 h_6_2196_12
theorem j_6_2208_24 : span (Z 6) 24 2208 = true := @span_join (Z 6) 12 2208 12 h_6_2208_12 h_6_2220_12
theorem j_6_2232_24 : span (Z 6) 24 2232 = true := @span_join (Z 6) 12 2232 12 h_6_2232_12 h_6_2244_12
theorem j_6_2256_24 : span (Z 6) 24 2256 = true := @span_join (Z 6) 12 2256 12 h_6_2256_12 h_6_2268_12
theorem j_6_2280_24 : span (Z 6) 24 2280 = true := @span_join (Z 6) 12 2280 12 h_6_2280_12 h_6_2292_12
theorem j_6_2304_24 : span (Z 6) 24 2304 = true := @span_join (Z 6) 12 2304 12 h_6_2304_12 h_6_2316_12
theorem j_6_2328_24 : span (Z 6) 24 2328 = true := @span_join (Z 6) 12 2328 12 h_6_2328_12 h_6_2340_12
theorem j_6_2352_24 : span (Z 6) 24 2352 = true := @span_join (Z 6) 12 2352 12 h_6_2352_12 h_6_2364_12
theorem j_6_2376_24 : span (Z 6) 24 2376 = true := @span_join (Z 6) 12 2376 12 h_6_2376_12 h_6_2388_12
theorem j_6_2400_24 : span (Z 6) 24 2400 = true := @span_join (Z 6) 12 2400 12 h_6_2400_12 h_6_2412_12
theorem j_6_2424_24 : span (Z 6) 24 2424 = true := @span_join (Z 6) 12 2424 12 h_6_2424_12 h_6_2436_12
theorem j_6_2448_24 : span (Z 6) 24 2448 = true := @span_join (Z 6) 12 2448 12 h_6_2448_12 h_6_2460_12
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
theorem j_6_1824_48 : span (Z 6) 48 1824 = true := @span_join (Z 6) 24 1824 24 j_6_1824_24 j_6_1848_24
theorem j_6_1872_48 : span (Z 6) 48 1872 = true := @span_join (Z 6) 24 1872 24 j_6_1872_24 j_6_1896_24
theorem j_6_1920_48 : span (Z 6) 48 1920 = true := @span_join (Z 6) 24 1920 24 j_6_1920_24 j_6_1944_24
theorem j_6_1968_48 : span (Z 6) 48 1968 = true := @span_join (Z 6) 24 1968 24 j_6_1968_24 j_6_1992_24
theorem j_6_2016_48 : span (Z 6) 48 2016 = true := @span_join (Z 6) 24 2016 24 j_6_2016_24 j_6_2040_24
theorem j_6_2064_48 : span (Z 6) 48 2064 = true := @span_join (Z 6) 24 2064 24 j_6_2064_24 j_6_2088_24
theorem j_6_2112_48 : span (Z 6) 48 2112 = true := @span_join (Z 6) 24 2112 24 j_6_2112_24 j_6_2136_24
theorem j_6_2160_48 : span (Z 6) 48 2160 = true := @span_join (Z 6) 24 2160 24 j_6_2160_24 j_6_2184_24
theorem j_6_2208_48 : span (Z 6) 48 2208 = true := @span_join (Z 6) 24 2208 24 j_6_2208_24 j_6_2232_24
theorem j_6_2256_48 : span (Z 6) 48 2256 = true := @span_join (Z 6) 24 2256 24 j_6_2256_24 j_6_2280_24
theorem j_6_2304_48 : span (Z 6) 48 2304 = true := @span_join (Z 6) 24 2304 24 j_6_2304_24 j_6_2328_24
theorem j_6_2352_48 : span (Z 6) 48 2352 = true := @span_join (Z 6) 24 2352 24 j_6_2352_24 j_6_2376_24
theorem j_6_2400_48 : span (Z 6) 48 2400 = true := @span_join (Z 6) 24 2400 24 j_6_2400_24 j_6_2424_24
theorem j_6_2448_26 : span (Z 6) 26 2448 = true := @span_join (Z 6) 24 2448 2 j_6_2448_24 h_6_2472_2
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
theorem j_6_1824_96 : span (Z 6) 96 1824 = true := @span_join (Z 6) 48 1824 48 j_6_1824_48 j_6_1872_48
theorem j_6_1920_96 : span (Z 6) 96 1920 = true := @span_join (Z 6) 48 1920 48 j_6_1920_48 j_6_1968_48
theorem j_6_2016_96 : span (Z 6) 96 2016 = true := @span_join (Z 6) 48 2016 48 j_6_2016_48 j_6_2064_48
theorem j_6_2112_96 : span (Z 6) 96 2112 = true := @span_join (Z 6) 48 2112 48 j_6_2112_48 j_6_2160_48
theorem j_6_2208_96 : span (Z 6) 96 2208 = true := @span_join (Z 6) 48 2208 48 j_6_2208_48 j_6_2256_48
theorem j_6_2304_96 : span (Z 6) 96 2304 = true := @span_join (Z 6) 48 2304 48 j_6_2304_48 j_6_2352_48
theorem j_6_2400_74 : span (Z 6) 74 2400 = true := @span_join (Z 6) 48 2400 26 j_6_2400_48 j_6_2448_26
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_960_192 : span (Z 6) 192 960 = true := @span_join (Z 6) 96 960 96 j_6_960_96 j_6_1056_96
theorem j_6_1152_192 : span (Z 6) 192 1152 = true := @span_join (Z 6) 96 1152 96 j_6_1152_96 j_6_1248_96
theorem j_6_1344_192 : span (Z 6) 192 1344 = true := @span_join (Z 6) 96 1344 96 j_6_1344_96 j_6_1440_96
theorem j_6_1536_192 : span (Z 6) 192 1536 = true := @span_join (Z 6) 96 1536 96 j_6_1536_96 j_6_1632_96
theorem j_6_1728_192 : span (Z 6) 192 1728 = true := @span_join (Z 6) 96 1728 96 j_6_1728_96 j_6_1824_96
theorem j_6_1920_192 : span (Z 6) 192 1920 = true := @span_join (Z 6) 96 1920 96 j_6_1920_96 j_6_2016_96
theorem j_6_2112_192 : span (Z 6) 192 2112 = true := @span_join (Z 6) 96 2112 96 j_6_2112_96 j_6_2208_96
theorem j_6_2304_170 : span (Z 6) 170 2304 = true := @span_join (Z 6) 96 2304 74 j_6_2304_96 j_6_2400_74
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_1152_384 : span (Z 6) 384 1152 = true := @span_join (Z 6) 192 1152 192 j_6_1152_192 j_6_1344_192
theorem j_6_1536_384 : span (Z 6) 384 1536 = true := @span_join (Z 6) 192 1536 192 j_6_1536_192 j_6_1728_192
theorem j_6_1920_384 : span (Z 6) 384 1920 = true := @span_join (Z 6) 192 1920 192 j_6_1920_192 j_6_2112_192
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_768 : span (Z 6) 768 768 = true := @span_join (Z 6) 384 768 384 j_6_768_384 j_6_1152_384
theorem j_6_1536_768 : span (Z 6) 768 1536 = true := @span_join (Z 6) 384 1536 384 j_6_1536_384 j_6_1920_384
theorem j_6_0_1536 : span (Z 6) 1536 0 = true := @span_join (Z 6) 768 0 768 j_6_0_768 j_6_768_768
theorem j_6_1536_938 : span (Z 6) 938 1536 = true := @span_join (Z 6) 768 1536 170 j_6_1536_768 j_6_2304_170
theorem j_6_0_2474 : span (Z 6) 2474 0 = true := @span_join (Z 6) 1536 0 938 j_6_0_1536 j_6_1536_938
theorem z_6 : span (Z 6) 2474 0 = true := j_6_0_2474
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
theorem h_7_1236_8 : span (Z 7) 8 1236 = true := by decide +kernel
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
theorem j_7_1224_20 : span (Z 7) 20 1224 = true := @span_join (Z 7) 12 1224 8 h_7_1224_12 h_7_1236_8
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
theorem j_7_1200_44 : span (Z 7) 44 1200 = true := @span_join (Z 7) 24 1200 20 j_7_1200_24 j_7_1224_20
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
theorem j_7_1152_92 : span (Z 7) 92 1152 = true := @span_join (Z 7) 48 1152 44 j_7_1152_48 j_7_1200_44
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_960_192 : span (Z 7) 192 960 = true := @span_join (Z 7) 96 960 96 j_7_960_96 j_7_1056_96
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_384 : span (Z 7) 384 768 = true := @span_join (Z 7) 192 768 192 j_7_768_192 j_7_960_192
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_768_476 : span (Z 7) 476 768 = true := @span_join (Z 7) 384 768 92 j_7_768_384 j_7_1152_92
theorem j_7_0_1244 : span (Z 7) 1244 0 = true := @span_join (Z 7) 768 0 476 j_7_0_768 j_7_768_476
theorem z_7 : span (Z 7) 1244 0 = true := j_7_0_1244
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
theorem h_8_60_11 : span (Z 8) 11 60 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_23 : span (Z 8) 23 48 = true := @span_join (Z 8) 12 48 11 h_8_48_12 h_8_60_11
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_0_71 : span (Z 8) 71 0 = true := @span_join (Z 8) 48 0 23 j_8_0_48 j_8_48_23
theorem z_8 : span (Z 8) 71 0 = true := j_8_0_71
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 2160 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (59 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_107303__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_107303__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340204157989275606394062540951101898752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340204157989275606394062540951101898752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_107303__k10.upper, PEqualNP.Outside.V_meta_107303__k10.lower⟩
