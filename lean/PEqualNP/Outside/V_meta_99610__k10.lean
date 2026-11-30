import PEqualNP.Defs
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.V_meta_99610__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xfffffffffaea0000) 64) 0xfc00cc00f0000000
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
def rowsT : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 28, 29, 30, 31, 42, 43, 46, 47, 58, 59, 60, 61, 62, 63, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x2aaaaaaa, 0xabbd555555555555, 0xdeaaaaaaaaaaaaef, 0x55555555555577aa, 0xaaaaaaaaaabbd555, 0x555555555deaaaaa, 0xaaaaaaaef5555555, 0x5555577aaaaaaaaa, 0xaaabbd5555555555, 0x55deaaaaaaaaaaaa, 0xef55555555555577, 0xaaaaaaaaaaaabbd5, 0x55555555555deaaa, 0xaaaaaaaaaef55555, 0x555555577aaaaaaa, 0xaaaaabbd55555555, 0x5555deaaaaaaaaaa, 0xaaef555555555555, 0x77aaaaaaaaaaaabb, 0xd555555555555dea, 0xaaaaaaaaaaaef555, 0x55555555577aaaaa, 0xaaaaaaabbd555555, 0x555555deaaaaaaaa, 0xaaaaef5555555555, 0x5577aaaaaaaaaaaa, 0xbbd555555555555d, 0xeaaaaaaaaaaaaef5, 0x5555555555577aaa, 0xaaaaaaaaabbd5555, 0x55555555deaaaaaa, 0xaaaaaaef55555555, 0x555577aaaaaaaaaa, 0xaabbd55555555555, 0x5deaaaaaaaaaaaae, 0xf55555555555577a, 0xaaaaaaaaaaabbd55, 0x5555555555deaaaa, 0xaaaaaaaaef555555, 0x55555577aaaaaaaa, 0xaaaabbd555555555, 0x555deaaaaaaaaaaa, 0xaef5555555555557, 0x7aaaaaaaaaaaabbd, 0x555555555555deaa, 0xaaaaaaaaaaef5555, 0x5555555577aaaaaa, 0xaaaaaabbd5555555, 0x55555deaaaaaaaaa, 0xaaaef55555555555, 0x577aaaaaaaaaaaab, 0xbd555555555555de, 0xaaaaaaaaaaaaef55, 0x555555555577aaaa, 0xaaaaaaaabbd55555, 0x5555555deaaaaaaa, 0xaaaaaef555555555, 0x55577aaaaaaaaaaa, 0xabbd555555555555, 0xdeaaaaaaaaaaaaef, 0x55555555555577aa, 0xaaaaaaaaaabbd555, 0x555555555deaaaaa, 0xaaaaaaaef5550000, 0x0, 0x0, 0x0, 0x0, 0x3ffffffffffff, 0xfe00000000000000, 0xffffffffffffff80, 0x3fff, 0xffffffffffe00000, 0xfffffff, 0xfffffff800000000, 0x3ffffffffff, 0xfffe000000000000, 0xffffffffffffff, 0x800000000000003f, 0xffffffffffffe000, 0xfffff, 0xfffffffff8000000, 0x3ffffffff, 0xfffffe0000000000, 0xffffffffffff, 0xff80000000000000, 0x3fffffffffffffe0, 0xfff, 0xfffffffffff80000, 0x3ffffff, 0xfffffffe00000000, 0xffffffffff, 0xffff800000000000, 0x3fffffffffffff, 0xe00000000000000f, 0xfffffffffffff800, 0x3ffff, 0xfffffffffe000000, 0xffffffff, 0xffffff8000000000, 0x3fffffffffff, 0xffe0000000000000, 0xffffffffffffff8, 0x3ff, 0xfffffffffffe0000, 0xffffff, 0xffffffff80000000, 0x3fffffffff, 0xffffe00000000000, 0xfffffffffffff, 0xf800000000000003, 0xfffffffffffffe00, 0xffff, 0xffffffffff800000, 0x3fffffff, 0xffffffe000000000, 0xfffffffffff, 0xfff8000000000000, 0x3fffffffffffffe, 0xff, 0xffffffffffff8000, 0x3fffff, 0xffffffffe0000000, 0xfffffffff, 0xfffff80000000000, 0x3ffffffffffff, 0xfe00000000000000], fw [0x33333333, 0x32d67f9999999999, 0x6b3fccccccccccb5, 0x9fe6666666665acf, 0xf3333333332d67f9, 0x9999999996b3fccc, 0xcccccccb59fe6666, 0x666665acff333333, 0x3332d67f99999999, 0x996b3fcccccccccc, 0xb59fe6666666665a, 0xcff3333333332d67, 0xf99999999996b3fc, 0xcccccccccb59fe66, 0x66666665acff3333, 0x333332d67f999999, 0x99996b3fcccccccc, 0xccb59fe666666666, 0x5acff3333333332d, 0x67f99999999996b3, 0xfccccccccccb59fe, 0x6666666665acff33, 0x33333332d67f9999, 0x9999996b3fcccccc, 0xccccb59fe6666666, 0x665acff333333333, 0x2d67f99999999996, 0xb3fccccccccccb59, 0xfe6666666665acff, 0x3333333332d67f99, 0x999999996b3fcccc, 0xccccccb59fe66666, 0x66665acff3333333, 0x332d67f999999999, 0x96b3fccccccccccb, 0x59fe6666666665ac, 0xff3333333332d67f, 0x99999999996b3fcc, 0xccccccccb59fe666, 0x6666665acff33333, 0x33332d67f9999999, 0x9996b3fccccccccc, 0xcb59fe6666666665, 0xacff3333333332d6, 0x7f99999999996b3f, 0xccccccccccb59fe6, 0x666666665acff333, 0x3333332d67f99999, 0x999996b3fccccccc, 0xcccb59fe66666666, 0x65acff3333333332, 0xd67f99999999996b, 0x3fccccccccccb59f, 0xe6666666665acff3, 0x333333332d67f999, 0x99999996b3fccccc, 0xcccccb59fe666666, 0x6665acff33333333, 0x32d67f9999999999, 0x6b3fccccccccccb5, 0x9fe6666666665acf, 0xf3333333332d67f9, 0x9999999996b3fccc, 0xcccccccb59fe7fff, 0xffffffffffc00000, 0x0, 0xfffffffff, 0xfffff80000000000, 0x3ffffffffffff, 0xffffffffffffffff, 0x0, 0x3fff, 0xffffffffffffffff, 0xfffffffff0000000, 0x0, 0x3ffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0x3f, 0xffffffffffffffff, 0xfffffffffff00000, 0x0, 0x0, 0x0, 0xffffffffffff, 0xffffffffffffffff, 0xc000000000000000, 0xfff, 0xffffffffffffffff, 0xfffffffffc000000, 0x0, 0x0, 0x0, 0x0, 0xf, 0xffffffffffffffff, 0xfffffffffffc0000, 0x0, 0xffffffff, 0xffffffffffffffff, 0xffffc00000000000, 0x0, 0xfffffffffffffff, 0xfffffffffffffc00, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffc000000000, 0x0, 0xfffffffffffff, 0xfffffffffffffffc, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffc0000000, 0x0, 0xfffffffffff, 0xffffffffffffffff, 0xfc00000000000000, 0xff, 0xffffffffffffffff, 0xffffffffffc00000, 0x0, 0xfffffffff, 0xffffffffffffffff, 0xfffc000000000000, 0x0], fw [0x3c3c3c3c, 0x3ce799fe1e1e1e1e, 0x73ccff0f0f0f0f39, 0xe67f878787879cf3, 0x3fc3c3c3c3ce799f, 0xe1e1e1e1e73ccff0, 0xf0f0f0f39e67f878, 0x787879cf33fc3c3c, 0x3c3ce799fe1e1e1e, 0x1e73ccff0f0f0f0f, 0x39e67f878787879c, 0xf33fc3c3c3c3ce79, 0x9fe1e1e1e1e73ccf, 0xf0f0f0f0f39e67f8, 0x78787879cf33fc3c, 0x3c3c3ce799fe1e1e, 0x1e1e73ccff0f0f0f, 0xf39e67f87878787, 0x9cf33fc3c3c3c3ce, 0x799fe1e1e1e1e73c, 0xcff0f0f0f0f39e67, 0xf878787879cf33fc, 0x3c3c3c3ce799fe1e, 0x1e1e1e73ccff0f0f, 0xf0f39e67f878787, 0x879cf33fc3c3c3c3, 0xce799fe1e1e1e1e7, 0x3ccff0f0f0f0f39e, 0x67f878787879cf33, 0xfc3c3c3c3ce799fe, 0x1e1e1e1e73ccff0f, 0xf0f0f39e67f8787, 0x87879cf33fc3c3c3, 0xc3ce799fe1e1e1e1, 0xe73ccff0f0f0f0f3, 0x9e67f878787879cf, 0x33fc3c3c3c3ce799, 0xfe1e1e1e1e73ccff, 0xf0f0f0f39e67f87, 0x8787879cf33fc3c3, 0xc3c3ce799fe1e1e1, 0xe1e73ccff0f0f0f0, 0xf39e67f878787879, 0xcf33fc3c3c3c3ce7, 0x99fe1e1e1e1e73cc, 0xff0f0f0f0f39e67f, 0x878787879cf33fc3, 0xc3c3c3ce799fe1e1, 0xe1e1e73ccff0f0f0, 0xf0f39e67f8787878, 0x79cf33fc3c3c3c3c, 0xe799fe1e1e1e1e73, 0xccff0f0f0f0f39e6, 0x7f878787879cf33f, 0xc3c3c3c3ce799fe1, 0xe1e1e1e73ccff0f0, 0xf0f0f39e67f87878, 0x7879cf33fc3c3c3c, 0x3ce799fe1e1e1e1e, 0x73ccff0f0f0f0f39, 0xe67f878787879cf3, 0x3fc3c3c3c3ce799f, 0xe1e1e1e1e73ccff0, 0xf0f0f0f39e678000, 0x0, 0x1fffffff, 0xfffffff000000000, 0x0, 0x3ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffc000, 0x0, 0x0, 0x0, 0x3ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffc0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff000, 0x0, 0x0, 0x0, 0xffffffffff, 0xffffffffffffffff, 0xffc0000000000000, 0xf, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0x0, 0x0, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffff000000000, 0x0, 0x0, 0x0], fw [0x3fc03fc0, 0x3f07ffffe01fe01f, 0x83fffff00ff00fc1, 0xfffff807f807e0ff, 0xfffc03fc03f07fff, 0xfe01fe01f83fffff, 0xff00fc1fffff80, 0x7f807e0fffffc03f, 0xc03f07ffffe01fe0, 0x1f83fffff00ff00f, 0xc1fffff807f807e0, 0xfffffc03fc03f07f, 0xfffe01fe01f83fff, 0xff00ff00fc1fffff, 0x807f807e0fffffc0, 0x3fc03f07ffffe01f, 0xe01f83fffff00ff0, 0xfc1fffff807f807, 0xe0fffffc03fc03f0, 0x7ffffe01fe01f83f, 0xffff00ff00fc1fff, 0xff807f807e0fffff, 0xc03fc03f07ffffe0, 0x1fe01f83fffff00f, 0xf00fc1fffff807f8, 0x7e0fffffc03fc03, 0xf07ffffe01fe01f8, 0x3fffff00ff00fc1f, 0xffff807f807e0fff, 0xffc03fc03f07ffff, 0xe01fe01f83fffff0, 0xff00fc1fffff807, 0xf807e0fffffc03fc, 0x3f07ffffe01fe01, 0xf83fffff00ff00fc, 0x1fffff807f807e0f, 0xffffc03fc03f07ff, 0xffe01fe01f83ffff, 0xf00ff00fc1fffff8, 0x7f807e0fffffc03, 0xfc03f07ffffe01fe, 0x1f83fffff00ff00, 0xfc1fffff807f807e, 0xfffffc03fc03f07, 0xffffe01fe01f83ff, 0xfff00ff00fc1ffff, 0xf807f807e0fffffc, 0x3fc03f07ffffe01, 0xfe01f83fffff00ff, 0xfc1fffff807f80, 0x7e0fffffc03fc03f, 0x7ffffe01fe01f83, 0xfffff00ff00fc1ff, 0xfff807f807e0ffff, 0xfc03fc03f07ffffe, 0x1fe01f83fffff00, 0xff00fc1fffff807f, 0x807e0fffffc03fc0, 0x3f07ffffe01fe01f, 0x83fffff00ff00fc1, 0xfffff807f807e0ff, 0xfffc03fc03f07fff, 0xfe01fe01f83fffff, 0xff00fc1fffffff, 0xffffffffffffffff, 0xffffffffe0000000, 0x0, 0x0, 0x3ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffc0000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3ffffffff, 0xffffffffffffffff, 0xffff000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffff0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3fffc000, 0x3fffe1ffffe0001f, 0xfff0fffff0000fff, 0xf87ffff80007fffc, 0x3ffffc0003fffe1f, 0xfffe0001ffff0fff, 0xff0000ffff87ffff, 0x80007fffc3ffffc0, 0x3fffe1ffffe000, 0x1ffff0fffff0000f, 0xfff87ffff80007ff, 0xfc3ffffc0003fffe, 0x1ffffe0001ffff0f, 0xffff0000ffff87ff, 0xff80007fffc3ffff, 0xc0003fffe1ffffe0, 0x1ffff0fffff000, 0xffff87ffff80007, 0xfffc3ffffc0003ff, 0xfe1ffffe0001ffff, 0xfffff0000ffff87, 0xffff80007fffc3ff, 0xffc0003fffe1ffff, 0xe0001ffff0fffff0, 0xffff87ffff800, 0x7fffc3ffffc0003, 0xfffe1ffffe0001ff, 0xff0fffff0000ffff, 0x87ffff80007fffc3, 0xffffc0003fffe1ff, 0xffe0001ffff0ffff, 0xf0000ffff87ffff8, 0x7fffc3ffffc00, 0x3fffe1ffffe0001, 0xffff0fffff0000ff, 0xff87ffff80007fff, 0xc3ffffc0003fffe1, 0xffffe0001ffff0ff, 0xfff0000ffff87fff, 0xf80007fffc3ffffc, 0x3fffe1ffffe00, 0x1ffff0fffff0000, 0xffff87ffff80007f, 0xffc3ffffc0003fff, 0xe1ffffe0001ffff0, 0xfffff0000ffff87f, 0xfff80007fffc3fff, 0xfc0003fffe1ffffe, 0x1ffff0fffff00, 0xffff87ffff8000, 0x7fffc3ffffc0003f, 0xffe1ffffe0001fff, 0xf0fffff0000ffff8, 0x7ffff80007fffc3f, 0xfffc0003fffe1fff, 0xfe0001ffff0fffff, 0xffff87ffff80, 0x7fffc3ffffc000, 0x3fffe1ffffe0001f, 0xfff0fffff0000fff, 0xf87ffff80007fffc, 0x3ffffc0003fffe1f, 0xfffe0001ffff0fff, 0xff0000ffff87ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffc000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3ffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff0000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3fffffff, 0xc007fe1fffffffe0, 0x3ff0ffffffff001, 0xff87fffffff800ff, 0xc3fffffffc007fe1, 0xfffffffe003ff0ff, 0xffffff001ff87fff, 0xffff800ffc3fffff, 0xffc007fe1fffffff, 0xe003ff0ffffffff0, 0x1ff87fffffff800, 0xffc3fffffffc007f, 0xe1fffffffe003ff0, 0xffffffff001ff87f, 0xffffff800ffc3fff, 0xffffc007fe1fffff, 0xffe003ff0fffffff, 0xf001ff87fffffff8, 0xffc3fffffffc00, 0x7fe1fffffffe003f, 0xf0ffffffff001ff8, 0x7fffffff800ffc3f, 0xffffffc007fe1fff, 0xffffe003ff0fffff, 0xfff001ff87ffffff, 0xf800ffc3fffffffc, 0x7fe1fffffffe00, 0x3ff0ffffffff001f, 0xf87fffffff800ffc, 0x3fffffffc007fe1f, 0xffffffe003ff0fff, 0xfffff001ff87ffff, 0xfff800ffc3ffffff, 0xfc007fe1fffffffe, 0x3ff0ffffffff00, 0x1ff87fffffff800f, 0xfc3fffffffc007fe, 0x1fffffffe003ff0f, 0xfffffff001ff87ff, 0xfffff800ffc3ffff, 0xfffc007fe1ffffff, 0xfe003ff0ffffffff, 0x1ff87fffffff80, 0xffc3fffffffc007, 0xfe1fffffffe003ff, 0xffffffff001ff87, 0xfffffff800ffc3ff, 0xfffffc007fe1ffff, 0xfffe003ff0ffffff, 0xff001ff87fffffff, 0x800ffc3fffffffc0, 0x7fe1fffffffe003, 0xff0ffffffff001ff, 0x87fffffff800ffc3, 0xfffffffc007fe1ff, 0xfffffe003ff0ffff, 0xffff001ff87fffff, 0xff800ffc3fffffff, 0xc007fe1fffffffe0, 0x3ff0ffffffff001, 0xff87fffffff800ff, 0xc3fffffffc007fe1, 0xfffffffe003ff0ff, 0xffffff001ff80000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3ffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3fffffff, 0xfff8001fffffffff, 0xfc000ffffffffffe, 0x7ffffffffff00, 0x3ffffffffff8001, 0xffffffffffc000ff, 0xffffffffe0007fff, 0xfffffff0003fffff, 0xfffff8001fffffff, 0xfffc000fffffffff, 0xfe0007ffffffffff, 0x3ffffffffff80, 0x1ffffffffffc000, 0xffffffffffe0007f, 0xfffffffff0003fff, 0xfffffff8001fffff, 0xfffffc000fffffff, 0xfffe0007ffffffff, 0xff0003ffffffffff, 0x8001ffffffffffc0, 0xffffffffffe000, 0x7ffffffffff0003f, 0xfffffffff8001fff, 0xfffffffc000fffff, 0xfffffe0007ffffff, 0xffff0003ffffffff, 0xff8001ffffffffff, 0xc000ffffffffffe0, 0x7ffffffffff000, 0x3ffffffffff8001f, 0xfffffffffc000fff, 0xfffffffe0007ffff, 0xffffff0003ffffff, 0xffff8001ffffffff, 0xffc000ffffffffff, 0xe0007ffffffffff0, 0x3ffffffffff800, 0x1ffffffffffc000f, 0xfffffffffe0007ff, 0xffffffff0003ffff, 0xffffff8001ffffff, 0xffffc000ffffffff, 0xffe0007fffffffff, 0xf0003ffffffffff8, 0x1ffffffffffc00, 0xffffffffffe0007, 0xffffffffff0003ff, 0xffffffff8001ffff, 0xffffffc000ffffff, 0xffffe0007fffffff, 0xfff0003fffffffff, 0xf8001ffffffffffc, 0xffffffffffe00, 0x7ffffffffff0003, 0xffffffffff8001ff, 0xffffffffc000ffff, 0xffffffe0007fffff, 0xfffff0003fffffff, 0xfff8001fffffffff, 0xfc000ffffffffffe, 0x7ffffffffff00, 0x3ffffffffff8001, 0xffffffffffc000ff, 0xffffffffe0007fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffc00000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 4 => 24
  | 5 => 179
  | 6 => 970
  | 7 => 965
  | 8 => 68
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf9d741c0e87bff43, 0xe03374cdddca7233, 0xcaa8c9a0c9367628, 0xae364b8aa7932006, 0xa757af7491c98ca6, 0x8359f5bb6ecdb1a7, 0x576dad755125d981, 0x484d10e42de2192e, 0x1d27f9bc0e075d2b, 0xc2be7ae08f79ab8, 0x6d1cffd05579f63, 0x37c29e600679129]]
def HTl5 : List ℕ := [fw [0x52c055f850dd043d, 0x4fea7cca4f018ec0, 0x4ee03f264d0b7e6e, 0x4a0038e549115c17, 0x482641f046c7848e, 0x464acc73452848bc, 0x44ecd82a44a6f435, 0x439596be3de4419d, 0x3d71890139f38559, 0x38b64311384c7287, 0x37727f42364d5bdd, 0x35adf92734dbaf0d, 0x32479c9c31000a57, 0x30252f373003e811, 0x2b62a4992a91c5a2, 0x2893d83125a88e14, 0x2508afd7212aff1e, 0x1f98e4f01eb55a8a, 0x1e8b9ced1d5c986f, 0x19b1dd4d1992e92c, 0x193b2f7d17861d48, 0x175fba0016c50647, 0x15ffdfb914bbdb07, 0x14845ff5132ddc38, 0x10cbdbfa106279fb, 0xfe0c2560e3c8c01, 0xe075d2b0d701cb8, 0xd6251c10c62da5d, 0xc3435a30c2be7ae, 0xc0c1d3f07eb7a4f, 0x6d9c0d50563c364, 0x36fe6b903555af2], fw [0xa08110fa9f9374a2, 0x9d7ecc959d4a274d, 0x9cd775999cd2e5b8, 0x9942bc9c98414b8c, 0x981d8423976c6a76, 0x9736939d952cf4ae, 0x94624fcc9431a9d3, 0x93b07c5a915443e8, 0x909777558b284537, 0x8ae811ce8a0f3270, 0x89b64c1d881185d2, 0x870787fe8661be20, 0x8518682784f18de6, 0x83fc799f835b6afb, 0x827ea1f78277b732, 0x7fde9d0d7fd7a733, 0x7f5428287b7f8559, 0x79c11a4d793a2137, 0x780fd1d675d0f155, 0x72a6bcfe725f74f5, 0x71955a197110af42, 0x70338b976f62aca0, 0x6e2dc9f06be16070, 0x683df2566805052e, 0x67be9db06783cdcf, 0x661cdf2364a9d286, 0x646e61f46469cbee, 0x63c14c14627dac53, 0x62687f455e90916c, 0x5d07c8c65bfc5aed, 0x5b8cf24b59369998, 0x57a24c28534c9d25], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffe8412b2, 0xf87b5830f2bce7a9, 0xf25c8ca3f1705024, 0xf089fb6cef9fe607, 0xeebb0232ed57c58d, 0xec3a1d8aebcedeae, 0xeb2efe1beb2389e5, 0xea77d168ea6a05c7, 0xe953889ee7283dcb, 0xe5b31bfae5b09a5f, 0xe5862427e24fb393, 0xdd1a0642dcabd8a6, 0xdc73f834db3edd1d, 0xd8903970d5df0e18, 0xd5215830d46a487a, 0xd3971bf6d32a68fa, 0xd22f26acd1f41f44, 0xcd78e623cc4849a0, 0xc9429a29c9367628, 0xc4cd31adc3a7732b, 0xc092dc61bade6a7d, 0xb7a36d34b56e33f1, 0xb3523260afc0e265, 0xa73e20b4a65e171d, 0xa62e8a5da592b1c3, 0xa431217aa20a6e08]]
def HTl6 : List ℕ := [fw [0xf378bd40ecdef5f, 0xebf80950e901e24, 0xe2d86310e287e54, 0xe016b740d7705c2, 0xd7415340d012f4a, 0xc2e98840c184140, 0xc0a76490bf327f2, 0xbe3e2a40b9232f0, 0xb0afee50adc5a2b, 0xac4a8910a1a1c9a, 0x9dec55b092318c9, 0x8eaeb640884d7ae, 0x7d7ac8a07abf850, 0x7a2d8c40773338f, 0x73be2660720f0a6, 0x716eb6506e05311, 0x69d64100676123b, 0x673fd0b066b9f6d, 0x6403a9f0634e8ad, 0x6179652057bc693, 0x4eb983b04dfc99e, 0x4c722b604c2a98f, 0x47c9ef603de370e, 0x3abe4380381de9d, 0x3425467032bb318, 0x2aa53cb02a6cfc2, 0x23efb3c02211bba, 0x2180b4102038aaa, 0x17a4b8f0104d6e8, 0xf830db00c4f9a8, 0xac493e00698de8, 0x668fa40047e7d9], fw [0x1f02b6911e6220c6, 0x1e4ec5cc1e172834, 0x1dc6a3571d8594fe, 0x1d7984231d76508c, 0x1c8085211c5bd54f, 0x1c37aeae1c020b8a, 0x1bdd84671bc7b28b, 0x1ba743ec1b5df5c7, 0x1aecca9a1a6fab98, 0x1a52eced19e491d0, 0x19a906e3194d9813, 0x1914ae0f19130d6d, 0x1896c4161894ad46, 0x18733eec185a01d5, 0x183e1f6317891e54, 0x1776120a1738eb0c, 0x172c5f96166c1d75, 0x160a144e15dcfe3b, 0x15ba4a0315ae2a50, 0x1590a289157e60d1, 0x15415aaf15203529, 0x14bbdb0714b8fea8, 0x1495217a13cc731a, 0x1310fc4712da88ac, 0x129dbc90125caa7a, 0x1210110411fd44f7, 0x11d600c0111a9fc7, 0x11159fa5110688ad, 0x10cbdbfa107d8614, 0x1066c55b10634fa5, 0x10520de010514848, 0xff429570f81d42e], fw [0x2ea367042e395ae5, 0x2e2761c22d864eb6, 0x2d3b8e612c7a4649, 0x2c78a5a72c72ee7d, 0x2c590a022c1b64be, 0x2bd2c7532b62a499, 0x2b447c702b1bed5a, 0x2b0453e22b02b340, 0x2b0043912aed48a0, 0x2ad109cd2ac6ef2f, 0x2a8213f12a6f7f8d, 0x2a3073fd2a17e835, 0x29dbb65c29becad1, 0x291803cd2910963f, 0x28f812f028ea759b, 0x2895fc242857e459, 0x276fae3427042be8, 0x26ac3e0426a48d4c, 0x268a6d7c265a14fe, 0x262884c7261f3fbc, 0x25ecb7f224ab79e8, 0x23b40430236750e3, 0x2364f4442326fb15, 0x23044b572302aab5, 0x22fe7427227b7cd6, 0x22588ffc2228f9b6, 0x2115c55d20d7fe94, 0x20abfb5a2093b87c, 0x208ecbb2208a6b72, 0x20644c4020517827, 0x1fefad591fd323a6, 0x1fa733e81f7f31c5], fw [0x3f8e69b23f4634b3, 0x3f461ebd3e7555bc, 0x3d9abaa63d6da887, 0x3cf54f8d3cee59b3, 0x3c55c4023c1e5aff, 0x3c12f9ff3bd8a100, 0x3b9d2a513b3bd0ab, 0x3b212ac93afdb90f, 0x3af3fd293aca6925, 0x3a63db6239c52dce, 0x397c9f0b3923fbe2, 0x386af04a3816ff0a, 0x380b3c893786a87a, 0x36f4970f36ef47e2, 0x36e86f6036da184d, 0x36ab0bd8369676eb, 0x366f31cf3662a918, 0x365ccd1a3650d3b7, 0x363f304536192d63, 0x35ae1b38358f8b56, 0x3556976b34f58065, 0x34b9d4633485b874, 0x345f1cd533e44785, 0x33c401a833b8a091, 0x337c750a32fb3e68, 0x32758d1e3264c8e9, 0x32335743320281f1, 0x31e6ef3531e69f6d, 0x319121293169c35e, 0x306525b52f762775, 0x2f1577932ecd53bf, 0x2eac0c992ea3ef6f], fw [0x4ee802974ede4234, 0x4edabfcc4ebcfb0e, 0x4e6fcb284e6af668, 0x4def6b204d8e701f, 0x4d887bc84d83a5af, 0x4cc8695c4cb1f064, 0x4c232c144b13a1b5, 0x4aeac0bf4ae1be02, 0x4a7c5d6c4a61bac3, 0x4a4ab3744a4a9c8a, 0x48fb641048ef6448, 0x48e7253048c6bc11, 0x48a85d6d487c9e1e, 0x4877011e4844063c, 0x47fec44e47e4be5a, 0x47c9309a47ae24e1, 0x47a892144725e4f0, 0x46ee211d46642f0c, 0x4618172545b3bff4, 0x45a3403445941c1a, 0x452db74644e39a71, 0x44214c05441e3a7e, 0x440f745543d549be, 0x43d06d4443c4f2a5, 0x43b8535b4394fcb2, 0x438aae714313992a, 0x4184225c410d0702, 0x410ad3fd40721d7b, 0x40608ed440518a67, 0x4023d2334008caab, 0x40087eb93fe7242d, 0x3fe4121b3f955477], fw [0x6195b51c615c5a1a, 0x6147d3fa6115d97e, 0x60ccd96260be97e0, 0x6095140a5fd52d66, 0x5f6226065f23d3eb, 0x5f2120885efa9bbb, 0x5ea881fa5dbcb1c2, 0x5d97c37a5d408ff7, 0x5cf23a775c9c5968, 0x5c4cdd9a5c473d53, 0x5c34cfdb5c2a9bfe, 0x5bfc5aed5af560e5, 0x5ae53d205aa62017, 0x5aa47f755a957f15, 0x5a8429af5a3e274c, 0x59ee281959e99838, 0x59b715b75962f78d, 0x578bccc7574aeb25, 0x57095f4056de628c, 0x56741623566c0e4b, 0x56596f1c562b923f, 0x5611aebf55a483ef, 0x558cfbf555394c97, 0x553436a355066eda, 0x5496a6e9544d461d, 0x544684fd53a1830c, 0x53493185531ca25f, 0x51f4c1ad51ee6196, 0x51a20f9e51485c53, 0x5115823850948c67, 0x5088e9ca4fc8e2a1, 0x4fa309ee4f43c122], fw [0x7110c65b70d18874, 0x70a1e51e706d36b2, 0x70338b976ff95283, 0x6fe50d4a6fb8d3ca, 0x6faa55ba6fa96114, 0x6f547c996f0604e0, 0x6eee19046eaf2bb7, 0x6ea36dda6e44707c, 0x6e384bab6debadfa, 0x6dcb35e26db89858, 0x6db64abe6d316016, 0x6cd2b2746c879a8a, 0x6c57c8126c208fdc, 0x6c00f1956bf022a9, 0x6b94af266b9021d9, 0x6b1e49ca6a2cb5a0, 0x6a20f787696a35de, 0x6910bdd068ea091c, 0x68b94be268b9278c, 0x6822b2ff680dd0c7, 0x67a75bae67302d3f, 0x6708a4bc66faaa00, 0x66e616de663f8d53, 0x6633ab6d6604a384, 0x658fb0f56581895e, 0x651bacf764ef7663, 0x64d08c7e647b48a8, 0x6454d33463e15bb9, 0x63d9358063a5eb27, 0x63453cdd631e4d26, 0x62f2718562625115, 0x6233745661f6a431], fw [0x856040c085262c99, 0x84ff700683a52d8f, 0x83562b52832f3b9b, 0x82a49e2782a110f4, 0x82a0bca2829000a2, 0x824f1fa48220546b, 0x82038f8381e3e42d, 0x81665ff4815e46b2, 0x810cac94810aabf9, 0x80e42bb080c62239, 0x80be25ab80b875e0, 0x80b398e47fa07fe5, 0x7f88c6db7f87c931, 0x7f6b055a7f34c260, 0x7efeb0f17e6cea64, 0x7e1b52f57dde9cb2, 0x7d1fee217cc5e164, 0x7cab86fa7c856f31, 0x7bc8bee97bb975a8, 0x7b675de97ab56dea, 0x7a6a446a79f2df61, 0x79e5b7d2799ba291, 0x7925f71c78d405d3, 0x78cab6627831c6ef, 0x77aa9f6b76f1ed85, 0x76e809737695096e, 0x76172a7c75821844, 0x750e3b4774ba1fb4, 0x741cff2a7418628a, 0x73b34b8a732e6da6, 0x728bc7257224edc0, 0x7205b02271955a19], fw [0x90caa21390adce76, 0x909ba8e19041408b, 0x9038870e902f51b0, 0x8ffc68708ff0dc15, 0x8fc9c23f8fc518a6, 0x8fc2c9788fb2ce36, 0x8f68d5378f5a150f, 0x8f3f6e428f2f5a02, 0x8e9bf3d68e82646a, 0x8e15eae38de1965a, 0x8dd138598dc290b2, 0x8d84bf778d3e351c, 0x8cc68deb8c7a13b1, 0x8c317e518c0a0773, 0x8c01111e8bbc3a97, 0x8b4ef13b8b26f77f, 0x8b1ad04d8aff179c, 0x8aecee438abcc962, 0x8a9a3e708a923daa, 0x8a8f98a38a7903e9, 0x8a73add189d0fb7e, 0x89d0a8bc89d069bf, 0x89cff26089cac4be, 0x8990365689640764, 0x895efc2088b756f8, 0x88acea408820c475, 0x880c7ac38757c0b3, 0x8734de438723a0fa, 0x86f7055386b9aa5a, 0x86a260d686977a17, 0x8665e1c98663ff4c, 0x8629b7b685ce0837], fw [0xa62e8a5da5e6453c, 0xa57e9024a550ae97, 0xa4cde446a4c47a7d, 0xa4872a52a2c9ce7a, 0xa2b58c9ca273c90a, 0xa2147df8a1f4d2a2, 0xa1d85c11a1ce8a60, 0xa1ad60f6a19f1724, 0xa19ce595a0f3a61e, 0xa0d7ca48a0b29290, 0x9ff3f9489fe17cd0, 0x9f6666139ed201ff, 0x9ec7c4f99e3b992a, 0x9e226e9a9dcad3e8, 0x9c9260d99c193b68, 0x9be7354d9bb55195, 0x9b7b0a409af6acdd, 0x9aeca87699d51b48, 0x99bbae93993ae53b, 0x992c341598dba4d7, 0x98b8a625988d3533, 0x985c1c1698558f9d, 0x97fbade297926104, 0x977596e89702dbfa, 0x96c5a8ab96acbe08, 0x962818f1961b3fb2, 0x95d362d7950923af, 0x941c77c0941c5aef, 0x93f80d7b93cbc632, 0x937e1a4392c7e247, 0x92a259399225fe6f, 0x917e263891689a5e], fw [0xb4b49698b496129f, 0xb44a8a79b3e607ab, 0xb30932a9b253730e, 0xb236ece4b20f04b0, 0xb204850eb1d42149, 0xb16ab292b1625caf, 0xb14a160ab147ead4, 0xb05eda6cb00d56e5, 0xafe72352afd39a29, 0xaf733f23af72d557, 0xaf6e72c9af6e2d6c, 0xaf1ed6cfaef08547, 0xae9d12d7ae8702a4, 0xae6c5a77ae6104ab, 0xae17dd16ada0adec, 0xad439d32ad2dfc38, 0xad06d331acf2d417, 0xacb69887ac5d0203, 0xac01872aabf07c9b, 0xabd1b4b2abcd290c, 0xabb43edeabb18d05, 0xab9cfe3eab106909, 0xab0f1cecaa7d3d5d, 0xaa52705caa2d9be5, 0xaa2602b1aa141c6a, 0xa9f75493a9e15834, 0xa9a124cba985725a, 0xa97efea8a8e5912e, 0xa8c8456da85041fe, 0xa81d6938a8120be2, 0xa794a646a78e83e8, 0xa772bf67a6ca98cf], fw [0xc9f283d8c9e389a5, 0xc98a730ac970febf, 0xc94ae81ec9429a29, 0xc8738482c7b6180f, 0xc79cfec0c74eb4b2, 0xc6500561c63dc896, 0xc62a36b8c61657a6, 0xc580227ec56525de, 0xc53248d1c517d71f, 0xc4e266cbc4da2d60, 0xc4cd31adc443ab09, 0xc3f07350c3d9d780, 0xc3c5fa91c3657ee8, 0xc2d7d32cc2c50e97, 0xc2899e05c234126a, 0xc211179dc20ddb71, 0xc1260208c10c627d, 0xc0c38105c0869934, 0xbedc1447be645adc, 0xbe4c879fbe2a5bf1, 0xbe130aa7bdbd3465, 0xbc867994bc4bb329, 0xbbf2e00bbb9e2560, 0xbb9ac532bb8bf8b5, 0xbb42ab89ba41a737, 0xb9d6c09ab9cc9d08, 0xb962dc6bb9261746, 0xb74cd09fb6d69720, 0xb6b979e0b63ecc2a, 0xb62c2e27b6257d73, 0xb6250a60b5f12472, 0xb5c151fab5920ab0], fw [0xd6fe3560d6ee495f, 0xd6d9754ad6a99ba7, 0xd653a3f7d64f7a28, 0xd63f8c78d635f8d5, 0xd5f22cc4d58340fd, 0xd560af9ed5177ce9, 0xd513e024d4c9c784, 0xd4766c7bd468a184, 0xd3c97cb8d33a8566, 0xd3338cd0d2df0e98, 0xd2c2db38d29292fb, 0xd28b3d6ad27bbb74, 0xd1beaac5d19b9b84, 0xd19b3672d142b0f6, 0xd0ff644dd0e96300, 0xd0448eb3d03e0d74, 0xd00afe57cff5a63f, 0xcfbbb036cf9e4971, 0xcf83c3cccf48c0c6, 0xcf2623e2cec9caa8, 0xce5700d4ce43bd15, 0xce386275cdf74414, 0xcde28e75cdda6483, 0xcd3ef0b3ccfeac17, 0xccf774d1ccc786fc, 0xcc73ac44cc6124f4, 0xcc39e63bcc33a705, 0xcc29be0dcb9a7014, 0xcb015baeca86cf33, 0xca79043cca76367c, 0xca697c1bca442df9, 0xca34df13ca11967e], fw [0xecaaec11eca7e8d8, 0xec849ab9ec5f7901, 0xec44957aebe27a89, 0xebb04daaeb72c56a, 0xeb645ec8eb39e150, 0xeb119b92eaf592e8, 0xea9564e2ea6a411f, 0xe9714133e904316f, 0xe8e2a85ce8c97bdf, 0xe893655ae8314ee1, 0xe829d6e1e7abe890, 0xe7543a3de710022c, 0xe61bca7fe5f12469, 0xe5d7af5ee5aa8aac, 0xe5741e26e55cf759, 0xe528c594e4b263ce, 0xe46036c5e45cad3f, 0xe3fed6c3e3c94618, 0xe3628048e33ed2fe, 0xe1d97347e0676bfc, 0xe04d6f22e01f25b1, 0xdfc9d9e8dfb3e0a2, 0xdf367b06deee07f1, 0xde747208de41b199, 0xddd955eedd1a0642, 0xdc016ecddbed48b9, 0xdbcc0d05dba24f68, 0xda70997dda4af43a, 0xda342bfbd9e6fe49, 0xd99ac16ad99920c8, 0xd8d415d3d87a70d5, 0xd808e51dd75dbf14], fw [0xfc245681fbca063a, 0xfb9ab389fafaf418, 0xfaa8ab3bfa79a7ec, 0xfa5be2affa44caa8, 0xfa0a8a7ef9aa0f3d, 0xf9a7c7f5f8532753, 0xf7652390f719f875, 0xf70a37d4f69f40be, 0xf6978620f68e7e38, 0xf63484a2f5e1e646, 0xf5dcaac6f5ccf58c, 0xf5cc0fc1f5988697, 0xf5632502f5285dd2, 0xf50bcbcff4faa8e7, 0xf485d3a2f4843300, 0xf43cc251f3da6b2d, 0xf394b4cbf360de7b, 0xf34231c1f2c4aba2, 0xf26ac4d2f1f26188, 0xf1e37bf7f19c3ba8, 0xf178955af10d330b, 0xf104b12bf0e839a9, 0xf0a0f2a2f07bd480, 0xf01f42edf00998a9, 0xef9fe607ef3825be, 0xef21b0a8eeb55aaa, 0xeead751dee1fa13c, 0xedf37ceaedf0bfa4, 0xed92f932ed64c75c, 0xed6326baed3be1b2, 0xed1a9a8ced02f192, 0xeccdec52ecbebd22], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffd9deb3ff7be217, 0xff52c24afeec1672, 0xfee738c9fd9ca123, 0xfd6fa21dfcf7cd95, 0xfcd41d91fc488649]]
def HTl7 : List ℕ := [fw [0xf49535b0f094e1c, 0xe901e240e5ceeb5, 0xe1bd84f0dd54cee, 0xd9f9c4a0d8f7799, 0xd6a7ed40d1e66ed, 0xcd5aab90ccc1fe2, 0xcba0fbc0c9fd03d, 0xc6c4fb70c34070e, 0xc0a76490bebef62, 0xbb0f0810b86ff54, 0xb77d0240b60fbda, 0xadc5a2b0a3af7c5, 0xa2a693b098d883a, 0x97e5531095fb8db, 0x83cd86c082a5435, 0x81123c50700cd44, 0x6d98cb606c03e91, 0x66b9f6d06179652, 0x6052d28051c2193, 0x4f4869304c066da, 0x48dfd1c046ea925, 0x41490ad037ae18c, 0x358bde4032ec9a5, 0x324c37e0315c041, 0x2cbb24c02ca7274, 0x280d070027f65d2, 0x263f93a024469c6, 0x21b934a02180b41, 0x1ea78ef0181fc9b, 0x10e8cf60104d6e8, 0xd6e1b100cb7d96, 0xc94042002a4baa], fw [0x220f756b220628e3, 0x21fce57821fb6764, 0x21ebdf7c20da2eb7, 0x20bd657f20108eea, 0x1fd323a61f99043e, 0x1f36f03a1efba0d6, 0x1eac679c1e953877, 0x1e763f621e738fc2, 0x1e3c653d1e0fa6c0, 0x1d5db7c81d209b51, 0x1c6ec7df1c020b8a, 0x1bc7b28b1b7ab3ac, 0x1b28a9a91b03f9d7, 0x1aecca9a1a574277, 0x1a52eced1a3e49ca, 0x1a0d299419e1808c, 0x19d2c56c19b60148, 0x19130d6d188cb658, 0x18285f271731318a, 0x16e58d8d16cdc837, 0x15952a49152f26e4, 0x14d6e31614abb4e9, 0x14983e3c14564ed8, 0x13d97a5e13b80592, 0x134493f71339cda2, 0x131b95a212c65d7a, 0x127497a2125786e6, 0x11f8a80b11d600c0, 0x11c28d8d11b93da0, 0x10b8358c10a51b66, 0x106f7d05106ee774, 0x103c59440f5a05a4], fw [0x32502e383224edc7, 0x320d818131e75059, 0x3173f44f310ced71, 0x30db7bcb307d4534, 0x307085a630071cab, 0x2ff230272fbf7754, 0x2f9b27642f3faf73, 0x2eac0c992e395ae5, 0x2e367d072e20cab8, 0x2db0b8ea2ce6992e, 0x2cbb9caf2c7b31a1, 0x2c7512542c07655c, 0x2bfdca8b2bd5efcc, 0x2bb4a2f62b977a24, 0x2b96ae662b6e189b, 0x2b02b3402acf4ad8, 0x2a3e929a2a396cc1, 0x2a005ad629af341b, 0x2959e515294e52e5, 0x2917a41528ff0edb, 0x28ea759b28d89885, 0x28c00cbd28ab61a6, 0x289c04e428650df9, 0x27eef3f127b1ddfc, 0x273e20ac2727ef2b, 0x2680e85e2603819e, 0x25f4d20125cfda0c, 0x252d1008252be7f4, 0x2446dfbf2443a4de, 0x23b404302387816c, 0x234a5ded231b344f, 0x2302aab52295490e], fw [0x43ae2c974394fcb2, 0x4313992a422063e0, 0x41f8705141f4239a, 0x41e3029241d249d5, 0x4101340640bc90f9, 0x408a84323fed9692, 0x3fe918273fda559b, 0x3fb2f8853f8a8cba, 0x3f53fb293f4634b3, 0x3ef879b03eca088f, 0x3eb189823e39c0a7, 0x3dfade303c7fb654, 0x3c1563713c148b0f, 0x3c107de53c0120bc, 0x3bb6656d3b39981e, 0x3b14e84c3a8657f7, 0x39e8790939e79c77, 0x399d698c3923fbe2, 0x3916ce5738de9023, 0x38ba311338a1b6d8, 0x389da4cd386d5256, 0x3848229f37cc206a, 0x37bb8ac53759da17, 0x36f3025b36383651, 0x35eab85335a76827, 0x35175657350acda0, 0x34f9df8f34bee820, 0x34b2ff2634673d4d, 0x3449b58633ecc6ee, 0x33c8f40733951d6a, 0x328586173267b285, 0x326780d332515c78], fw [0x52fd7f6b52f7b9fe, 0x51f4c1ad51a25459, 0x51895d4f51332a40, 0x512c3cef511ddbe6, 0x506a572c502be67c, 0x4fe5da274f5b70a5, 0x4f14e64a4ec1aeea, 0x4eb35ca64e5e107b, 0x4e29f0c24d4f398e, 0x4d2f33ac4d11116c, 0x4d0964394cacba16, 0x4c4fa97f4c460c82, 0x4c30a0504b8a1046, 0x4b1b25084ab6f4df, 0x4a7c5d6c4a2baaac, 0x49d6ac4749614973, 0x4928928a4926cc85, 0x49051741490424b7, 0x48ed3d6448e986fa, 0x48d0fb3248af02e9, 0x48a85d6d48a2e6c4, 0x47ea7b7847b9c703, 0x47ae5c5e474f0f21, 0x467ab9e4464b34e2, 0x463ef6a7460500b9, 0x45d7b74b457d0d15, 0x4552ddef453cc642, 0x450c539444c03bad, 0x44b1e0e0446e7333, 0x445be47c443a537a, 0x4438594b43da7dfa, 0x43d5dbce43d06d44], fw [0x639d0704639495d6, 0x63453cdd63236d30, 0x631f8b30631e4d26, 0x62cf12e962660237, 0x621af2aa61f9731f, 0x61f409c3619ddcd2, 0x60ff462860a8182a, 0x606152c5603dd9a4, 0x5fecc1d75fc3e6fa, 0x5f8a7b8a5f23d3eb, 0x5e9d599d5e98b0cc, 0x5dc271ac5d2893ff, 0x5d218f7a5cc44c33, 0x5cc0d8145c8a911b, 0x5bfc5aed5be8b47f, 0x5b3477785b2416c1, 0x5b22c7885ae763c7, 0x5ad46beb5aa62017, 0x5aa47f755a8e1a4d, 0x5a3975ab592fede8, 0x591ce3e1587e40cb, 0x586a5fb7585f3a3f, 0x58114dc5580ccceb, 0x5806f70858035af6, 0x57dd0edf573ed6d6, 0x56f9018156c2871e, 0x56960774564baac6, 0x5635a9ca561a3b09, 0x5573724c552844cc, 0x551bbc1554ce4f1d, 0x54bac06654a91384, 0x533ecb715331f232], fw [0x7269304b723d7cac, 0x7237cd6471cb4918, 0x71cb34c371b54e67, 0x71acc51f71613cf9, 0x713db0046fb8d3ca, 0x6fa567506f74eaac, 0x6f4d9f646f25b730, 0x6e790f2f6e6df0f3, 0x6e5e9d546e3db882, 0x6dca70c36db58ec9, 0x6d762bcb6d5ffac8, 0x6cc1b2f46cb70829, 0x6c60bce06c418ec5, 0x6c35894f6c208fdc, 0x6c00f1956bf022a9, 0x6bc01cad6b77b72b, 0x6b2e8f966a8e3c6b, 0x6a5b83026a44aeb8, 0x69f202f8697a18d2, 0x69310c0369270cbc, 0x68e19a3e68c83f85, 0x68583faa68125a66, 0x67d9b6d767d23d36, 0x67614c1466f8f347, 0x66f646da669116f3, 0x6689ab426684c894, 0x667f730565d851c7, 0x65c29f78651d4209, 0x6503443d64fce518, 0x64dbcff564d12a22, 0x64c91305648971e7, 0x646cd2f163e6ca43], fw [0x821bdbc582038f83, 0x8202253781e3e42d, 0x80df1a4280769dee, 0x806ab335804ec819, 0x7fd814eb7fbde195, 0x7f8c50387f7c8d70, 0x7f77573a7f50107f, 0x7f37c6407f230235, 0x7eac6ba97e3b48c5, 0x7da6d5797da37798, 0x7d327def7d1fc1cb, 0x7c699f4c7bf9a2f4, 0x7bbae6607b7b0d5c, 0x7b6a4d577b50da41, 0x7b3c22d67b29bd27, 0x7ab56dea7a495b78, 0x79651978796265a9, 0x790d114f78cab662, 0x788389dd787028b4, 0x7831b85777cc329a, 0x77c4336b77aa9f6b, 0x77845b8e777c2a5b, 0x76f1ed8576e80973, 0x76e73cde76beef10, 0x7696174d76252697, 0x76172a7c75c37911, 0x759abc1275675473, 0x753d2df6751e2cde, 0x74ba47357497ceaa, 0x7486d0d473b65fcf, 0x73abf28e738089d0, 0x7342e0a772b7dccd], fw [0x92c49c4892ada70d, 0x9296d40e9225fe6f, 0x9214bea291bfa781, 0x916938f59117e646, 0x9108609f90de00bd, 0x8f8a9b718f43cd69, 0x8f4020498ee0ab96, 0x8ed55d458ec46160, 0x8ebc67d78e9ad641, 0x8e8c05398e73906e, 0x8e5fbdd98e1b91bd, 0x8dd77e8a8d620fec, 0x8cf74e0a8c71ab55, 0x8c57f04c8bca4c0c, 0x8bc515888bbc3a97, 0x8a4d49eb899512cb, 0x8990365688b756f8, 0x886afc43882348db, 0x880dcc8e880c7ac3, 0x880c2bec87cb9d39, 0x87802e9b87723a89, 0x872848fe86fa3c25, 0x86de281d86a317ba, 0x86281a5885ffe53b, 0x85e9403c85e57668, 0x85cbc5828596c678, 0x858a3702856aaaa4, 0x84ccca8f849b4231, 0x8410c2e6835202f1, 0x834672ac83345ba5, 0x831bb6f282dbde14, 0x82bcd1d0827bd85e], fw [0xa632c1ffa62a61fc, 0xa61fd65aa61ae3ef, 0xa610d3b0a5f3f438, 0xa5dcb3f7a4103f7c, 0xa4031b61a3d4650e, 0xa33a0b8ba1f97afd, 0xa1c93752a1735fbf, 0xa11bed92a114f1dd, 0xa114646fa0b29290, 0xa07932c89fb18f30, 0x9f9d3ead9f7065dc, 0x9ed201ff9eb4533d, 0x9e1481e19db7c3ee, 0x9d7a26879d787802, 0x9c3ac4b49b7b0a40, 0x9b6369329b0d072b, 0x9aed65a19ac15ff0, 0x9abf80329a5d08bf, 0x9a48e8d69a1d4afc, 0x99bbae9398c4fa8d, 0x984aaaa59838373f, 0x9798bdac978d18d0, 0x978157ab96dac688, 0x96c5a8ab96c101ec, 0x963a858c961b3fb2, 0x9606df4d95a4cc71, 0x95a26148959b5dd2, 0x954e1c6b94c504dc, 0x94c3643a948ba502, 0x940d011893f027ca, 0x93c74e44934af02b, 0x932d60e2930465d0], fw [0xb434a4b8b42abdf7, 0xb40bf7aab3d336e4, 0xb3c50ceab3ae38a0, 0xb387eb9ab37b5931, 0xb35cbb20b31bc267, 0xb2f2af01b2d58abd, 0xb1e87956b1c98430, 0xb1733a9cb15aaf94, 0xb13e7158b1076398, 0xb106ee38b0fce001, 0xb092c191b0330df2, 0xb0018ec4aff1868b, 0xaf8a2a66af54bbde, 0xaef636eeaef19a0b, 0xaec5c9bbaeb5f071, 0xae21e834adf8813f, 0xade86cffadc8d783, 0xadc6fb57adb7a522, 0xad8b63f7ad092933, 0xacc0019eacb69887, 0xac737018ab62fd07, 0xaacbb5a8aa8db3fb, 0xaa68d010aa65d7f3, 0xaa5b5f5baa59b18d, 0xaa19a412a9d56fa2, 0xa9be9b58a9a60140, 0xa985d8a6a983f1cb, 0xa983ac01a92e0e14, 0xa91468fea8a9da6c, 0xa85ae99ba81d1a61, 0xa80c4568a7b4ae10, 0xa6787b32a6736274], fw [0xc9276b7dc911a0a3, 0xc8d1b880c8b9bb06, 0xc855eac6c8295b3e, 0xc71ba90ac6fd9315, 0xc6a3f47bc65e3c97, 0xc558f700c543b7f3, 0xc4b98b3fc4a283e5, 0xc437a321c41451a9, 0xc400f4e7c3d4c710, 0xc3b4dd00c3afbd8a, 0xc38aaf86c37276c4, 0xc35085cfc2ca7d21, 0xc2b90f90c2772f92, 0xc24fc425c1935171, 0xc182d90ec12cdc07, 0xc05906e2bff1474e, 0xbfebb9fabfb73f25, 0xbf9cfb15bf37ce35, 0xbef13ba3beab88d5, 0xbea799d8be712d09, 0xbe3af46abddbac23, 0xbdb1a9e0bd8b14fc, 0xbd0c7f64bba6f96e, 0xbba05d74baf3d7b1, 0xbad24e65b9c79497, 0xb95f3ccab8ba79a1, 0xb7a7426ab7750049, 0xb761f3a9b75513e7, 0xb74cd09fb6f36f96, 0xb6c0c1bdb64b7401, 0xb5b6eb82b5285473, 0xb4d452afb4b4deec], fw [0xdadd55d2dad2c2dd, 0xda8d0307da4af43a, 0xd9f99e19d9aaa514, 0xd99920c8d997379c, 0xd8f0e6c4d8b5f57f, 0xd7683180d753db92, 0xd70d5137d6fb985b, 0xd6fb444bd6a96e7e, 0xd680f88ad6043e28, 0xd5de8f8bd58ffc79, 0xd58199d2d533d5f4, 0xd512445ed4e54124, 0xd44a52e9d3b31b7f, 0xd36da995d3039d76, 0xd2c4dccbd2496cd6, 0xd23874fad0f138cf, 0xd0e33d8ed0e32595, 0xd066cf4dcfacf1a5, 0xcf26c37fce91e1a9, 0xce3aebdacde28e75, 0xcdd7e9cccda414b3, 0xcd7a4ccecd468eb3, 0xcd262801cd1a17a8, 0xcd0e6eb3cce99cb1, 0xccd0f013cc89ef5b, 0xcc845e8dcc73ac44, 0xcc33a705cbf54f04, 0xcbe84306cb4438ac, 0xcb275cebcb01904a, 0xcae221d5cadd910d, 0xca6aa002ca48a42a, 0xc9d45deec9a98036], fw [0xed92f932ed6326ba, 0xec3f454aec33c774, 0xebba197feb7610da, 0xeb6a8ed7eb66e1aa, 0xeb555e33eb500d60, 0xeb31976beb04862b, 0xeab4be00ea5b10b3, 0xe9d34925e9ba6eab, 0xe96819b8e8caa97b, 0xe8c5c08be7e7bc48, 0xe7863208e76f0392, 0xe72e9ab0e710022c, 0xe706fbb9e6e7dae4, 0xe6d48c1ae66f2b0c, 0xe66e9216e66dd1fb, 0xe655ed67e5acae9f, 0xe5901100e57ec68c, 0xe54d3ad1e4ccf31a, 0xe44a9be5e386d4e4, 0xe33ed2fee304d1c7, 0xe2fcbe06e2535af1, 0xe20aa4d0e10609d5, 0xe0eae193e0abdd66, 0xe0aab0cae069c6e4, 0xe01526a2dfb3e0a2, 0xdf327af7df273e61, 0xde56b94eddcc36bc, 0xdda57e2ddd952744, 0xdd1d6dd9dcb47a13, 0xdca724eedc9155a5, 0xdc8d4eb4db7290ec, 0xdb206d63db04c626], fw [0xfe218678fddd2531, 0xfda68ea3fd77414f, 0xfd758192fd4772b0, 0xfd1f3134fcd41d91, 0xfcc60a67fc9b76cc, 0xfc7e2f2cfc339dd4, 0xfbf1bcf3fbb3b67a, 0xfb040c1bfa6bacbc, 0xfa2277b1fa0d39de, 0xf9aa0f3df96c767d, 0xf96b18acf9350d7a, 0xf929ac7af84892da, 0xf81f1e49f7dfd172, 0xf72659aaf6dbe049, 0xf6b64cfff6b3256e, 0xf670cbaef65b4c55, 0xf63aae5df5cc0fc1, 0xf5cac5fff58488cd, 0xf4843300f471141a, 0xf3f0cac8f3dcf219, 0xf385e44af3795b93, 0xf2eade35f2ab0122, 0xf2a6faf9f252a0e3, 0xf1c92155f178955a, 0xf175cf50f1205ae7, 0xf11e37f8f104b12b, 0xf09ce1a3f08069b6, 0xf077bdc2f03354b9, 0xef9c4be7ef8c3f99, 0xef7b7b64ef4a09be, 0xef49172aeeb6c3b3, 0xee32ad1cedbd4ca5], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff57513, 0xffd2c606ff6d1e2b, 0xfeee7b5afe80f18b]]
def HTl8 : List ℕ := [fw [0xe20aa4d0ddcc36bc, 0xd99920c8d066cf4d, 0xc8b9bb06c65e3c97, 0xbd0c7f64baf3d7b1, 0xb4d452afb35cbb20, 0xb2f2af01adc6fb57, 0xad092933acc0019e, 0xac737018aa59b18d, 0xa11bed929d7a2687, 0x9ac15ff0963a858c, 0x94c3643a92c49c48, 0x8ee0ab968e9ad641, 0x8dd77e8a880c2bec, 0x85ffe53b85cbc582, 0x7f8c50387da6d579, 0x7ab56dea777c2a5b, 0x73b65fcf6c60bce0, 0x68125a6667614c14, 0x65d851c7603dd9a4, 0x5be8b47f5aa47f75, 0x585f3a3f450c5394, 0x44c03bad445be47c, 0x43d5dbce3fb2f885, 0x386d525637cc206a, 0x35175657310ced71, 0x2917a41528c00cbd, 0x273e20ac2302aab5, 0x1c6ec7df1b28a9a9, 0x19130d6d188cb658, 0x14564ed8127497a2, 0xcd5aab9051c2193, 0x1ea78ef00c94042], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xef49172aeb66e1aa, 0xeb500d60e304d1c7]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 3
  | 6 => 16
  | 7 => 16
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0x679129
  | 5 => fw [0xa20a6e08, 0x534c9d2503555af2]
  | 6 => fw [0xfc488649ecbebd22, 0xd75dbf14ca11967e, 0xb5920ab0a6ca98cf, 0x91689a5e85ce0837, 0x71955a1961f6a431, 0x4f43c1223f955477, 0x2ea3ef6f1f7f31c5, 0xf81d42e0047e7d9]
  | 7 => fw [0xfe80f18bedbd4ca5, 0xdb04c626c9a98036, 0xb4b4deeca6736274, 0x930465d0827bd85e, 0x72b7dccd63e6ca43, 0x5331f23243d06d44, 0x32515c782295490e, 0xf5a05a4002a4baa]
  | 8 => 0xe304d1c700c94042
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0xa83010, 0x8223400b0320007, 0x820500aa203009d3, 0x410013230004c234, 0x36214009135000, 0x1a35100aa2040011, 0x2350036213000221, 0x40032330001a3410, 0x55240008f224003, 0x2350009924000173, 0x41008b215008a215]]
def PTl5 : List ℕ := [fw [0x9621402bb25003, 0x8130300342350219, 0x360039020500df20, 0x6015e21502912500, 0x1223102fa62401d, 0x2205035e2050055a, 0x1038220403bc235, 0x2bf30300d320401, 0x4320303a72340349, 0x205007624002d721, 0x4028524001d73230, 0x164350038423200a, 0xa21600fe34100fc3, 0x5001373030130216, 0x209250011c21600, 0xcf35200d320302d7, 0x21501fe230038135, 0x2a034001d92500, 0x371204033122501e, 0x4303010034101cd2, 0x5002a636102bf306, 0x31322401e734000, 0xdf204001220401bb, 0x240030623500ec20, 0x4021d20502bf3050, 0x2fa2240083351006, 0x924000f720302693, 0x6002dc2450060351], fw [0x25d21600a935001, 0x6421502ae33000e2, 0x360017f21403b933, 0x1018231401512340, 0x210301014e21400d, 0xf203034eb5101462, 0x1403ab260013a232, 0x309240038136000, 0xaa21501c9305037a, 0x25001cc20400f520, 0x402e136000ba2120, 0x1fe3510381304001, 0xd204010023401d22, 0x400a930300f8234, 0x1e7350028834003, 0x4c25001ed3300317, 0x3500269340005f21, 0x402f020401a52060, 0xdf205017633100f, 0xc340012b221037d2, 0x4021d2040228216, 0x3230301d934100, 0x8820602542040012, 0x20501bb640022523, 0x1821502bf3040, 0x712350293206006, 0x821301ec22602932, 0x500542350044235], fw [0x476, 0x2403b922101c0a03, 0x2ad24202a623503, 0x7420601a5203035e, 0x204004772003c226, 0x28823401bba400, 0x1fe361025223001c, 0x220402faa2402702, 0x602623040293204, 0x1e7360026921400, 0xfe250006324002c1, 0x3030254235033e30, 0x301a121201373040, 0x34e741023e23400e, 0xf230029b20400ed3, 0x3018a203035b303, 0x185360034e34103, 0xb622102d72160164, 0x36001b931502b821, 0x601b9206034eb410, 0x14d204018923502c, 0xe352018522401003, 0x61012b2310175214]]
def PTl6 : List ℕ := [fw [0x5920302f420701, 0x5320300012040308, 0x234017520403b035, 0x3a520400102050, 0x1a2a4000f2204027, 0xc37000d620402962, 0x600b530402f0330, 0x22020602b730401, 0xe334101bd3070175, 0x206023620501de34, 0x28320603ae3600, 0x39430500e8221019, 0x730400a920701462, 0x4039720701bb350, 0xa1a0400feb0302, 0x4eb4101942040042, 0x20600a2207017020, 0x3006aa03037d2040, 0x3812060375240001, 0xe20402e423503187, 0x14012420500b5370, 0x2e124202f420502, 0x2d340035334000cf, 0x20502dc245015435, 0x272206033a3700, 0x355303020720502d, 0x6232028f20401bf2, 0x503a72050306207], fw [0x26204018c32402, 0x525001c5270033f, 0x23500ad304020f30, 0x2018822101635030, 0x163f02016a22002b, 0x730700fb37001ed2, 0x3017db6000fb304, 0x2d0320034d20600, 0x81740033124501aa, 0x20700a1a05011135, 0x15ba4002ae3300, 0x3983300336206037, 0xa3600118304006aa, 0x5020420401df260, 0x8a01016cb6100, 0x42205029f204035c, 0x3400323242027220, 0x400eeb41013c2040, 0x2c7b6001d2250017, 0xd760039ba53031e2, 0x1503733040206350, 0x131370010c33003, 0x1b235031030402b7, 0x30603b6207038ca4, 0x203bb20703182240, 0xcb204036a370008, 0x736001f730400c42, 0x5036335000e0205], fw [0xb061601e1a6103, 0x97205015f3030326, 0x204015c640024825, 0x23d20701523070, 0x156205004c35000e, 0xe3410097606028c2, 0x6021b3610219360, 0x139260032530603, 0x6c212032f2050246, 0x330036b2150163e0, 0x2036921301332030, 0x27d2040068304037, 0x1215030c6060339a, 0x6001631050143214, 0x1db204023320301, 0xa2a60015ca50037e, 0xb0302e5360001ca2, 0x30314205021aa600, 0xa1a030109203026, 0x9b0203c0320001cb, 0x500137350015ba60, 0x254204032d23001, 0x162040008a540009, 0x30401a4a5002de20, 0x5037330503492350, 0x35d21502df216009, 0x761401ff26001092, 0x7028320401bc303], fw [0xcf203008173003, 0x8cb5201cda610034, 0x203039eb60030ba4, 0x111303026b3300, 0x2792210325304026, 0x6204002320700ce2, 0x703772300340330, 0x182350033a33000, 0x63a5400dc714026a, 0x330005da13002c36, 0x3bb20401d2a010, 0x1b2215027c34000d, 0xb207030ba6000b0a, 0x3030e30400ee741, 0x163f53039623202, 0x22b5000e93200022, 0x20503a4205037330, 0x600ae37000873500, 0x66250017723001c, 0xda0100fdb6102b12, 0x5012a3040245204, 0xee650013130601, 0xa360301631030384, 0x2350322340032530, 0x7007d23001273040, 0x1073050002203020, 0x204016030400cc3, 0x4000992070186204], fw [0x37d206014534002, 0xad260011f207033a, 0x360039636000fb35, 0x3ac2040163e400, 0x2af2050306204022, 0xd33002bc20300222, 0x1503186240240324, 0x2d0340031520503, 0x720400df3200097, 0xa64002220603a520, 0x501d120600cd2070, 0x84204039233000c, 0x9207036b20600e02, 0x40362350037c205, 0xb536000be30500, 0x2d21500142450163, 0x40300dc61400bd35, 0x4a6001631040, 0x1b135001fd20503a, 0x9204013730300032, 0x601d42040085a53, 0x23a216035820501, 0xe22150081a530362, 0x34000f830403bf21, 0x502eb20503bc2150, 0x368a05033b340000, 0x220601a3a06023a2, 0x150188227017d730], fw [0x7322402aa33000, 0x976160077b0402b9, 0x230013e224004633, 0x251a0100883150, 0x81720036b20401c, 0xdb62034d20501222, 0x1701502170064224, 0x22c20601f735000, 0x9d340020332402e7, 0x3050325303005d21, 0x3029330302ea2070, 0x219340015b000006, 0x3a51010e20601f32, 0x703993700073205, 0x582450368a0302, 0xbd20302f42040212, 0x2070322330016c74, 0x10227270033c7160, 0x3a92060117b0300b, 0x234001bb36001242, 0x4008734000e1250, 0x163f01002220402, 0x94330004523500ec, 0x2160391204018a35, 0x38f20701a63040, 0x39ba5000e630400e, 0x720400093300077b, 0x302ae36001d9207], fw [0xa1a01016310000, 0x232060283205016c, 0x33101fb2500097b0, 0x400cd20402d52160, 0x320500c9205017, 0x82060065a60032f2, 0x600b530501b1360, 0x1ff351013a30302, 0x4020700a022102f4, 0x2060189370022c20, 0x400c030501762040, 0x1f532001e1b51023, 0xf303009421401742, 0x501d265003b0340, 0x33b350008d21403, 0x8f20502dd2040146, 0x207008a21502ab20, 0x4026030401aa2040, 0x8723502cc205001, 0xb304022020500762, 0x3008322402bd207, 0x13130401df35102, 0xb1204007e2130186, 0x2030163f50018236, 0x25420600932060, 0x10206005da60024, 0xf22003072500097b, 0x302bd206024b214], fw [0x367225017d74000, 0x97b050088316017d, 0xa2402c4240037a30, 0x5013130501793060, 0x2625003ae350010, 0x3205001a20403396, 0x5004c3600144312, 0x334360017726001, 0x63505033335001e2, 0x217025520503ac20, 0x5011620500eea510, 0x34d230006e350016, 0xca53024eb6102962, 0x4002a23040178207, 0x277340026a37000, 0x88314027c3500034, 0x2060321330016c73, 0x1015ba42018c2130, 0xb430303b4304010, 0xa340006e3400163f, 0x5401d42030336204, 0xd620500d620301, 0x8a3400163f300378, 0x25001c52600163e5, 0x301b221703a52060, 0x1cda420259a60009, 0x320300bf20502dc2, 0x40013da5401a3206], fw [0xc0306001420301, 0x63e50017b3030163, 0xf4301bb34000cc36, 0x24635001462060, 0x32c360000d33003a, 0xe3300215330022c2, 0x502e12400128215, 0x1534001d920402, 0x74351032e3240088, 0x317010320701f620, 0x501f3225013b2260, 0x2a1203026b340039, 0xba6002b432401a72, 0x30363330002d214, 0x8e34002c920501, 0x63f40033620501bd, 0x304037224000e720, 0x30393240015a3040, 0xc0304032f207037, 0xa370026a350008b3, 0x4000992060111245, 0x26d30301c430403, 0x3620702ea206025e, 0x303010623501ce34, 0x104235028c2050, 0x1c9205039325003a, 0xda2101c523003b22, 0x5003633400218204], fw [0x17d224027c36003, 0x97204023a2170023, 0x2040110316017421, 0x50158303002c3050, 0x16d223008922503a, 0xd62100c220300bd3, 0x40039720601a1305, 0xdb206030620603, 0x233030099204036a, 0x33002bb350016ca5, 0x1016222402ef2040, 0x963600073204017, 0xe315025b2300163e, 0x4301bd30500a3206, 0x17020500c030701, 0xa3a0502562050191, 0x303026a360020020, 0x6025420503512040, 0x3353300190205031, 0x8b61009821501635, 0x401392030156204, 0x18a330020320701, 0xcda02005d61301ee, 0x20503b4360024ea4, 0x101a130401432150, 0x157304030620500a, 0x820300ae34001ed2, 0x6028f2050346303], fw [0x163e5401b921401, 0x6340501462030274, 0x3410152304020420, 0x301a3a0401392050, 0x333227004c37001b, 0x122501be20302c42, 0x3001d12040145360, 0x36b20500b1a0302, 0xe12500096304034b, 0x20303bb20601a521, 0x40110317013da010, 0x17d7500153204016, 0x3404019f22402832, 0x7001720403ada61, 0x2e533001a834000, 0x99203001535001bc, 0x30601b9204027220, 0x50226223027d2070, 0x24ea6103bb205015, 0x2305009771503a72, 0x6016cb31019b205, 0x13920402a834000, 0x20360002c370011f, 0x20600db204017520, 0x7031861302433060, 0x1c525002cf305009, 0x320500ae36001422, 0x2001822350249205], fw [0x1d920501a360603, 0xac20600df35001bc, 0x305017d360020b23, 0x4020923402bd2040, 0x2ec30402a230500e, 0x3340014821201442, 0x302df21702cf340, 0x149205037a30401, 0x55314008d22403ad, 0x22102eb24003ac20, 0x303ae34000613600, 0x5920500ae35003a, 0x12040176205007d2, 0x40023ca03017e316, 0x286330029b33001, 0x1f20500583600348, 0x21201e6214011a36, 0x2ea20401a3a030, 0x203205025620401d, 0xe214037225000422, 0x4031861501f8225, 0x12820500eea5003, 0x8f20602163040302, 0x250017724000cd20, 0x30251a5301a13060, 0x1253300163400028, 0x430200c534001e73, 0x50296205033c606], fw [0x33a35002ff20502, 0x44234019c34001cc, 0x2150178204010320, 0x403ad730011d2500, 0x152306002e270008, 0xb35002e321702f03, 0x5001b13700002205, 0x12730501e730401, 0x9e31702582400289, 0x203035630403a323, 0xa826002312450, 0x10c3500063b6102d, 0x5217013b225035c3, 0x6001bc30702e6225, 0x77b0101bb33003, 0x2f20401b2216011a, 0x3040077b0600a320, 0x400b722500976130, 0x69b6003a5207009, 0x1304005db50005a3, 0x40004220702dc205, 0x397203011f20402, 0xb7303023a214017e, 0x3170052303003db0, 0x3023d20401635000, 0x18237003a4204007, 0x9350021723501893, 0x40004a3240215231], fw [0x103206028d21503, 0x25305000320400c8, 0x324033e350022c20, 0x702ee20503542050, 0x2ea20501cdb4103a, 0xdb3102b820500fb3, 0x600111340027c235, 0x3b217032720602, 0x7a33000372070032, 0x30400db20500da20, 0x400cd20601782050, 0x1aa20500fd702000, 0x4a5001c524000ca2, 0x3002c30402bb340, 0x1e7307024eb5100, 0xe335001ba350024e, 0xa5100cd205005a36, 0x309207017d6240, 0x200205004c304017, 0x204018936003a72, 0x4026c3500014207, 0x2a835000ee25001, 0x973700304341038f, 0x20301e221601bc30, 0x40081b6001e73060, 0x2063200020340015, 0xbb5001aa20603453, 0x403b62030146205], fw [0x122216008b33003, 0xa72070318a6001ee, 0x2040189350033ca6, 0x4037223003b52040, 0x339a5302de204012, 0x2215017c20401d3b, 0x50038f20402c9206, 0xfda3100eeb6101, 0xa330033a340035c, 0x3500039204022920, 0x301db20501823400, 0x1d920601cdb51020, 0x5204021b31402193, 0x3016634001a6305, 0x7d250013737002, 0xef20301e22140054, 0x204021aa5001d2a5, 0x26a34000992050, 0x17a7200007240037, 0xf606029c21400232, 0x5022323000b1b01, 0x1a32030085b6000, 0x8a0402c923002bd, 0x20501f02060318a2, 0x4017520502b73050, 0x15ca010358204039, 0x6340036b20700b0b, 0x600163e30028e213], fw [0x117b0, 0x1018b35001b13400, 0xc5232038e225018, 0xb304034b20502423, 0x300229205024a204]]
def PTl7 : List ℕ := [fw [0x36703000570300, 0x2040040a700016, 0xa03003df14003fb6, 0x3d103000af120, 0xa4040018501003, 0xdf65000ae54003c6, 0x4000d604000a106, 0x11204003df0200, 0x1aa030021e400042, 0xa520021e61003630, 0x40016a0700301000, 0x42b400034a40002, 0x96060029b700026b, 0x600012a71003de12, 0x42650003df6000, 0x1d204001a2030000, 0xa600018f320009a2, 0x10009b71001cb700, 0xaf40000ae20000, 0x7f620038b5000074, 0x40019a600037b61, 0x4b720007e1400, 0x23a30001bb300027, 0x60400071050037a6, 0x100173500018f210, 0x4b60001ea70003, 0xf3030041706000af, 0x540018f31000a405], fw [0x37703000710000, 0x1b1000001a520026, 0xb030000a54000ae1, 0x2003d10200162070, 0x2cb300019b50001, 0x47030007f120039a, 0x30003f7040039a40, 0x1c7040012a7000, 0xf605001bb700018, 0xf500036307002220, 0x30004a7000185030, 0x377040038320000, 0x7400000a740000e1, 0x50026a710022604, 0x1a604003de1400, 0x18a400018e310006, 0xa520039a60002cb6, 0x7e620043b700, 0x3d501002d704000, 0x8b600003a300018e, 0x21001da04003d403, 0x31a600003b6000, 0x251000026a700018, 0xf300005a420031b5, 0x3630600281040, 0x3de430019b60003, 0x41000013106001ab, 0x70002ca300043a53], fw [0xaf500007e6400, 0xca70003d4060029, 0x60300181030012a5, 0x8b30001da710, 0x27a05003fa70000, 0xae65003110400011, 0xd2070021a61, 0xa400000ae6000, 0x406050003a530034, 0xb610002a040034b7, 0x2002cb40003d4010, 0x3a50003de52000, 0xd6050014b700032b, 0x7100263600007f13, 0x2cb20000960400, 0x2ca500042b500003, 0xb20003de630018f5, 0x40027a03003da600, 0x5a500018e20003, 0x4a50000af520006b, 0x4000276070036705, 0x18106000010000, 0x1da21002a704001a, 0x1000007e510002a5, 0x10036b030019a710, 0x2f1040016203003, 0x2b700007500000fa, 0x70018a600006b61], fw [0x3de05004020500, 0xaa530021f020006, 0xa600024604004060, 0x3001ea6000206060, 0xc100001d604002, 0x6b500025b50000af, 0x160018e300005b40, 0x17703000a73000, 0x1c7050022a03003c, 0x6050032b40000750, 0x60009a640007f630, 0xae14001bb50003, 0x9b610039a7000215, 0x40021f030000b50, 0x3d5050034a3000, 0x3bb200007a130002, 0xb700005b70000b71, 0x276030006a540, 0x18f430024100001, 0x8404001f70500267, 0x30027605003c606, 0x7f650014b6200, 0x18f63000ca500041, 0x705000af530014b7, 0x10005a5200406060, 0x38b60003de53001, 0x2b500004a54002cb, 0x70003bb60003de61], fw [0x39b300000a2100, 0x1b350003cb70001a, 0xb620007e43002cb5, 0x21104000ae620, 0x1b62003d500003, 0xdf12003cb710003a, 0x20002da700025a71, 0x24a210007f5400, 0x46030038b300007, 0x103002aa60001361, 0x7f610037a600, 0x291000023a70001, 0x7b600038340000fa, 0x4001e6050009603, 0x21f51002960400, 0x17100000cb30001a, 0x6030021e03000ca5, 0x20000604000f2070, 0x6b50000a501004, 0x2a40003d50300211, 0x60007e520036b05, 0x42a60000af1300, 0x8b200038a60003d, 0x4020008a200018f6, 0x100184030014a700, 0x19a610018e43001, 0x9b71003df03003f7, 0x300181050020204], fw [0x3bb300036b0400, 0x7a600037b70000a, 0xe64002c220003ca7, 0x4b7000261000, 0x3df13001ab60002, 0x5b60003de130020a, 0x40042b410018f41, 0x307030012a5400, 0x7102000a7200022, 0x603000a5060038b2, 0x1b750000a4030, 0x2100003d105004, 0x3a1000072130018e, 0x4000281060014a60, 0xae430043a2000, 0x2260500263400018, 0x296050008a7, 0x7e5400406040, 0x21f140026760001, 0x8e610003b50001ca, 0x700009605000da06, 0x21f10000af6400, 0xa1030023b700006, 0xa50000cb50000af1, 0x50043a700011a050, 0x21f640021e02004, 0x3b600011a0300075, 0x50042a500007403], fw [0x2d705003bb7000, 0x166070007e650038, 0xa7000421000043b5, 0x740600307040, 0xf2040008b40003, 0x4a620022606000da, 0x4000ae500032a61, 0x2ca600043b6100, 0x603002f1060004, 0xa600001b70001e60, 0x40038a200018f420, 0x21e500034a51002, 0x33200021b51002a3, 0x30009a700007405, 0x7e120036b0600, 0x42b61003de65001b, 0xb60000a1020012b7, 0x3bb400005a400, 0x7e630037a72001, 0x8f400008a40001d6, 0x30018e540000b60, 0x2ca40000662400, 0x166030005a410032, 0xa600018e600025a7, 0x16a6400281030, 0x43b400019100002, 0x14040011a700007e, 0x600021e140021105], fw [0x1b740000220400, 0x32b50003d605003d, 0xf32003df04002460, 0x5001aa240005a700, 0x3df420018506000, 0x41000000b71003ba, 0x300029b71000db71, 0x1da600034b5000, 0x18f620039b40000a, 0xe53000cb700043b1, 0x19a24000ae160, 0x39a51003c100000, 0xaf100038720000da, 0x30018a420041703, 0xaf30000750100, 0x3110600202030002, 0xb500017a64001db6, 0x2810500116040, 0x11205002f103001, 0x8f650011203001b3, 0x40002ab700016605, 0x367040034a7100, 0x422500040a04003b, 0xa20000a4060037b5, 0xae520036b070, 0x206050036100001, 0x8e63000d60600327, 0x30007e13000ae13], fw [0x18e320039b7000, 0x6b700022206003c, 0xa21000fa030004b6, 0x1000a50300237200, 0xa500021100003, 0x7a700008b700018f, 0x530007f52001f703, 0xa402001810200, 0x201000040b700026, 0xa72003d1000018f6, 0x40043b200034b600, 0x1ea210043a60003, 0xd5020005100001e2, 0x3002f1050037b60, 0xd206001f30400, 0x3fb03001da240026, 0x740002d3030018e5, 0x10009b700007f600, 0x21e510007503000, 0xd6070012b600034b, 0x7000246030018e50, 0x1ba640005b0300, 0x18f60001a6050007, 0xe200039a71000740, 0x20038b40003df430, 0xa5050023b40002, 0x1f60002ab7200311, 0x30006100002db60], fw [0x3d106000a10500, 0x37b620019a700025, 0xa64002ca200024a6, 0x4002ab03001d1000, 0x141000004604001, 0xb730001fb040007f, 0x530018101002da72, 0x1aa05000d20400, 0x7e530034a700021, 0x506000f100001922, 0x4002c620003e7100, 0x37b710018400001, 0xea030007101001a2, 0x5003d400000f607, 0x147050018e5300, 0x31a400014a61003f, 0x100003d504001c30, 0x3000af6200016400, 0x2db700002b60002, 0x1f65003de420017b, 0x70001b3300003a40, 0x18505000761300, 0x1660400311050020, 0xa03001eb700021f4, 0x26b4000184020, 0x271000041704000, 0x7f200021e64003de, 0x320025b300005b71], fw [0xe104003fb5000, 0x3df640003b700042, 0xa71000ae15001c10, 0x147040018e650, 0x3ba400018406002, 0xaa51002ca7000116, 0x50004b500042603, 0x30b50003ba6000, 0x1bb40001da700005, 0xb500023a50003d10, 0x4004010000206040, 0x21e600023b20002, 0x1f54002a703002aa, 0x70003bb500001a50, 0x21f610028a4000, 0x18f100043a510041, 0x10000184050018e4, 0x1000d20300181000, 0xaf630038740000, 0x6a71000ae63003e1, 0x60008a500018e62, 0x41b700042a5100, 0x7e610021f500000, 0xa70000ca400038b7, 0x3de03000ca600, 0x1e100002aa71002, 0x6a64003df15000cb, 0x61001cb03000cb40], fw [0xaf420019b7000, 0x8a300018502003d, 0xe02002db030039a5, 0x3e105001fb700, 0x184010002a70004, 0x2b60000960600016, 0x3000f6060038a50, 0x3df62001db7000, 0x3d4040002a600007, 0xf430011b70003de5, 0x4003d1010029a700, 0xa610022100000, 0x7e50000fa06002fa, 0x420007f320003a70, 0xda050001b5000, 0x39b500007f42000c, 0xb600001a700012b6, 0x10012b4000026030, 0x7f30000fa05002, 0xea530018e1000067, 0x300206030018504, 0x21e54001160300, 0x23a200030b700043, 0xa710012a60003df5, 0x40014b60000f2030, 0x2ab60003d405002, 0x1505003c6030022a, 0x60018e420000a04], fw [0x19b610004a7100, 0x16606000ab60003b, 0xa70000d1000018b5, 0x750400196240, 0xb700023a40003, 0xde620016a21003de, 0x40007e420025b40, 0x1eb600005a6100, 0x2d1000032a700019, 0xb30000a502002f10, 0x200214000042b720, 0x26b700021e65002, 0x14060007e320038a, 0x300003a600009100, 0x391000004a5100, 0x18f51001aa700007, 0xf50001e6030017b4, 0x7b500034a530, 0x3e730000af43000, 0x1b600025b7000214, 0x50005b600022607, 0x32a240011a6000, 0x31a4200363030005, 0x3030040a050040b7, 0x100075020034b400, 0xd707002d703000, 0xaf200037a71000af, 0x320003b400037100], fw [0x36305004020400, 0x1fb600017b500041, 0x627002aa500001b4, 0x18f20003df530, 0x18e64001f100000, 0x6a70003de60000a5, 0x11a040021500, 0x42a42003ba5100, 0x2aa62003ba500007, 0xf510016100000ca5, 0x1000f206001db610, 0x43a300023b30003, 0xaa530011100000ae, 0x40003de150007106, 0x42a70000af6000, 0x1aa040009a710024, 0x607000a504000f20, 0x50018f520002a500, 0x1a600018e52002, 0xab61000ae420023b, 0x50002ab500031102, 0x20607001a20400, 0x3df52000a1000008, 0xb5000181040007f4, 0x43a500039a530, 0xae32001aa60001, 0xc7030043a40000f6, 0x40001a400021501], fw [0x12a51002110100, 0xe1060004a50000a, 0xf140039b60000da0, 0x7002720500121000, 0x3df630030b60000, 0x5a6000367060034b, 0x310027606000ae30, 0xf6030008a6000, 0x3da530023b60000a, 0x1040024606003670, 0x70006b600011b600, 0x14a72003df05000, 0x7f14002a1000012b, 0x30003df610032b60, 0x7f10002720300, 0x1d605001c7060026, 0x303001f7040041a0, 0x30038a400007f640, 0x7e300031101003, 0xde640034b300023a, 0x60003fb70000d205, 0xaf650000b7200, 0xca7100012400003, 0xb300043b30003ca6, 0x40034a60000a1010, 0xd6030007104000, 0x7e40001850000321, 0x42b700002604], fw [0x3, 0x4a4200177500019b, 0x400006a51003d506]]
def PTl8 : List ℕ := [fw [0xe52000010400, 0xb500000f510000, 0x50200004010000e1, 0x5040000e420, 0xe650000406000, 0xf1000004050000e, 0x4100001000000e62, 0x101000040000, 0xe5300005050000, 0x4020000e320000f5, 0x300001020000f640, 0xe510000e50000, 0xf6000005060000f, 0x620000a420000f65, 0xe630000f4200, 0xf400000e540000, 0xe600000f410000e4, 0xe610, 0xf610000403000, 0xe4300001050000e, 0x300000f430000404, 0xf63000010300, 0xf540000e200000, 0x1060000a600000f5, 0x5030000a400, 0xe310000e21000, 0xf3000005010000f, 0x320000f210000f31], fw [0x5000000f, 0x200000e640000f52]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 4047 (Sgen 4047 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_12 : span (Z 4) 12 12 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem z_4 : span (Z 4) 24 0 = true := j_4_0_24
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
theorem h_5_168_11 : span (Z 5) 11 168 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_72_24 : span (Z 5) 24 72 = true := @span_join (Z 5) 12 72 12 h_5_72_12 h_5_84_12
theorem j_5_96_24 : span (Z 5) 24 96 = true := @span_join (Z 5) 12 96 12 h_5_96_12 h_5_108_12
theorem j_5_120_24 : span (Z 5) 24 120 = true := @span_join (Z 5) 12 120 12 h_5_120_12 h_5_132_12
theorem j_5_144_24 : span (Z 5) 24 144 = true := @span_join (Z 5) 12 144 12 h_5_144_12 h_5_156_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_35 : span (Z 5) 35 144 = true := @span_join (Z 5) 24 144 11 j_5_144_24 h_5_168_11
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_83 : span (Z 5) 83 96 = true := @span_join (Z 5) 48 96 35 j_5_96_48 j_5_144_35
theorem j_5_0_179 : span (Z 5) 179 0 = true := @span_join (Z 5) 96 0 83 j_5_0_96 j_5_96_83
theorem z_5 : span (Z 5) 179 0 = true := j_5_0_179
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
theorem h_6_960_10 : span (Z 6) 10 960 = true := by decide +kernel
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
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_202 : span (Z 6) 202 768 = true := @span_join (Z 6) 192 768 10 j_6_768_192 h_6_960_10
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_0_970 : span (Z 6) 970 0 = true := @span_join (Z 6) 768 0 202 j_6_0_768 j_6_768_202
theorem z_6 : span (Z 6) 970 0 = true := j_6_0_970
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
theorem h_7_960_5 : span (Z 7) 5 960 = true := by decide +kernel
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
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_197 : span (Z 7) 197 768 = true := @span_join (Z 7) 192 768 5 j_7_768_192 h_7_960_5
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_0_965 : span (Z 7) 965 0 = true := @span_join (Z 7) 768 0 197 j_7_0_768 j_7_768_197
theorem z_7 : span (Z 7) 965 0 = true := j_7_0_965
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
theorem h_8_60_8 : span (Z 8) 8 60 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_20 : span (Z 8) 20 48 = true := @span_join (Z 8) 12 48 8 h_8_48_12 h_8_60_8
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_0_68 : span (Z 8) 68 0 = true := @span_join (Z 8) 48 0 20 j_8_0_48 j_8_48_20
theorem z_8 : span (Z 8) 68 0 = true := j_8_0_68
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 4047 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (28 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_99610__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_99610__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919364442064395098248257208320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919364442064395098248257208320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_99610__k10.upper, PEqualNP.Outside.V_meta_99610__k10.lower⟩
