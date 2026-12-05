import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25048

open PEqualNP.UniformTemplate

def rules2_7 : List Rule :=
  [.eq 1 2, .and 1 2, .ex 1 3, .eq 1 3, .and 1 5, .ex 1 6]

def rules9_21 : List Rule :=
  [.E 1 2, .E 1 3, .not 4, .not 7, .eq 2 3, .not 13, .E 2 3, .not 15,
   .and 14 16, .and 9 10, .and 11 18, .and 12 19, .and 17 20]

def rulesHead : List Rule :=
  rules2_7 ++ [.not 1] ++ rules9_21

def rulesTail : List Rule :=
  [.ex 3 21, .ex 2 22, .not 23, .and 8 24, .or 1 25]

def T26 : List Rule :=
  Rule.prev 26 :: (rulesHead ++ rulesTail)

def noPrev (rs : List Rule) : Prop :=
  ∀ rl ∈ rs, ∀ i : Nat, rl ≠ Rule.prev i

def stepRule (n r m : Nat) (cur : List Nat) (rl : Rule) : List Nat :=
  cur ++ [evalRule n r m [] cur rl]

lemma evalRule_noPrev {n r m : Nat} {prv cur : List Nat} {rl : Rule}
    (h : ∀ i : Nat, rl ≠ Rule.prev i) :
    evalRule n r m prv cur rl = evalRule n r m [] cur rl := by
  cases rl with
  | prev i => exact (h i rfl).elim
  | E a b => rfl
  | eq a b => rfl
  | lt a b => rfl
  | and i k => rfl
  | or i k => rfl
  | ex a i => rfl
  | not i => rfl

lemma foldl_noPrev {n r m : Nat} {prv : List Nat} {rs : List Rule}
    (h : noPrev rs) (cur₀ : List Nat) :
    rs.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur₀ =
      rs.foldl (stepRule n r m) cur₀ := by
  induction rs generalizing cur₀ with
  | nil => rfl
  | cons rl rs ih =>
    simp only [List.foldl_cons]
    have hrl : ∀ i, rl ≠ Rule.prev i := h rl (List.mem_cons_self)
    have hrs : noPrev rs := fun r' hr' => h r' (List.mem_cons_of_mem _ hr')
    rw [evalRule_noPrev hrl]
    exact ih hrs (stepRule n r m cur₀ rl)

lemma foldl_stepRule_length (n r m : Nat) (rs : List Rule) (cur₀ : List Nat) :
    (rs.foldl (stepRule n r m) cur₀).length = cur₀.length + rs.length := by
  induction rs generalizing cur₀ with
  | nil => simp
  | cons rl rs ih =>
    simp only [List.foldl_cons, ih, stepRule, List.length_append, List.length_cons, List.length_nil]
    omega

lemma getRel_append_left {c : List Nat} {v i : Nat} (hi : 1 ≤ i) (hle : i ≤ c.length) :
    getRel (c ++ [v]) i = getRel c i := by
  simp only [getRel, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by omega)]

lemma getRel_append_last (c : List Nat) (v : Nat) :
    getRel (c ++ [v]) (c.length + 1) = v := by
  simp only [getRel, List.getD_eq_getElem?_getD, Nat.add_sub_cancel]
  rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
  simp

lemma getRel_foldl_preserve (n r m : Nat) (rs : List Rule) (cur₀ : List Nat)
    {i : Nat} (hi : 1 ≤ i) (hle : i ≤ cur₀.length) :
    getRel (rs.foldl (stepRule n r m) cur₀) i = getRel cur₀ i := by
  induction rs generalizing cur₀ with
  | nil => rfl
  | cons rl rs ih =>
    simp only [List.foldl_cons]
    have hlen : i ≤ (stepRule n r m cur₀ rl).length := by
      simp [stepRule]
      omega
    rw [ih _ hlen, stepRule, getRel_append_left hi hle]

def cur21 (n m x : Nat) : List Nat :=
  rulesHead.foldl (stepRule n 3 m) [x]

lemma cur21_length (n m x : Nat) : (cur21 n m x).length = 21 := by
  rw [cur21, foldl_stepRule_length]
  simp [rulesHead, rules2_7, rules9_21]

lemma getRel_cur21_one (n m x : Nat) : getRel (cur21 n m x) 1 = x := by
  unfold cur21
  rw [getRel_foldl_preserve _ _ _ _ [x] (by omega) (by simp)]
  simp [getRel]

lemma getRel_cur21_eight (n m x : Nat) :
    getRel (cur21 n m x) 8 = (2 ^ (n ^ 3) - 1) ^^^ x := by
  unfold cur21 rulesHead
  rw [List.foldl_append, List.foldl_append]
  set c7 := rules2_7.foldl (stepRule n 3 m) [x]
  have hc7_len : c7.length = 7 := by
    dsimp [c7]
    rw [foldl_stepRule_length]
    simp [rules2_7]
  have hc7_one : getRel c7 1 = x := by
    dsimp [c7]
    rw [getRel_foldl_preserve _ _ _ _ [x] (by omega) (by simp)]
    simp [getRel]
  have hc8_step : [Rule.not 1].foldl (stepRule n 3 m) c7 =
      c7 ++ [(2 ^ (n ^ 3) - 1) ^^^ x] := by
    simp [stepRule, evalRule, hc7_one]
  rw [hc8_step, getRel_foldl_preserve _ _ _ _ _ (by omega) (by simp [hc7_len])]
  have h8 : (8 : Nat) = c7.length + 1 := by omega
  rw [h8, getRel_append_last]

def step26 (n m x : Nat) : Nat :=
  let r21 := getRel (cur21 n m x) 21
  let r22 := maskOf (n ^ 3) fun t => (List.range n).any fun v => r21.testBit (setDig n t 3 v)
  let r23 := maskOf (n ^ 3) fun t => (List.range n).any fun v => r22.testBit (setDig n t 2 v)
  let r24 := (2 ^ (n ^ 3) - 1) ^^^ r23
  let r25 := ((2 ^ (n ^ 3) - 1) ^^^ x) &&& r24
  x ||| r25

lemma noPrev_T : noPrev (rulesHead ++ rulesTail) := by
  intro rl hrl i
  simp only [rulesHead, rules2_7, rules9_21, rulesTail, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hrl
  rcases hrl with (((rfl | rfl | rfl | rfl | rfl | rfl) | rfl) |
    (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)) |
    (rfl | rfl | rfl | rfl | rfl) <;> simp

lemma getRel_round_26 (n m : Nat) (prv : List Nat) :
    getRel (UniformTemplate.round n 3 m T26 prv) 26 = step26 n m (getRel prv 26) := by
  unfold UniformTemplate.round T26
  simp only [List.foldl_cons, List.nil_append]
  have hprev : evalRule n 3 m prv [] (Rule.prev 26) = getRel prv 26 := rfl
  rw [hprev, foldl_noPrev noPrev_T, List.foldl_append]
  change getRel (rulesTail.foldl (stepRule n 3 m) (cur21 n m (getRel prv 26))) 26 =
    step26 n m (getRel prv 26)
  set x := getRel prv 26
  set c21 := cur21 n m x
  have hlen21 : c21.length = 21 := cur21_length n m x
  have h1_21 : getRel c21 1 = x := getRel_cur21_one n m x
  have h8_21 : getRel c21 8 = (2 ^ (n ^ 3) - 1) ^^^ x := getRel_cur21_eight n m x
  unfold rulesTail step26
  simp only [List.foldl_cons, List.foldl_nil, stepRule, evalRule]
  set r21 := getRel c21 21
  set r22 := maskOf (n ^ 3) fun t => (List.range n).any fun v => r21.testBit (setDig n t 3 v)
  have h22 : getRel (c21 ++ [r22]) 22 = r22 := by
    rw [show (22 : Nat) = c21.length + 1 by omega, getRel_append_last]
  have h8_22 : getRel (c21 ++ [r22]) 8 = (2 ^ (n ^ 3) - 1) ^^^ x := by
    rw [getRel_append_left (by omega) (by omega), h8_21]
  have h1_22 : getRel (c21 ++ [r22]) 1 = x := by
    rw [getRel_append_left (by omega) (by omega), h1_21]
  rw [h22]
  set r23 := maskOf (n ^ 3) fun t => (List.range n).any fun v => r22.testBit (setDig n t 2 v)
  have h23 : getRel (c21 ++ [r22] ++ [r23]) 23 = r23 := by
    rw [show (23 : Nat) = (c21 ++ [r22]).length + 1 by simp [hlen21], getRel_append_last]
  have h8_23 : getRel (c21 ++ [r22] ++ [r23]) 8 = (2 ^ (n ^ 3) - 1) ^^^ x := by
    rw [getRel_append_left (by omega) (by simp [hlen21]), h8_22]
  have h1_23 : getRel (c21 ++ [r22] ++ [r23]) 1 = x := by
    rw [getRel_append_left (by omega) (by simp [hlen21]), h1_22]
  rw [h23]
  set r24 := (2 ^ (n ^ 3) - 1) ^^^ r23
  have h24 : getRel (c21 ++ [r22] ++ [r23] ++ [r24]) 24 = r24 := by
    rw [show (24 : Nat) = (c21 ++ [r22] ++ [r23]).length + 1 by simp [hlen21], getRel_append_last]
  have h8_24 : getRel (c21 ++ [r22] ++ [r23] ++ [r24]) 8 = (2 ^ (n ^ 3) - 1) ^^^ x := by
    rw [getRel_append_left (by omega) (by simp [hlen21]), h8_23]
  have h1_24 : getRel (c21 ++ [r22] ++ [r23] ++ [r24]) 1 = x := by
    rw [getRel_append_left (by omega) (by simp [hlen21]), h1_23]
  rw [h8_24, h24]
  set r25 := ((2 ^ (n ^ 3) - 1) ^^^ x) &&& r24
  have h25 : getRel (c21 ++ [r22] ++ [r23] ++ [r24] ++ [r25]) 25 = r25 := by
    rw [show (25 : Nat) = (c21 ++ [r22] ++ [r23] ++ [r24]).length + 1 by simp [hlen21],
      getRel_append_last]
  have h1_25 : getRel (c21 ++ [r22] ++ [r23] ++ [r24] ++ [r25]) 1 = x := by
    rw [getRel_append_left (by omega) (by simp [hlen21]), h1_24]
  rw [h1_25, h25]
  rw [show (26 : Nat) = (c21 ++ [r22] ++ [r23] ++ [r24] ++ [r25]).length + 1 by simp [hlen21],
    getRel_append_last]

lemma iter_succ_right (n r m : Nat) (rules : List Rule) (j : Nat) (s : List Nat) :
    iter n r m rules (j + 1) s = round n r m rules (iter n r m rules j s) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    change iter n r m rules (j + 1) (round n r m rules s) =
      round n r m rules (iter n r m rules j (round n r m rules s))
    exact ih (round n r m rules s)

lemma fold_mask_bit (p : Nat → Bool) (xs : List Nat) (acc t : Nat) :
    ((xs.foldl (fun acc i => if p i then acc ||| (1 <<< i) else acc) acc).testBit t = true)
      ↔ acc.testBit t = true ∨ (t ∈ xs ∧ p t = true) := by
  induction xs generalizing acc with
  | nil => simp
  | cons i xs ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    have hpow : (1 <<< i).testBit t = true ↔ t = i := by
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]
    by_cases hp : p i = true
    · simp only [hp, ite_true, Nat.testBit_or, Bool.or_eq_true, hpow]
      constructor
      · rintro ((h | rfl) | h)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inl rfl, hp⟩
        · exact Or.inr ⟨Or.inr h.1, h.2⟩
      · rintro (h | ⟨h | h, hpt⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨h, hpt⟩
    · simp only [hp]
      constructor
      · rintro (h | ⟨h, hpt⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr h, hpt⟩
      · rintro (h | ⟨h | hv, hpt⟩)
        · exact Or.inl h
        · subst t
          exact (hp hpt).elim
        · exact Or.inr ⟨hv, hpt⟩

lemma testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  rw [Bool.eq_iff_iff]
  simp only [maskOf, fold_mask_bit, Nat.zero_testBit, Bool.false_eq_true, false_or,
    List.mem_range, Bool.and_eq_true, decide_eq_true_eq]

lemma setDig_two_lt {n t v : Nat} (hn : 1 ≤ n) (ht : t < n ^ 3) (hv : v < n) :
    setDig n t 2 v < n ^ 3 := by
  have hn0 : 0 < n := by omega
  have h1 : dig n t 2 = (t / n) % n := by simp [dig]
  have hset : setDig n t 2 v = t - ((t / n) % n) * n + v * n := by simp [setDig, h1]
  rw [hset]
  have hdiv1 : t = t % n + n * (t / n) := by rw [Nat.add_comm, Nat.div_add_mod]
  have hdiv2 : t / n = (t / n) % n + n * ((t / n) / n) := by rw [Nat.add_comm, Nat.div_add_mod]
  have hr0 : t % n < n := Nat.mod_lt t hn0
  have hq1 : t / n < n ^ 2 := by
    rw [Nat.div_lt_iff_lt_mul hn0]
    calc t < n ^ 3 := ht
      _ = n ^ 2 * n := by ring
  have hq2 : (t / n) / n < n := by
    rw [Nat.div_lt_iff_lt_mul hn0]
    simpa [Nat.pow_two] using hq1
  have hr1 : (t / n) % n < n := Nat.mod_lt _ hn0
  have hdecomp : t = t % n + ((t / n) % n) * n + n ^ 2 * ((t / n) / n) := by
    calc t = t % n + n * (t / n) := hdiv1
      _ = t % n + n * ((t / n) % n + n * ((t / n) / n)) := by conv_lhs => rw [hdiv2]
      _ = t % n + ((t / n) % n) * n + n ^ 2 * ((t / n) / n) := by ring
  have heq : t - ((t / n) % n) * n + v * n = t % n + v * n + n ^ 2 * ((t / n) / n) := by
    omega
  rw [heq]
  have hbound1 : t % n + v * n < n ^ 2 := by
    calc t % n + v * n < n + v * n := Nat.add_lt_add_right hr0 _
      _ = (v + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
      _ = n ^ 2 := by ring
  calc t % n + v * n + n ^ 2 * ((t / n) / n)
      < n ^ 2 + n ^ 2 * ((t / n) / n) := Nat.add_lt_add_right hbound1 _
    _ = n ^ 2 * ((t / n) / n + 1) := by ring
    _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ (by omega)
    _ = n ^ 3 := by ring

lemma setDig_two_three_eq {n t v w : Nat} (hn : 1 ≤ n) (ht : t < n ^ 3) (hv : v < n) :
    setDig n (setDig n t 2 v) 3 w = dig n t 1 + n * v + n ^ 2 * w := by
  have hn0 : 0 < n := by omega
  have hdiv1 : t = t % n + n * (t / n) := by rw [Nat.add_comm, Nat.div_add_mod]
  have hdiv2 : t / n = (t / n) % n + n * ((t / n) / n) := by rw [Nat.add_comm, Nat.div_add_mod]
  have hr0 : t % n < n := Nat.mod_lt t hn0
  have hq1 : t / n < n ^ 2 := by
    rw [Nat.div_lt_iff_lt_mul hn0]
    calc t < n ^ 3 := ht
      _ = n ^ 2 * n := by ring
  have hq2 : (t / n) / n < n := by
    rw [Nat.div_lt_iff_lt_mul hn0]
    simpa [Nat.pow_two] using hq1
  have hdig1 : dig n t 1 = t % n := by simp [dig]
  have hs : setDig n t 2 v = t % n + n * v + n ^ 2 * ((t / n) / n) := by
    have h1 : dig n t 2 = (t / n) % n := by simp [dig]
    have hset : setDig n t 2 v = t - ((t / n) % n) * n + v * n := by simp [setDig, h1]
    rw [hset]
    have hdecomp : t = t % n + ((t / n) % n) * n + n ^ 2 * ((t / n) / n) := by
      calc t = t % n + n * (t / n) := hdiv1
        _ = t % n + n * ((t / n) % n + n * ((t / n) / n)) := by conv_lhs => rw [hdiv2]
        _ = t % n + ((t / n) % n) * n + n ^ 2 * ((t / n) / n) := by ring
    have hset' : t - ((t / n) % n) * n + v * n =
        (t % n + ((t / n) % n) * n + n ^ 2 * ((t / n) / n)) - ((t / n) % n) * n + v * n := by
      rw [← hdecomp]
    rw [hset', Nat.mul_comm v n]
    omega
  have hbound1 : t % n + n * v < n ^ 2 := by
    calc t % n + n * v < n + n * v := Nat.add_lt_add_right hr0 _
      _ = n * (v + 1) := by ring
      _ ≤ n * n := Nat.mul_le_mul_left n (by omega)
      _ = n ^ 2 := by ring
  have hn2pos : 0 < n ^ 2 := Nat.pow_pos hn0
  have hs_div : setDig n t 2 v / n ^ 2 = (t / n) / n := by
    rw [hs, Nat.add_mul_div_left _ _ hn2pos, Nat.div_eq_of_lt hbound1, Nat.zero_add]
  have hdig3 : dig n (setDig n t 2 v) 3 = (t / n) / n := by
    simp only [dig, show (3 - 1 : Nat) = 2 by decide]
    rw [hs_div, Nat.mod_eq_of_lt hq2]
  change setDig n t 2 v - dig n (setDig n t 2 v) 3 * n ^ 2 + w * n ^ 2 =
    dig n t 1 + n * v + n ^ 2 * w
  rw [hdig3, hs, hdig1, Nat.mul_comm ((t / n) / n) (n ^ 2), Nat.mul_comm w (n ^ 2)]
  omega

lemma step26_upper {n m x t : Nat} (hx : ∀ u, n ^ 3 ≤ u → x.testBit u = false)
    (ht : n ^ 3 ≤ t) : (step26 n m x).testBit t = false := by
  unfold step26
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    testBit_maskOf]
  have hlt : decide (t < n ^ 3) = false := decide_eq_false (by omega)
  simp [hlt, hx t ht]

lemma step26_dep1 {n m x t₁ t₂ : Nat} (hn : 1 ≤ n) (ht₁ : t₁ < n ^ 3) (ht₂ : t₂ < n ^ 3)
    (hd : dig n t₁ 1 = dig n t₂ 1)
    (hx : ∀ u₁ u₂, u₁ < n ^ 3 → u₂ < n ^ 3 → dig n u₁ 1 = dig n u₂ 1 →
      x.testBit u₁ = x.testBit u₂) :
    (step26 n m x).testBit t₁ = (step26 n m x).testBit t₂ := by
  unfold step26
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  have hx_eq : x.testBit t₁ = x.testBit t₂ := hx t₁ t₂ ht₁ ht₂ hd
  have hlt₁ : decide (t₁ < n ^ 3) = true := decide_eq_true ht₁
  have hlt₂ : decide (t₂ < n ^ 3) = true := decide_eq_true ht₂
  have hr23_eq :
      (maskOf (n ^ 3) fun t => (List.range n).any fun v =>
        (maskOf (n ^ 3) fun t => (List.range n).any fun w =>
          (getRel (cur21 n m x) 21).testBit (setDig n t 3 w)).testBit (setDig n t 2 v)).testBit t₁ =
      (maskOf (n ^ 3) fun t => (List.range n).any fun v =>
        (maskOf (n ^ 3) fun t => (List.range n).any fun w =>
          (getRel (cur21 n m x) 21).testBit (setDig n t 3 w)).testBit (setDig n t 2 v)).testBit t₂ := by
    rw [Bool.eq_iff_iff]
    simp only [testBit_maskOf, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨_, v, hv, _, w, hw, hbit⟩
      refine ⟨ht₂, v, hv, setDig_two_lt hn ht₂ hv, w, hw, ?_⟩
      rwa [setDig_two_three_eq hn ht₂ hv, ← hd, ← setDig_two_three_eq hn ht₁ hv]
    · rintro ⟨_, v, hv, _, w, hw, hbit⟩
      refine ⟨ht₁, v, hv, setDig_two_lt hn ht₁ hv, w, hw, ?_⟩
      rwa [setDig_two_three_eq hn ht₁ hv, hd, ← setDig_two_three_eq hn ht₂ hv]
  simp only [hx_eq, hlt₁, hlt₂, hr23_eq]

lemma dig_one_of_lt {n x : Nat} (hx : x < n) : dig n x 1 = x := by
  simp [dig, Nat.mod_eq_of_lt hx]

lemma lt_cube_of_lt {n x : Nat} (_hn : 1 ≤ n) (hx : x < n) : x < n ^ 3 := by
  have : n ≤ n ^ 3 := Nat.le_self_pow (by decide) n
  omega

end PEqualNP.Outside.L_lib_25048

theorem PEqualNP.Outside.L_lib_25048 : (
  ∀ n m k : ℕ, 1 ≤ n →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 26, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 1 3, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.and 1 5, PEqualNP.UniformTemplate.Rule.ex 1 6, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.not 13, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 14 16, PEqualNP.UniformTemplate.Rule.and 9 10, PEqualNP.UniformTemplate.Rule.and 11 18, PEqualNP.UniformTemplate.Rule.and 12 19, PEqualNP.UniformTemplate.Rule.and 17 20, PEqualNP.UniformTemplate.Rule.ex 3 21, PEqualNP.UniformTemplate.Rule.ex 2 22, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.and 8 24, PEqualNP.UniformTemplate.Rule.or 1 25]
    let w : ℕ → ℕ := fun j => PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 3 m T j (T.map fun _ => 0)) 26
    (∀ t : ℕ, Nat.testBit (w k) t = true → Nat.testBit (w (k + 1)) t = true) ∧
    (n ≤ k → w k = w n)
  ) := by
  intro n m k hn
  dsimp only
  set T := PEqualNP.Outside.L_lib_25048.T26
  set w : ℕ → ℕ := fun j => PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 3 m T j (T.map fun _ => 0)) 26
  have hw0 : w 0 = 0 := by
    simp [w, T, PEqualNP.Outside.L_lib_25048.T26, PEqualNP.UniformTemplate.iter,
      PEqualNP.UniformTemplate.getRel]
  have hw_succ : ∀ j : ℕ, w (j + 1) = PEqualNP.Outside.L_lib_25048.step26 n m (w j) := by
    intro j
    dsimp [w]
    rw [PEqualNP.Outside.L_lib_25048.iter_succ_right, PEqualNP.Outside.L_lib_25048.getRel_round_26]
  have hw_mono : ∀ j t : ℕ, (w j).testBit t = true → (w (j + 1)).testBit t = true := by
    intro j t ht
    rw [hw_succ j, PEqualNP.Outside.L_lib_25048.step26]
    simp [Nat.testBit_or, ht]
  have hw_upper : ∀ j t : ℕ, n ^ 3 ≤ t → (w j).testBit t = false := by
    intro j
    induction j with
    | zero =>
      intro t _
      simp [hw0]
    | succ j ih =>
      intro t ht
      rw [hw_succ j]
      exact PEqualNP.Outside.L_lib_25048.step26_upper ih ht
  have hw_dep1 : ∀ j t₁ t₂ : ℕ, t₁ < n ^ 3 → t₂ < n ^ 3 →
      PEqualNP.UniformTemplate.dig n t₁ 1 = PEqualNP.UniformTemplate.dig n t₂ 1 →
      (w j).testBit t₁ = (w j).testBit t₂ := by
    intro j
    induction j with
    | zero =>
      intro t₁ t₂ _ _ _
      simp [hw0]
    | succ j ih =>
      intro t₁ t₂ ht₁ ht₂ hd
      rw [hw_succ j]
      exact PEqualNP.Outside.L_lib_25048.step26_dep1 hn ht₁ ht₂ hd ih
  have hw_eq_of_A : ∀ j₁ j₂ : ℕ,
      (∀ x : ℕ, x < n → (w j₁).testBit x = (w j₂).testBit x) → w j₁ = w j₂ := by
    intro j₁ j₂ hA
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases ht : t < n ^ 3
    · have hdig_lt : PEqualNP.UniformTemplate.dig n t 1 < n := by
        simp only [PEqualNP.UniformTemplate.dig]
        exact Nat.mod_lt _ (by omega)
      have hdig_cube : PEqualNP.UniformTemplate.dig n t 1 < n ^ 3 :=
        PEqualNP.Outside.L_lib_25048.lt_cube_of_lt hn hdig_lt
      have hdig_eq : PEqualNP.UniformTemplate.dig n t 1 =
          PEqualNP.UniformTemplate.dig n (PEqualNP.UniformTemplate.dig n t 1) 1 := by
        rw [PEqualNP.Outside.L_lib_25048.dig_one_of_lt hdig_lt]
      rw [hw_dep1 j₁ t _ ht hdig_cube hdig_eq, hw_dep1 j₂ t _ ht hdig_cube hdig_eq]
      exact hA _ hdig_lt
    · have hge : n ^ 3 ≤ t := by omega
      rw [hw_upper j₁ t hge, hw_upper j₂ t hge]
  have hw_const : ∀ j : ℕ, w (j + 1) = w j → ∀ d : ℕ, w (j + d) = w j := by
    intro j hj d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← Nat.add_assoc, hw_succ (j + d), ih, ← hw_succ j, hj]
  have hw_stab : w (n + 1) = w n := by
    let A : ℕ → Finset ℕ := fun j => (Finset.range n).filter (fun x => (w j).testBit x)
    have hA_sub : ∀ j : ℕ, A j ⊆ A (j + 1) := by
      intro j x hx
      simp only [A, Finset.mem_filter, Finset.mem_range] at hx ⊢
      exact ⟨hx.1, hw_mono j x hx.2⟩
    by_cases hex : ∃ i < n, w (i + 1) = w i
    · rcases hex with ⟨i, hi, heq⟩
      have h1 : w n = w i := by
        have h := hw_const i heq (n - i)
        rwa [Nat.add_sub_cancel' (by omega)] at h
      have h2 : w (n + 1) = w i := by
        have h := hw_const i heq (n + 1 - i)
        rwa [Nat.add_sub_cancel' (by omega)] at h
      rw [h2, h1]
    · have hstrict : ∀ i < n, A i ⊂ A (i + 1) := by
        intro i hi
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hA_sub i, ?_⟩
        intro heqA
        apply hex
        refine ⟨i, hi, ?_⟩
        apply hw_eq_of_A (i + 1) i
        intro x hx
        have hmem : x ∈ A (i + 1) ↔ x ∈ A i := by rw [heqA]
        simp only [A, Finset.mem_filter, Finset.mem_range, hx, true_and] at hmem
        exact Bool.eq_iff_iff.mpr hmem
      have hcard : ∀ i ≤ n, i ≤ (A i).card := by
        intro i
        induction i with
        | zero => intro _; omega
        | succ i ih =>
          intro hi
          have hi' : i < n := by omega
          have hlt := Finset.card_lt_card (hstrict i hi')
          have ih' := ih (by omega)
          omega
      have hAn_ge : n ≤ (A n).card := hcard n (le_refl n)
      have hAn_sub : A n ⊆ Finset.range n := Finset.filter_subset _ _
      have hAn_eq : A n = Finset.range n :=
        Finset.eq_of_subset_of_card_le hAn_sub (by simpa [Finset.card_range] using hAn_ge)
      have hAn1_sub : A (n + 1) ⊆ Finset.range n := Finset.filter_subset _ _
      have hAn1_eq : A (n + 1) = Finset.range n :=
        Finset.Subset.antisymm hAn1_sub (hAn_eq ▸ hA_sub n)
      apply hw_eq_of_A (n + 1) n
      intro x hx
      have hmem : x ∈ A (n + 1) ↔ x ∈ A n := by rw [hAn1_eq, hAn_eq]
      simp only [A, Finset.mem_filter, Finset.mem_range, hx, true_and] at hmem
      exact Bool.eq_iff_iff.mpr hmem
  refine ⟨hw_mono k, ?_⟩
  intro hk
  have h := hw_const n hw_stab (k - n)
  rwa [Nat.add_sub_cancel' hk] at h
