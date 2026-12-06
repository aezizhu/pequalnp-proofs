import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26044 : (
  ∀ (Cl : List (List ℕ)) (c k : ℕ),
    let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
    let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
    let varsL : List (List ℕ) → Finset ℕ → Finset ℕ := fun F S =>
      S.biUnion (fun c => (Finset.range ((F.getD c []).length)).image (fun p => (F.getD c []).getD p 0 / 2))
    let lev : List (List ℕ) → ℕ → Prop := fun F k =>
      ∀ X : Finset ℕ, X ⊆ Finset.range F.length → X.card ≤ (varsL F X).card + k
    c < Cl.length →
    lev Cl k →
    ((lev (Cl ++ [Cl.getD c []]) (k + 1)) ∧
     ((lev (Cl ++ [Cl.getD c []]) k) ↔
      (¬ ∃ S : Finset ℕ, S ⊆ Finset.range Cl.length ∧ c ∈ S ∧ S.card = (varsL Cl S).card + k)) ∧
     ((bad Cl) ↔ (bad (Cl ++ [Cl.getD c []]))))
  ) := by
  intro Cl c k naeL bad varsL lev hc hlev
  set Cl' := Cl ++ [Cl.getD c []]
  have hlen : Cl'.length = Cl.length + 1 := by simp [Cl']
  have hget_lt : ∀ i, i < Cl.length → Cl'.getD i [] = Cl.getD i [] := by
    intro i hi
    simp [Cl', List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  have hget_eq : Cl'.getD Cl.length [] = Cl.getD c [] := by
    simp [Cl', List.getD_eq_getElem?_getD]
  have hvars_sub : ∀ S : Finset ℕ, S ⊆ Finset.range Cl.length → varsL Cl' S = varsL Cl S := by
    intro S hS
    apply Finset.biUnion_congr rfl
    intro i hi
    rw [hget_lt i (Finset.mem_range.mp (hS hi))]
  have hvars_ins : ∀ S : Finset ℕ, S ⊆ Finset.range Cl.length →
      varsL Cl' (insert Cl.length S) = varsL Cl (insert c S) := by
    intro S hS
    simp only [varsL, Finset.biUnion_insert, hget_eq]
    congr 1
    exact hvars_sub S hS
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    rw [hlen] at hX
    by_cases hm : Cl.length ∈ X
    · set X0 := X.erase Cl.length
      have hX0 : X0 ⊆ Finset.range Cl.length := by
        intro i hi
        have := hX (Finset.mem_of_mem_erase hi)
        simp only [Finset.mem_range] at this ⊢
        have hne := Finset.ne_of_mem_erase hi
        omega
      have hXeq : X = insert Cl.length X0 := (Finset.insert_erase hm).symm
      rw [hXeq, hvars_ins X0 hX0]
      have hS : insert c X0 ⊆ Finset.range Cl.length :=
        Finset.insert_subset_iff.mpr ⟨Finset.mem_range.mpr hc, hX0⟩
      have h1 := hlev (insert c X0) hS
      have hcard : (insert Cl.length X0).card ≤ (insert c X0).card + 1 := by
        have h1' : (insert Cl.length X0).card ≤ X0.card + 1 := Finset.card_insert_le _ _
        have h2' : X0.card ≤ (insert c X0).card := Finset.card_le_card (Finset.subset_insert _ _)
        omega
      omega
    · have hX0 : X ⊆ Finset.range Cl.length := by
        intro i hi
        have := hX hi
        simp only [Finset.mem_range] at this ⊢
        have hne : i ≠ Cl.length := fun h => hm (h ▸ hi)
        omega
      rw [hvars_sub X hX0]
      exact (hlev X hX0).trans (Nat.le_add_right _ 1)
  · constructor
    · intro hlev' ⟨S, hS, hcS, hcard⟩
      have hmS : Cl.length ∉ S := fun h => absurd (Finset.mem_range.mp (hS h)) (Nat.lt_irrefl _)
      have hX : insert Cl.length S ⊆ Finset.range Cl'.length := by
        rw [hlen]
        exact Finset.insert_subset_iff.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),
          hS.trans (Finset.range_mono (Nat.le_succ _))⟩
      have h1 := hlev' (insert Cl.length S) hX
      rw [Finset.card_insert_of_notMem hmS, hvars_ins S hS, Finset.insert_eq_of_mem hcS] at h1
      omega
    · intro hno X hX
      rw [hlen] at hX
      by_cases hm : Cl.length ∈ X
      · set X0 := X.erase Cl.length
        have hX0 : X0 ⊆ Finset.range Cl.length := by
          intro i hi
          have := hX (Finset.mem_of_mem_erase hi)
          simp only [Finset.mem_range] at this ⊢
          have hne := Finset.ne_of_mem_erase hi
          omega
        have hXeq : X = insert Cl.length X0 := (Finset.insert_erase hm).symm
        rw [hXeq, hvars_ins X0 hX0]
        by_cases hcX0 : c ∈ X0
        · rw [Finset.insert_eq_of_mem hcX0]
          have h1 := hlev X0 hX0
          have hne : X0.card ≠ (varsL Cl X0).card + k := fun heq => hno ⟨X0, hX0, hcX0, heq⟩
          have hmX0 : Cl.length ∉ X0 := Finset.notMem_erase _ _
          rw [Finset.card_insert_of_notMem hmX0]
          omega
        · have hS : insert c X0 ⊆ Finset.range Cl.length :=
            Finset.insert_subset_iff.mpr ⟨Finset.mem_range.mpr hc, hX0⟩
          have h1 := hlev (insert c X0) hS
          have hmX0 : Cl.length ∉ X0 := Finset.notMem_erase _ _
          rw [Finset.card_insert_of_notMem hmX0]
          rw [Finset.card_insert_of_notMem hcX0] at h1
          exact h1
      · have hX0 : X ⊆ Finset.range Cl.length := by
          intro i hi
          have := hX hi
          simp only [Finset.mem_range] at this ⊢
          have hne : i ≠ Cl.length := fun h => hm (h ▸ hi)
          omega
        rw [hvars_sub X hX0]
        exact hlev X hX0
  · constructor
    · intro hbad ⟨A, hA⟩
      apply hbad
      refine ⟨A, fun i hi => ?_⟩
      have hAi := hA i (by rw [hlen]; omega)
      simpa only [naeL, hget_lt i hi] using hAi
    · intro hbad' ⟨A, hA⟩
      apply hbad'
      refine ⟨A, fun i hi => ?_⟩
      rw [hlen] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · simpa only [naeL, hget_lt i hi] using hA i hi
      · simpa only [naeL, hget_eq] using hA c hc
