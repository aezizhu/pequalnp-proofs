import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25041

def conn (n m x y : ℕ) : Prop :=
  ∀ S : ℕ → Bool, S x = true →
    (∀ u v : ℕ, u < n → v < n → S u = true → u ≠ v →
      PEqualNP.UniformTemplate.adj m u v = false → S v = true) → S y = true

def rep (n m x : ℕ) : Prop :=
  ∀ u : ℕ, u < x → ¬ conn n m u x

def he (n m x : ℕ) : Prop :=
  ∃ u v : ℕ, u < n ∧ v < n ∧ conn n m x u ∧ conn n m x v ∧
    PEqualNP.UniformTemplate.adj m u v = true

lemma adj_symm (m u v : ℕ) :
    PEqualNP.UniformTemplate.adj m u v = PEqualNP.UniformTemplate.adj m v u := by
  simp only [PEqualNP.UniformTemplate.adj, PEqualNP.UniformTemplate.pairIdx]
  rw [Nat.min_comm u v, Nat.max_comm u v]
  by_cases huv : u = v
  · subst huv; rfl
  · have h1 : (u != v) = true := bne_iff_ne.mpr huv
    have h2 : (v != u) = true := bne_iff_ne.mpr (Ne.symm huv)
    rw [h1, h2]

lemma conn_refl (n m x : ℕ) : conn n m x x :=
  fun _ hS _ => hS

lemma conn_trans {n m x y z : ℕ} (hxy : conn n m x y) (hyz : conn n m y z) :
    conn n m x z :=
  fun S hx hcl => hyz S (hxy S hx hcl) hcl

lemma conn_step {n m u v : ℕ} (hu : u < n) (hv : v < n) (hne : u ≠ v)
    (hadj : PEqualNP.UniformTemplate.adj m u v = false) : conn n m u v :=
  fun _ hSu hcl => hcl u v hu hv hSu hne hadj

lemma conn_symm {n m x y : ℕ} (hxy : conn n m x y) : conn n m y x := by
  classical
  let S : ℕ → Bool := fun u => decide (conn n m u x)
  have hSx : S x = true := decide_eq_true (conn_refl n m x)
  have hcl : ∀ u v : ℕ, u < n → v < n → S u = true → u ≠ v →
      PEqualNP.UniformTemplate.adj m u v = false → S v = true := by
    intro u v hu hv hSu hne hadj
    have hux : conn n m u x := of_decide_eq_true hSu
    apply decide_eq_true
    have hvu : conn n m v u := by
      rw [adj_symm] at hadj
      exact conn_step hv hu (Ne.symm hne) hadj
    exact conn_trans hvu hux
  exact of_decide_eq_true (hxy S hSx hcl)

lemma adj_of_not_conn {n m x y u v : ℕ} (hu : u < n) (hv : v < n)
    (hxy : ¬ conn n m x y) (hxu : conn n m x u) (hyv : conn n m y v) :
    PEqualNP.UniformTemplate.adj m u v = true := by
  cases hadj : PEqualNP.UniformTemplate.adj m u v
  · exfalso
    apply hxy
    have huv : u ≠ v := by
      intro heq
      subst heq
      exact hxy (conn_trans hxu (conn_symm hyv))
    have hcon : conn n m u v := conn_step hu hv huv hadj
    exact conn_trans (conn_trans hxu hcon) (conn_symm hyv)
  · rfl

lemma threeCol_extract {n m : ℕ} (h : PEqualNP.UniformTemplate.threeCol n m = true) :
    ∃ col : ℕ → Fin 3, ∀ u v : ℕ, u < n → v < n →
      PEqualNP.UniformTemplate.adj m u v = true → col u ≠ col v := by
  simp only [PEqualNP.UniformTemplate.threeCol, List.any_eq_true, List.mem_range,
    List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_eq_eq_false_or_eq_false,
    beq_eq_false_iff_ne, ne_eq] at h
  rcases h with ⟨c, _, hc⟩
  refine ⟨fun u => ⟨PEqualNP.UniformTemplate.dig 3 c (u + 1),
    Nat.mod_lt _ (by decide)⟩, ?_⟩
  intro u v hu hv hadj heq
  have h1 := hc u hu v hv
  rw [hadj] at h1
  rcases h1 with hfalse | hne
  · cases hfalse
  · exact hne (congrArg Fin.val heq)

noncomputable def colourSet (n m : ℕ) (col : ℕ → Fin 3) (x : ℕ) : Finset (Fin 3) := by
  classical
  exact Finset.univ.filter fun c => ∃ u : ℕ, u < n ∧ conn n m x u ∧ col u = c

lemma mem_colourSet_iff {n m : ℕ} {col : ℕ → Fin 3} {x : ℕ} {c : Fin 3} :
    c ∈ colourSet n m col x ↔ ∃ u : ℕ, u < n ∧ conn n m x u ∧ col u = c := by
  classical
  simp [colourSet]

lemma colourSet_eq_of_conn {n m : ℕ} {col : ℕ → Fin 3} {x y : ℕ}
    (hxy : conn n m x y) : colourSet n m col x = colourSet n m col y := by
  ext c
  simp only [mem_colourSet_iff]
  constructor
  · rintro ⟨u, hu, hxu, hcu⟩
    exact ⟨u, hu, conn_trans (conn_symm hxy) hxu, hcu⟩
  · rintro ⟨u, hu, hyu, hcu⟩
    exact ⟨u, hu, conn_trans hxy hyu, hcu⟩

lemma colourSet_nonempty {n m : ℕ} {col : ℕ → Fin 3} {x : ℕ} (hx : x < n) :
    (colourSet n m col x).Nonempty :=
  ⟨col x, mem_colourSet_iff.mpr ⟨x, hx, conn_refl n m x, rfl⟩⟩

lemma colourSet_card_ge_two_of_he {n m : ℕ} {col : ℕ → Fin 3}
    (hcol : ∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → col u ≠ col v)
    {x : ℕ} (hx : he n m x) : 2 ≤ (colourSet n m col x).card := by
  rcases hx with ⟨u, v, hu, hv, hxu, hxv, hadj⟩
  have hmemu : col u ∈ colourSet n m col x := mem_colourSet_iff.mpr ⟨u, hu, hxu, rfl⟩
  have hmemv : col v ∈ colourSet n m col x := mem_colourSet_iff.mpr ⟨v, hv, hxv, rfl⟩
  have hne : col u ≠ col v := hcol u v hu hv hadj
  have hsub : {col u, col v} ⊆ colourSet n m col x := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> assumption
  have hcard : ({col u, col v} : Finset (Fin 3)).card = 2 := Finset.card_pair hne
  calc
    2 = ({col u, col v} : Finset (Fin 3)).card := hcard.symm
    _ ≤ (colourSet n m col x).card := Finset.card_le_card hsub

lemma colourSet_disjoint {n m : ℕ} {col : ℕ → Fin 3}
    (hcol : ∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → col u ≠ col v)
    {x y : ℕ} (hxy : ¬ conn n m x y) :
    Disjoint (colourSet n m col x) (colourSet n m col y) := by
  rw [Finset.disjoint_left]
  intro c hcx hcy
  rcases mem_colourSet_iff.mp hcx with ⟨u, hu, hxu, rfl⟩
  rcases mem_colourSet_iff.mp hcy with ⟨v, hv, hyv, hcv⟩
  have hadj : PEqualNP.UniformTemplate.adj m u v = true :=
    adj_of_not_conn hu hv hxy hxu hyv
  exact hcol u v hu hv hadj hcv.symm

lemma card_le_three (S : Finset (Fin 3)) : S.card ≤ 3 := by
  calc
    S.card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_univ S
    _ = 3 := by decide

lemma not_four_disjoint (A B C D : Finset (Fin 3))
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (hD : D.Nonempty) : False := by
  have h1 : A.card ≥ 1 := Finset.Nonempty.card_pos hA
  have h2 : B.card ≥ 1 := Finset.Nonempty.card_pos hB
  have h3 : C.card ≥ 1 := Finset.Nonempty.card_pos hC
  have h4 : D.card ≥ 1 := Finset.Nonempty.card_pos hD
  have hAB_disj_C : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have hABC_disj_D : Disjoint (A ∪ B ∪ C) D :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hAD, hBD⟩, hCD⟩
  have hsum : (A ∪ B ∪ C ∪ D).card = A.card + B.card + C.card + D.card := by
    rw [Finset.card_union_of_disjoint hABC_disj_D,
        Finset.card_union_of_disjoint hAB_disj_C,
        Finset.card_union_of_disjoint hAB]
  have hle : (A ∪ B ∪ C ∪ D).card ≤ 3 := card_le_three _
  omega

lemma not_three_disjoint_with_two (A B C : Finset (Fin 3))
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hA : 1 ≤ A.card) (hB : 1 ≤ B.card) (hC : 2 ≤ C.card) : False := by
  have hAB_disj_C : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have hsum : (A ∪ B ∪ C).card = A.card + B.card + C.card := by
    rw [Finset.card_union_of_disjoint hAB_disj_C,
        Finset.card_union_of_disjoint hAB]
  have hle : (A ∪ B ∪ C).card ≤ 3 := card_le_three _
  omega

lemma not_two_disjoint_with_two (A B : Finset (Fin 3))
    (hAB : Disjoint A B) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) : False := by
  have hsum : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hAB
  have hle : (A ∪ B).card ≤ 3 := card_le_three _
  omega

lemma colourSet_card_le_two {n m : ℕ} {col : ℕ → Fin 3}
    (hcol : ∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → col u ≠ col v)
    {x₀ y₀ u : ℕ} (hx₀ : x₀ < n) (hy₀ : y₀ < n) (hxy₀ : ¬ conn n m x₀ y₀) :
    (colourSet n m col u).card ≤ 2 := by
  classical
  by_cases hux : conn n m u x₀
  · have huy : ¬ conn n m u y₀ := fun huy => hxy₀ (conn_trans (conn_symm hux) huy)
    have hdisj : Disjoint (colourSet n m col u) (colourSet n m col y₀) :=
      colourSet_disjoint hcol huy
    have hsum : (colourSet n m col u ∪ colourSet n m col y₀).card =
        (colourSet n m col u).card + (colourSet n m col y₀).card :=
      Finset.card_union_of_disjoint hdisj
    have hle : (colourSet n m col u ∪ colourSet n m col y₀).card ≤ 3 := card_le_three _
    have hpos : 1 ≤ (colourSet n m col y₀).card :=
      Finset.Nonempty.card_pos (colourSet_nonempty hy₀)
    omega
  · have hdisj : Disjoint (colourSet n m col u) (colourSet n m col x₀) :=
      colourSet_disjoint hcol hux
    have hsum : (colourSet n m col u ∪ colourSet n m col x₀).card =
        (colourSet n m col u).card + (colourSet n m col x₀).card :=
      Finset.card_union_of_disjoint hdisj
    have hle : (colourSet n m col u ∪ colourSet n m col x₀).card ≤ 3 := card_le_three _
    have hpos : 1 ≤ (colourSet n m col x₀).card :=
      Finset.Nonempty.card_pos (colourSet_nonempty hx₀)
    omega

end PEqualNP.Outside.L_lib_25041

theorem PEqualNP.Outside.L_lib_25041 : (
  ∀ n m : ℕ, 1 ≤ n →
    let conn : ℕ → ℕ → Prop := fun x y => ∀ S : ℕ → Bool, S x = true →
      (∀ u v : ℕ, u < n → v < n → S u = true → u ≠ v → PEqualNP.UniformTemplate.adj m u v = false → S v = true) → S y = true
    let rep : ℕ → Prop := fun x => ∀ u : ℕ, u < x → ¬ conn u x
    let he : ℕ → Prop := fun x => ∃ u v : ℕ, u < n ∧ v < n ∧ conn x u ∧ conn x v ∧ PEqualNP.UniformTemplate.adj m u v = true
    (∃ x y : ℕ, x < n ∧ y < n ∧ ¬ conn x y) →
    PEqualNP.UniformTemplate.threeCol n m = true →
    (∃ c : ℕ → Bool, ∀ u v : ℕ, u < n → v < n → conn u v → PEqualNP.UniformTemplate.adj m u v = true → c u ≠ c v) ∧
    ¬ (∃ a b d e : ℕ, e < d ∧ d < b ∧ b < a ∧ a < n ∧ rep a ∧ rep b ∧ rep d ∧ rep e) ∧
    ¬ (∃ a b d e : ℕ, d < b ∧ b < a ∧ a < n ∧ e < n ∧ rep a ∧ rep b ∧ rep d ∧ rep e ∧ he e) ∧
    ¬ (∃ a b : ℕ, b < a ∧ a < n ∧ rep a ∧ rep b ∧ he a ∧ he b)
  ) := by
  intro n m _ _ _ _ hdisc h3col
  rcases hdisc with ⟨x₀, y₀, hx₀, hy₀, hxy₀⟩
  rcases PEqualNP.Outside.L_lib_25041.threeCol_extract h3col with ⟨col, hcol⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun u => if h : u < n then
        decide (col u = (PEqualNP.Outside.L_lib_25041.colourSet n m col u).min'
          (PEqualNP.Outside.L_lib_25041.colourSet_nonempty h))
      else false, ?_⟩
    intro u v hu hv huv hadj heq
    simp only [hu, hv, ↓reduceDIte] at heq
    have hset : PEqualNP.Outside.L_lib_25041.colourSet n m col u =
        PEqualNP.Outside.L_lib_25041.colourSet n m col v :=
      PEqualNP.Outside.L_lib_25041.colourSet_eq_of_conn huv
    have hne : col u ≠ col v := hcol u v hu hv hadj
    have hle : (PEqualNP.Outside.L_lib_25041.colourSet n m col u).card ≤ 2 :=
      PEqualNP.Outside.L_lib_25041.colourSet_card_le_two hcol hx₀ hy₀ hxy₀
    set m₀ : Fin 3 := (PEqualNP.Outside.L_lib_25041.colourSet n m col u).min'
      (PEqualNP.Outside.L_lib_25041.colourSet_nonempty hu)
    have hm₀v : (PEqualNP.Outside.L_lib_25041.colourSet n m col v).min'
        (PEqualNP.Outside.L_lib_25041.colourSet_nonempty hv) = m₀ := by
      congr 1
      exact hset.symm
    rw [hm₀v] at heq
    by_cases hbu : col u = m₀
    · have hbv : col v = m₀ := of_decide_eq_true (heq.symm.trans (decide_eq_true hbu))
      exact hne (hbu.trans hbv.symm)
    · have hbv : col v ≠ m₀ := by
        intro hvm
        have hum : decide (col u = m₀) = true := heq.trans (decide_eq_true hvm)
        exact hbu (of_decide_eq_true hum)
      have hm₀mem : m₀ ∈ PEqualNP.Outside.L_lib_25041.colourSet n m col u :=
        Finset.min'_mem _ _
      have humem : col u ∈ PEqualNP.Outside.L_lib_25041.colourSet n m col u :=
        PEqualNP.Outside.L_lib_25041.mem_colourSet_iff.mpr ⟨u, hu,
          PEqualNP.Outside.L_lib_25041.conn_refl n m u, rfl⟩
      have hvmem : col v ∈ PEqualNP.Outside.L_lib_25041.colourSet n m col u :=
        PEqualNP.Outside.L_lib_25041.mem_colourSet_iff.mpr ⟨v, hv, huv, rfl⟩
      have hsub : {m₀, col u, col v} ⊆ PEqualNP.Outside.L_lib_25041.colourSet n m col u := by
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl <;> assumption
      have hcard3 : ({m₀, col u, col v} : Finset (Fin 3)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
        simp [Ne.symm hbu, Ne.symm hbv]
      have h3le : 3 ≤ (PEqualNP.Outside.L_lib_25041.colourSet n m col u).card := by
        calc
          3 = ({m₀, col u, col v} : Finset (Fin 3)).card := hcard3.symm
          _ ≤ (PEqualNP.Outside.L_lib_25041.colourSet n m col u).card :=
            Finset.card_le_card hsub
      omega
  · rintro ⟨a, b, d, e, hed, hdb, hba, ha, rpa, rpb, rpd, rpe⟩
    have hb : b < n := lt_trans hba ha
    have hd : d < n := lt_trans hdb hb
    have he' : e < n := lt_trans hed hd
    exact PEqualNP.Outside.L_lib_25041.not_four_disjoint
      (PEqualNP.Outside.L_lib_25041.colourSet n m col a)
      (PEqualNP.Outside.L_lib_25041.colourSet n m col b)
      (PEqualNP.Outside.L_lib_25041.colourSet n m col d)
      (PEqualNP.Outside.L_lib_25041.colourSet n m col e)
      (PEqualNP.Outside.L_lib_25041.colourSet_disjoint hcol (fun h => rpa b hba (PEqualNP.Outside.L_lib_25041.conn_symm h)))
      (PEqualNP.Outside.L_lib_25041.colourSet_disjoint hcol (fun h => rpa d (lt_trans hdb hba) (PEqualNP.Outside.L_lib_25041.conn_symm h)))
      (PEqualNP.Outside.L_lib_25041.colourSet_disjoint hcol (fun h => rpa e (lt_trans hed (lt_trans hdb hba)) (PEqualNP.Outside.L_lib_25041.conn_symm h)))
      (PEqualNP.Outside.L_lib_25041.colourSet_disjoint hcol (fun h => rpb d hdb (PEqualNP.Outside.L_lib_25041.conn_symm h)))
      (PEqualNP.Outside.L_lib_25041.colourSet_disjoint hcol (fun h => rpb e (lt_trans hed hdb) (PEqualNP.Outside.L_lib_25041.conn_symm h)))
      (PEqualNP.Outside.L_lib_25041.colourSet_disjoint hcol (fun h => rpd e hed (PEqualNP.Outside.L_lib_25041.conn_symm h)))
      (PEqualNP.Outside.L_lib_25041.colourSet_nonempty ha)
      (PEqualNP.Outside.L_lib_25041.colourSet_nonempty hb)
      (PEqualNP.Outside.L_lib_25041.colourSet_nonempty hd)
      (PEqualNP.Outside.L_lib_25041.colourSet_nonempty he')
  · rintro ⟨a, b, d, e, hdb, hba, ha, he', rpa, rpb, rpd, rpe, hee⟩
    have hb : b < n := lt_trans hba ha
    have hd : d < n := lt_trans hdb hb
    have hdisj_ab : Disjoint (PEqualNP.Outside.L_lib_25041.colourSet n m col a)
        (PEqualNP.Outside.L_lib_25041.colourSet n m col b) :=
      PEqualNP.Outside.L_lib_25041.colourSet_disjoint hcol
        (fun h => rpa b hba (PEqualNP.Outside.L_lib_25041.conn_symm h))
    have hdisj_ad : Disjoint (PEqualNP.Outside.L_lib_25041.colourSet n m col a)
        (PEqualNP.Outside.L_lib_25041.colourSet n m col d) :=
      PEqualNP.Outside.L_lib_25041.colourSet_disjoint hcol
        (fun h => rpa d (lt_trans hdb hba) (PEqualNP.Outside.L_lib_25041.conn_symm h))
    have hdisj_bd : Disjoint (PEqualNP.Outside.L_lib_25041.colourSet n m col b)
        (PEqualNP.Outside.L_lib_25041.colourSet n m col d) :=
      PEqualNP.Outside.L_lib_25041.colourSet_disjoint hcol
        (fun h => rpb d hdb (PEqualNP.Outside.L_lib_25041.conn_symm h))
    have hca : 1 ≤ (PEqualNP.Outside.L_lib_25041.colourSet n m col a).card :=
      Finset.Nonempty.card_pos (PEqualNP.Outside.L_lib_25041.colourSet_nonempty ha)
    have hcb : 1 ≤ (PEqualNP.Outside.L_lib_25041.colourSet n m col b).card :=
      Finset.Nonempty.card_pos (PEqualNP.Outside.L_lib_25041.colourSet_nonempty hb)
    have hcd : 1 ≤ (PEqualNP.Outside.L_lib_25041.colourSet n m col d).card :=
      Finset.Nonempty.card_pos (PEqualNP.Outside.L_lib_25041.colourSet_nonempty hd)
    have hce : 2 ≤ (PEqualNP.Outside.L_lib_25041.colourSet n m col e).card :=
      PEqualNP.Outside.L_lib_25041.colourSet_card_ge_two_of_he hcol hee
    by_cases hea : e = a
    · subst hea
      exact PEqualNP.Outside.L_lib_25041.not_three_disjoint_with_two _ _ _
        hdisj_bd (Disjoint.symm hdisj_ab) (Disjoint.symm hdisj_ad) hcb hcd hce
    · by_cases heb : e = b
      · subst heb
        exact PEqualNP.Outside.L_lib_25041.not_three_disjoint_with_two _ _ _
          hdisj_ad hdisj_ab (Disjoint.symm hdisj_bd) hca hcd hce
      · by_cases hed : e = d
        · subst hed
          exact PEqualNP.Outside.L_lib_25041.not_three_disjoint_with_two _ _ _
            hdisj_ab hdisj_ad hdisj_bd hca hcb hce
        · have hnc_ae : ¬ PEqualNP.Outside.L_lib_25041.conn n m a e := by
            rcases lt_or_gt_of_ne hea with hlt | hlt
            · exact fun h => rpa e hlt (PEqualNP.Outside.L_lib_25041.conn_symm h)
            · exact rpe a hlt
          have hnc_be : ¬ PEqualNP.Outside.L_lib_25041.conn n m b e := by
            rcases lt_or_gt_of_ne heb with hlt | hlt
            · exact fun h => rpb e hlt (PEqualNP.Outside.L_lib_25041.conn_symm h)
            · exact rpe b hlt
          have hnc_de : ¬ PEqualNP.Outside.L_lib_25041.conn n m d e := by
            rcases lt_or_gt_of_ne hed with hlt | hlt
            · exact fun h => rpd e hlt (PEqualNP.Outside.L_lib_25041.conn_symm h)
            · exact rpe d hlt
          exact PEqualNP.Outside.L_lib_25041.not_four_disjoint
            (PEqualNP.Outside.L_lib_25041.colourSet n m col a)
            (PEqualNP.Outside.L_lib_25041.colourSet n m col b)
            (PEqualNP.Outside.L_lib_25041.colourSet n m col d)
            (PEqualNP.Outside.L_lib_25041.colourSet n m col e)
            hdisj_ab hdisj_ad
            (PEqualNP.Outside.L_lib_25041.colourSet_disjoint hcol hnc_ae)
            hdisj_bd
            (PEqualNP.Outside.L_lib_25041.colourSet_disjoint hcol hnc_be)
            (PEqualNP.Outside.L_lib_25041.colourSet_disjoint hcol hnc_de)
            (PEqualNP.Outside.L_lib_25041.colourSet_nonempty ha)
            (PEqualNP.Outside.L_lib_25041.colourSet_nonempty hb)
            (PEqualNP.Outside.L_lib_25041.colourSet_nonempty hd)
            (PEqualNP.Outside.L_lib_25041.colourSet_nonempty he')
  · rintro ⟨a, b, hba, ha, rpa, rpb, hea, heb⟩
    exact PEqualNP.Outside.L_lib_25041.not_two_disjoint_with_two
      (PEqualNP.Outside.L_lib_25041.colourSet n m col a)
      (PEqualNP.Outside.L_lib_25041.colourSet n m col b)
      (PEqualNP.Outside.L_lib_25041.colourSet_disjoint hcol
        (fun h => rpa b hba (PEqualNP.Outside.L_lib_25041.conn_symm h)))
      (PEqualNP.Outside.L_lib_25041.colourSet_card_ge_two_of_he hcol hea)
      (PEqualNP.Outside.L_lib_25041.colourSet_card_ge_two_of_he hcol heb)
