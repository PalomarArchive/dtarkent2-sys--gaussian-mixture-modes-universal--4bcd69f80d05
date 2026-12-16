module

public import Lemmas.Defs
public import Lemmas.Planar.Defs
public import Lemmas.Planar.RidgeDefs
public import Lemmas.Planar.List
public import Lemmas.Planar.CoreCount
public import Lemmas.Planar.CorePerturb
public import Lemmas.Planar.CrossMode
public import Lemmas.Planar.TriMode
public import Lemmas.Planar.FanConv
public import Lemmas.Planar.CrossAux
public import Mathlib

@[expose] public section

set_option autoImplicit false
open Filter
open scoped Topology

namespace GmmUniversal

lemma mem_crossIdx_iff (k : ℕ) (q : (Fin 3 × ℤ) × (Fin 3 × ℤ)) :
    q ∈ crossIdx k ↔ q.1 ∈ pref k ∧ q.2 ∈ pref k ∧ q.1.1 < q.2.1 := by
  simp [crossIdx, Finset.mem_filter, Finset.mem_product, and_assoc]

lemma mem_sameIdx_iff (k : ℕ) (q : (Fin 3 × ℤ) × (Fin 3 × ℤ)) :
    q ∈ sameIdx k ↔ q.1 ∈ pref k ∧ q.2 ∈ pref k ∧ q.1.1 = q.2.1 ∧ q.1.2 < q.2.2 := by
  simp [sameIdx, Finset.mem_filter, Finset.mem_product, and_assoc]

lemma mem_triIdx_iff (k : ℕ) (t : (ℤ × ℤ) × ℤ) :
    t ∈ triIdx k ↔ t.1.1 ∈ ivs k 0 ∧ t.1.2 ∈ ivs k 1 ∧ t.2 ∈ ivs k 2 ∧
      (t.1.1 + t.1.2 + t.2 = 0 ∨ t.1.1 + t.1.2 + t.2 = -1) := by
  simp [triIdx, Finset.mem_filter, Finset.mem_product, and_assoc]

abbrev CrossPair (k : ℕ) := {q : (Fin 3 × ℤ) × (Fin 3 × ℤ) // q ∈ crossIdx k}
abbrev SamePair (k : ℕ) := {q : (Fin 3 × ℤ) × (Fin 3 × ℤ) // q ∈ sameIdx k}
abbrev TriIdx (k : ℕ) := {t : (ℤ × ℤ) × ℤ // t ∈ triIdx k}

noncomputable def crossRidgeMode (k : ℕ) (q : CrossPair k) : Vec 2 :=
  Classical.choose (cross_region_modes k q.val.1.1 q.val.2.1
    (ne_of_lt ((mem_crossIdx_iff k q.val).mp q.property).2.2)
    q.val.1.2 q.val.2.2
    ((mem_pref k q.val.1.1 q.val.1.2).mp ((mem_crossIdx_iff k q.val).mp q.property).1)
    ((mem_pref k q.val.2.1 q.val.2.2).mp ((mem_crossIdx_iff k q.val).mp q.property).2.1))

lemma crossRidgeMode_spec (k : ℕ) (q : CrossPair k) :
    IsNondegMode (ridgeSum k) (crossRidgeMode k q) ∧
    |ridgeRes q.val.1.1 q.val.1.2 (crossRidgeMode k q)| ≤ 9 / 50 ∧
    |ridgeRes q.val.2.1 q.val.2.2 (crossRidgeMode k q)| ≤ 9 / 50 ∧
    ∀ p ∈ pref k, p ≠ q.val.1 → p ≠ q.val.2 →
      1 ≤ |ridgeRes p.1 p.2 (crossRidgeMode k q)| := by
  have h := Classical.choose_spec (cross_region_modes k q.val.1.1 q.val.2.1
    (ne_of_lt ((mem_crossIdx_iff k q.val).mp q.property).2.2)
    q.val.1.2 q.val.2.2
    ((mem_pref k q.val.1.1 q.val.1.2).mp ((mem_crossIdx_iff k q.val).mp q.property).1)
    ((mem_pref k q.val.2.1 q.val.2.2).mp ((mem_crossIdx_iff k q.val).mp q.property).2.1))
  simpa [crossRidgeMode] using h

noncomputable def triRidgeMode (k : ℕ) (t : TriIdx k) : Vec 2 :=
  Classical.choose (triangle_region_modes k t.val.1.1 t.val.1.2 t.val.2
    ((mem_triIdx_iff k t.val).mp t.property).1
    ((mem_triIdx_iff k t.val).mp t.property).2.1
    ((mem_triIdx_iff k t.val).mp t.property).2.2.1
    ((mem_triIdx_iff k t.val).mp t.property).2.2.2)

lemma triRidgeMode_spec (k : ℕ) (t : TriIdx k) :
    IsNondegMode (ridgeSum k) (triRidgeMode k t) ∧
    |ridgeRes 0 t.val.1.1 (triRidgeMode k t)| ≤ 47 / 50 ∧
    |ridgeRes 1 t.val.1.2 (triRidgeMode k t)| ≤ 47 / 50 ∧
    |ridgeRes 2 t.val.2 (triRidgeMode k t)| ≤ 47 / 50 ∧
    ∀ p ∈ pref k, p ≠ (0, t.val.1.1) → p ≠ (1, t.val.1.2) → p ≠ (2, t.val.2) →
      1 ≤ |ridgeRes p.1 p.2 (triRidgeMode k t)| := by
  have h := Classical.choose_spec (triangle_region_modes k t.val.1.1 t.val.1.2 t.val.2
    ((mem_triIdx_iff k t.val).mp t.property).1
    ((mem_triIdx_iff k t.val).mp t.property).2.1
    ((mem_triIdx_iff k t.val).mp t.property).2.2.1
    ((mem_triIdx_iff k t.val).mp t.property).2.2.2)
  simpa [triRidgeMode] using h

abbrev FinalIdx (k : ℕ) := (CrossPair k ⊕ SamePair k) ⊕ TriIdx k

lemma cross_labels_subset_pref (k : ℕ) (q : CrossPair k) :
    ({q.val.1, q.val.2} : Finset (Fin 3 × ℤ)) ⊆ pref k := by
  intro p hp
  have hq := (mem_crossIdx_iff k q.val).mp q.property
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact hq.1
  · exact hq.2.1

lemma same_labels_subset_pref (k : ℕ) (q : SamePair k) :
    ({q.val.1, q.val.2} : Finset (Fin 3 × ℤ)) ⊆ pref k := by
  intro p hp
  have hq := (mem_sameIdx_iff k q.val).mp q.property
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact hq.1
  · exact hq.2.1

lemma tri_labels_subset_pref (k : ℕ) (t : TriIdx k) :
    ({(0, t.val.1.1), (1, t.val.1.2), (2, t.val.2)} : Finset (Fin 3 × ℤ)) ⊆ pref k := by
  intro p hp
  have hq := (mem_triIdx_iff k t.val).mp t.property
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact (mem_pref k 0 t.val.1.1).mpr hq.1
  · exact (mem_pref k 1 t.val.1.2).mpr hq.2.1
  · exact (mem_pref k 2 t.val.2).mpr hq.2.2.1

lemma abs_lt_of_close_ridge_small {a b : ℝ} (hdiff : |a - b| < 1 / 50) (h : |b| ≤ 47 / 50) :
    |a| < 97 / 100 := by
  have htri : |a| ≤ |b| + |a - b| := by
    have h1 := abs_add_le b (a - b)
    have hsum : b + (a - b) = a := by ring
    rw [hsum] at h1
    exact h1
  linarith

lemma abs_gt_of_close_ridge_large {a b : ℝ} (hdiff : |a - b| < 1 / 50) (h : 1 ≤ |b|) :
    97 / 100 < |a| := by
  have htri : |b| ≤ |a| + |a - b| := by
    have h1 := abs_add_le a (b - a)
    have hsum : a + (b - a) = b := by ring
    rw [hsum] at h1
    have hab : |b - a| = |a - b| := by rw [abs_sub_comm]
    rwa [hab] at h1
  linarith

noncomputable def modeSig (K : ℕ) (δ : ℝ) (k : ℕ) (x : Vec 2) : Finset (Fin 3 × ℤ) :=
  (pref k).filter (fun p => |fanRes K δ p.1 p.2 x| < 97 / 100)

lemma modeSig_eq_of (K : ℕ) (δ : ℝ) (k : ℕ) (x : Vec 2) (S : Finset (Fin 3 × ℤ))
    (hsub : S ⊆ pref k)
    (hsmall : ∀ p ∈ S, |fanRes K δ p.1 p.2 x| < 97 / 100)
    (hlarge : ∀ p ∈ pref k, p ∉ S → 97 / 100 < |fanRes K δ p.1 p.2 x|) :
    modeSig K δ k x = S := by
  ext p
  simp only [modeSig, Finset.mem_filter]
  constructor
  · rintro ⟨hp, h⟩
    by_contra hnot
    have := hlarge p hp hnot
    linarith
  · intro hpS
    exact ⟨hsub hpS, hsmall p hpS⟩

lemma cross_point_sig (K : ℕ) (δ : ℝ) (k : ℕ) (q : CrossPair k) (x : Vec 2)
    (hclose : ∀ p ∈ pref k,
      |fanRes K δ p.1 p.2 x - ridgeRes p.1 p.2 (crossRidgeMode k q)| < 1 / 50) :
    modeSig K δ k x = {q.val.1, q.val.2} := by
  refine modeSig_eq_of K δ k x _ (cross_labels_subset_pref k q) ?_ ?_
  · intro p hp
    have hp_pref : p ∈ pref k := cross_labels_subset_pref k q hp
    have hc := hclose p hp_pref
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact abs_lt_of_close_ridge_small hc
        (le_trans (crossRidgeMode_spec k q).2.1 (by norm_num))
    · exact abs_lt_of_close_ridge_small hc
        (le_trans (crossRidgeMode_spec k q).2.2.1 (by norm_num))
  · intro p hp pnot
    have hpneq1 : p ≠ q.val.1 := by intro h; exact pnot (by simp [h])
    have hpneq2 : p ≠ q.val.2 := by intro h; exact pnot (by simp [h])
    have hridge : 1 ≤ |ridgeRes p.1 p.2 (crossRidgeMode k q)| :=
      (crossRidgeMode_spec k q).2.2.2 p hp hpneq1 hpneq2
    exact abs_gt_of_close_ridge_large (hclose p hp) hridge

lemma tri_point_sig (K : ℕ) (δ : ℝ) (k : ℕ) (t : TriIdx k) (x : Vec 2)
    (hclose : ∀ p ∈ pref k,
      |fanRes K δ p.1 p.2 x - ridgeRes p.1 p.2 (triRidgeMode k t)| < 1 / 50) :
    modeSig K δ k x = {(0, t.val.1.1), (1, t.val.1.2), (2, t.val.2)} := by
  refine modeSig_eq_of K δ k x _ (tri_labels_subset_pref k t) ?_ ?_
  · intro p hp
    have hp_pref : p ∈ pref k := tri_labels_subset_pref k t hp
    have hc := hclose p hp_pref
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact abs_lt_of_close_ridge_small hc (triRidgeMode_spec k t).2.1
    · exact abs_lt_of_close_ridge_small hc (triRidgeMode_spec k t).2.2.1
    · exact abs_lt_of_close_ridge_small hc (triRidgeMode_spec k t).2.2.2.1
  · intro p hp pnot
    have hpneq0 : p ≠ (0, t.val.1.1) := by intro h; exact pnot (by simp [h])
    have hpneq1 : p ≠ (1, t.val.1.2) := by intro h; exact pnot (by simp [h])
    have hpneq2 : p ≠ (2, t.val.2) := by intro h; exact pnot (by simp [h])
    have hridge : 1 ≤ |ridgeRes p.1 p.2 (triRidgeMode k t)| :=
      (triRidgeMode_spec k t).2.2.2.2 p hp hpneq0 hpneq1 hpneq2
    exact abs_gt_of_close_ridge_large (hclose p hp) hridge

lemma same_point_sig (K : ℕ) (δ : ℝ) (k : ℕ) (q : SamePair k) (x : Vec 2)
    (hsmall1 : |fanRes K δ q.val.1.1 q.val.1.2 x| ≤ 1 / 10)
    (hsmall2 : |fanRes K δ q.val.2.1 q.val.2.2 x| ≤ 1 / 10)
    (hlarge : ∀ p ∈ pref k, p ≠ q.val.1 → p ≠ q.val.2 →
      1 ≤ |fanRes K δ p.1 p.2 x|) :
    modeSig K δ k x = {q.val.1, q.val.2} := by
  refine modeSig_eq_of K δ k x _ (same_labels_subset_pref k q) ?_ ?_
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · linarith
    · linarith
  · intro p hp pnot
    have hpneq1 : p ≠ q.val.1 := by intro h; exact pnot (by simp [h])
    have hpneq2 : p ≠ q.val.2 := by intro h; exact pnot (by simp [h])
    have h1 := hlarge p hp hpneq1 hpneq2
    linarith

lemma ridge_modes_eventually (K : ℕ) :
    ∀ᶠ δ in nhds (0 : ℝ),
      ∀ k, 1 ≤ k → k ≤ K →
        (∀ q : CrossPair k, ∃ x : Vec 2, IsNondegMode (fanSum K δ k) x ∧
          ∀ p ∈ pref k,
            |fanRes K δ p.1 p.2 x - ridgeRes p.1 p.2 (crossRidgeMode k q)| < 1 / 50) ∧
        (∀ t : TriIdx k, ∃ x : Vec 2, IsNondegMode (fanSum K δ k) x ∧
          ∀ p ∈ pref k,
            |fanRes K δ p.1 p.2 x - ridgeRes p.1 p.2 (triRidgeMode k t)| < 1 / 50) := by
  have hk_ev : ∀ᶠ δ in nhds (0 : ℝ),
      ∀ k ∈ Finset.Icc 1 K,
        (∀ q : CrossPair k, ∃ x : Vec 2, IsNondegMode (fanSum K δ k) x ∧
          ∀ p ∈ pref k,
            |fanRes K δ p.1 p.2 x - ridgeRes p.1 p.2 (crossRidgeMode k q)| < 1 / 50) ∧
        (∀ t : TriIdx k, ∃ x : Vec 2, IsNondegMode (fanSum K δ k) x ∧
          ∀ p ∈ pref k,
            |fanRes K δ p.1 p.2 x - ridgeRes p.1 p.2 (triRidgeMode k t)| < 1 / 50) := by
    rw [Finset.eventually_all]
    intro k hk
    have hc : ∀ᶠ δ in nhds (0 : ℝ), ∀ q : CrossPair k,
        ∃ x : Vec 2, IsNondegMode (fanSum K δ k) x ∧
          ∀ p ∈ pref k,
            |fanRes K δ p.1 p.2 x - ridgeRes p.1 p.2 (crossRidgeMode k q)| < 1 / 50 := by
      rw [Filter.eventually_all]
      intro q
      exact ridge_mode_fan_eventually K k (crossRidgeMode k q) (crossRidgeMode_spec k q).1
    have ht : ∀ᶠ δ in nhds (0 : ℝ), ∀ t : TriIdx k,
        ∃ x : Vec 2, IsNondegMode (fanSum K δ k) x ∧
          ∀ p ∈ pref k,
            |fanRes K δ p.1 p.2 x - ridgeRes p.1 p.2 (triRidgeMode k t)| < 1 / 50 := by
      rw [Filter.eventually_all]
      intro t
      exact ridge_mode_fan_eventually K k (triRidgeMode k t) (triRidgeMode_spec k t).1
    exact hc.and ht
  filter_upwards [hk_ev] with δ hδ k hk1 hkK
  exact hδ k (Finset.mem_Icc.mpr ⟨hk1, hkK⟩)

end GmmUniversal
