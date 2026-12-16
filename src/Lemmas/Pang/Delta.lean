module

public import Lemmas.Pang.TermBounds
public import Mathlib

@[expose] public section

set_option autoImplicit false
open Set Filter
open scoped Topology

namespace GmmUniversal

lemma S_hess_delta_bound {s : ℕ} (g : ℕ → GaussianTerm s) (r k : ℕ) (hrk : r < k)
    (z0 : Vec s) (eps B bz : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1 / 2) (hB : 0 < B)
    (hBprop : ∀ i < k, ∀ z : Vec s,
      (∀ j : Fin s, |z j - z0 j| ≤ bz) →
      |(g i).eval z| ≤ B ∧
      (∀ v : Vec s,
        |fderiv ℝ (fun w : Vec s => (g i).eval w) z v| ≤ B * ‖v‖) ∧
      (∀ v : Vec s,
        |(fderiv ℝ (fderiv ℝ (fun w : Vec s => (g i).eval w)) z v) v| ≤ B * ‖v‖ ^ 2))
    (x v : Vec (s + 1)) (hu : |x 0| ≤ 1 / 4)
    (hxtail : ∀ j : Fin s, |x j.succ - z0 j| ≤ bz) :
    |(fderiv ℝ (fderiv ℝ (Sfun g eps r k)) x v) v -
      ((∑ i ∈ Finset.range r,
        (fderiv ℝ (fderiv ℝ (fun w : Vec s => (g i).eval w))
          (tailVec x) (tailVec v)) (tailVec v)) +
        termL2 (uFac eps r r) (fun w : Vec s => (g r).eval w)
          (x 0) (v 0) (tailVec x) (tailVec v))| ≤
      (k : ℝ) * ((2 * eps ^ 8 * B + 2 * eps ^ 5 * B) * (v 0) ^ 2 +
        (2 * eps ^ 5 * B + 2 * eps ^ 2 * B) *
          (∑ j : Fin s, (v j.succ) ^ 2)) +
      (k : ℝ) *
        ((Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) *
            ((10 * (eps ^ (12 * k))⁻¹ + 3 * (eps ^ (8 * k))⁻¹) * B)) * (v 0) ^ 2 +
          (Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) *
            ((3 * (eps ^ (8 * k))⁻¹ + 1) * B)) *
            (∑ j : Fin s, (v j.succ) ^ 2)) := by
  classical
  let b : ℕ → Vec s → ℝ := fun i w => (g i).eval w
  let z : Vec s := tailVec x
  let vz : Vec s := tailVec v
  let S2z : ℝ := ∑ j : Fin s, (v j.succ) ^ 2
  let T : ℕ → ℝ := fun i =>
    termL2 (uFac eps r i) (b i) (x 0) (v 0) z vz
  let H : ℕ → ℝ := fun i =>
    (fderiv ℝ (fderiv ℝ (b i)) z vz) vz
  have hxtailz : ∀ j : Fin s, |z j - z0 j| ≤ bz := by
    intro j; simpa [z, tailVec] using hxtail j
  have hSsum := S_hess_line g eps r k heps x v
  let m : ℕ := k - (r + 1)
  have hr1 : r + 1 ≤ k := Nat.succ_le_of_lt hrk
  have hm : (r + 1) + m = k := Nat.add_sub_of_le hr1
  have hsplitk : (∑ i ∈ Finset.range k, T i) =
      (∑ i ∈ Finset.range (r + 1), T i) +
        ∑ j ∈ Finset.range m, T (r + 1 + j) := by
    rw [← hm]
    exact Finset.sum_range_add T (r + 1) m
  have hsplitr : (∑ i ∈ Finset.range (r + 1), T i) =
      (∑ i ∈ Finset.range r, T i) + T r := by
    rw [Finset.sum_range_succ]
  have hHsplit : (∑ i ∈ Finset.range r, T i) - (∑ i ∈ Finset.range r, H i) =
      ∑ i ∈ Finset.range r, (T i - H i) := by
    rw [Finset.sum_sub_distrib]
  have hdiff : (fderiv ℝ (fderiv ℝ (Sfun g eps r k)) x v) v -
      ((∑ i ∈ Finset.range r, H i) + T r) =
      (∑ i ∈ Finset.range r, (T i - H i)) +
        ∑ j ∈ Finset.range m, T (r + 1 + j) := by
    rw [hSsum]
    change (∑ i ∈ Finset.range k, T i) - ((∑ i ∈ Finset.range r, H i) + T r) = _
    rw [hsplitk, hsplitr]
    have h := hHsplit
    linarith
  have hlt : ∀ i ∈ Finset.range r, |T i - H i| ≤
      (2 * eps ^ 8 * B + 2 * eps ^ 5 * B) * (v 0) ^ 2 +
        (2 * eps ^ 5 * B + 2 * eps ^ 2 * B) * S2z := by
    intro i hi
    have hir : i < r := Finset.mem_range.mp hi
    have hik : i < k := lt_trans hir hrk
    obtain ⟨hb0, hb1, hb2⟩ := hBprop i hik z hxtailz
    have h := lt_term_error_abs eps heps heps1 r i hir (b i) (x 0) (v 0) z vz B
      hB hu hb0 hb1 hb2
    dsimp [T, H, S2z, b, z, vz, tailVec] at h ⊢
    exact h
  have hgt : ∀ j ∈ Finset.range m, |T (r + 1 + j)| ≤
      (Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) *
          ((10 * (eps ^ (12 * k))⁻¹ + 3 * (eps ^ (8 * k))⁻¹) * B)) * (v 0) ^ 2 +
        (Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) *
          ((3 * (eps ^ (8 * k))⁻¹ + 1) * B)) * S2z := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hij : r + 1 + j < k := by
      have : r + 1 + j < r + 1 + m := by omega
      rw [hm] at this; exact this
    have hri : r < r + 1 + j := by omega
    obtain ⟨hb0, hb1, hb2⟩ := hBprop (r + 1 + j) hij z hxtailz
    have h := gt_term_abs eps heps heps1 r (r + 1 + j) k hri hij
      (b (r + 1 + j)) (x 0) (v 0) z vz B hB hu hb0 hb1 hb2
    dsimp [T, S2z, b, z, vz, tailVec] at h ⊢
    exact h
  have hsum1 : |∑ i ∈ Finset.range r, (T i - H i)| ≤
      (r : ℝ) * ((2 * eps ^ 8 * B + 2 * eps ^ 5 * B) * (v 0) ^ 2 +
        (2 * eps ^ 5 * B + 2 * eps ^ 2 * B) * S2z) := by
    calc |∑ i ∈ Finset.range r, (T i - H i)|
        ≤ ∑ i ∈ Finset.range r, |T i - H i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range r,
          ((2 * eps ^ 8 * B + 2 * eps ^ 5 * B) * (v 0) ^ 2 +
            (2 * eps ^ 5 * B + 2 * eps ^ 2 * B) * S2z) :=
          Finset.sum_le_sum hlt
      _ = (r : ℝ) * ((2 * eps ^ 8 * B + 2 * eps ^ 5 * B) * (v 0) ^ 2 +
            (2 * eps ^ 5 * B + 2 * eps ^ 2 * B) * S2z) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum2 : |∑ j ∈ Finset.range m, T (r + 1 + j)| ≤
      (m : ℝ) * ((Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) *
          ((10 * (eps ^ (12 * k))⁻¹ + 3 * (eps ^ (8 * k))⁻¹) * B)) * (v 0) ^ 2 +
        (Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) *
          ((3 * (eps ^ (8 * k))⁻¹ + 1) * B)) * S2z) := by
    calc |∑ j ∈ Finset.range m, T (r + 1 + j)|
        ≤ ∑ j ∈ Finset.range m, |T (r + 1 + j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range m,
          ((Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) *
              ((10 * (eps ^ (12 * k))⁻¹ + 3 * (eps ^ (8 * k))⁻¹) * B)) * (v 0) ^ 2 +
            (Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) *
              ((3 * (eps ^ (8 * k))⁻¹ + 1) * B)) * S2z) :=
          Finset.sum_le_sum hgt
      _ = (m : ℝ) * ((Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) *
            ((10 * (eps ^ (12 * k))⁻¹ + 3 * (eps ^ (8 * k))⁻¹) * B)) * (v 0) ^ 2 +
          (Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) *
            ((3 * (eps ^ (8 * k))⁻¹ + 1) * B)) * S2z) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have htri := abs_add_le
    (∑ i ∈ Finset.range r, (T i - H i))
    (∑ j ∈ Finset.range m, T (r + 1 + j))
  have hr_le_k : (r : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_of_lt hrk)
  have hm_le_k : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hc1_nonneg : 0 ≤ (2 * eps ^ 8 * B + 2 * eps ^ 5 * B) * (v 0) ^ 2 +
        (2 * eps ^ 5 * B + 2 * eps ^ 2 * B) * S2z := by
    have hS2z0 : 0 ≤ S2z := Finset.sum_nonneg (fun j hj => sq_nonneg _)
    positivity
  have hc2_nonneg : 0 ≤ (Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) *
          ((10 * (eps ^ (12 * k))⁻¹ + 3 * (eps ^ (8 * k))⁻¹) * B)) * (v 0) ^ 2 +
        (Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) *
          ((3 * (eps ^ (8 * k))⁻¹ + 1) * B)) * S2z := by
    have hS2z0 : 0 ≤ S2z := Finset.sum_nonneg (fun j hj => sq_nonneg _)
    positivity
  have hRle : (r : ℝ) * ((2 * eps ^ 8 * B + 2 * eps ^ 5 * B) * (v 0) ^ 2 +
        (2 * eps ^ 5 * B + 2 * eps ^ 2 * B) * S2z) ≤
      (k : ℝ) * ((2 * eps ^ 8 * B + 2 * eps ^ 5 * B) * (v 0) ^ 2 +
        (2 * eps ^ 5 * B + 2 * eps ^ 2 * B) * S2z) :=
    mul_le_mul_of_nonneg_right hr_le_k hc1_nonneg
  have hTle : (m : ℝ) * ((Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) *
          ((10 * (eps ^ (12 * k))⁻¹ + 3 * (eps ^ (8 * k))⁻¹) * B)) * (v 0) ^ 2 +
        (Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) *
          ((3 * (eps ^ (8 * k))⁻¹ + 1) * B)) * S2z) ≤
      (k : ℝ) * ((Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) *
          ((10 * (eps ^ (12 * k))⁻¹ + 3 * (eps ^ (8 * k))⁻¹) * B)) * (v 0) ^ 2 +
        (Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) *
          ((3 * (eps ^ (8 * k))⁻¹ + 1) * B)) * S2z) :=
    mul_le_mul_of_nonneg_right hm_le_k hc2_nonneg
  change |(fderiv ℝ (fderiv ℝ (Sfun g eps r k)) x v) v -
      ((∑ i ∈ Finset.range r, H i) + T r)| ≤ _
  calc |(fderiv ℝ (fderiv ℝ (Sfun g eps r k)) x v) v -
        ((∑ i ∈ Finset.range r, H i) + T r)|
      = |(∑ i ∈ Finset.range r, (T i - H i)) +
          ∑ j ∈ Finset.range m, T (r + 1 + j)| := by rw [hdiff]
    _ ≤ |∑ i ∈ Finset.range r, (T i - H i)| +
          |∑ j ∈ Finset.range m, T (r + 1 + j)| := htri
    _ ≤ (r : ℝ) * ((2 * eps ^ 8 * B + 2 * eps ^ 5 * B) * (v 0) ^ 2 +
          (2 * eps ^ 5 * B + 2 * eps ^ 2 * B) * S2z) +
        (m : ℝ) * ((Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) *
            ((10 * (eps ^ (12 * k))⁻¹ + 3 * (eps ^ (8 * k))⁻¹) * B)) * (v 0) ^ 2 +
          (Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) *
            ((3 * (eps ^ (8 * k))⁻¹ + 1) * B)) * S2z) :=
        add_le_add hsum1 hsum2
    _ ≤ (k : ℝ) * ((2 * eps ^ 8 * B + 2 * eps ^ 5 * B) * (v 0) ^ 2 +
          (2 * eps ^ 5 * B + 2 * eps ^ 2 * B) * S2z) +
        (k : ℝ) * ((Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) *
            ((10 * (eps ^ (12 * k))⁻¹ + 3 * (eps ^ (8 * k))⁻¹) * B)) * (v 0) ^ 2 +
          (Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) *
            ((3 * (eps ^ (8 * k))⁻¹ + 1) * B)) * S2z) :=
        add_le_add hRle hTle
    _ = (k : ℝ) * ((2 * eps ^ 8 * B + 2 * eps ^ 5 * B) * (v 0) ^ 2 +
        (2 * eps ^ 5 * B + 2 * eps ^ 2 * B) * (∑ j : Fin s, (v j.succ) ^ 2)) +
      (k : ℝ) *
        ((Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) *
            ((10 * (eps ^ (12 * k))⁻¹ + 3 * (eps ^ (8 * k))⁻¹) * B)) * (v 0) ^ 2 +
          (Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) *
            ((3 * (eps ^ (8 * k))⁻¹ + 1) * B)) *
            (∑ j : Fin s, (v j.succ) ^ 2)) := by
        have hS2eq : S2z = ∑ j : Fin s, (v j.succ) ^ 2 := by
          simp [S2z]
        rw [hS2eq]

end GmmUniversal
