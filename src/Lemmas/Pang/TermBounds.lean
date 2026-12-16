module

public import Lemmas.Pang.TermL2
public import Mathlib

@[expose] public section

set_option autoImplicit false
open Set Filter
open scoped Topology

namespace GmmUniversal

lemma lt_term_error_abs {s : ℕ} (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1 / 2)
    (r i : ℕ) (hir : i < r) (b : Vec s → ℝ) (u vy : ℝ) (z vz : Vec s) (B : ℝ)
    (hB : 0 < B) (hu : |u| ≤ 1 / 4)
    (hb0 : |b z| ≤ B)
    (hb1 : ∀ v : Vec s, |fderiv ℝ b z v| ≤ B * ‖v‖)
    (hb2 : ∀ v : Vec s, |(fderiv ℝ (fderiv ℝ b) z v) v| ≤ B * ‖v‖ ^ 2) :
    |termL2 (uFac eps r i) b u vy z vz -
        (fderiv ℝ (fderiv ℝ b) z vz) vz| ≤
      (2 * eps ^ 8 * B + 2 * eps ^ 5 * B) * vy ^ 2 +
        (2 * eps ^ 5 * B + 2 * eps ^ 2 * B) *
          (∑ j : Fin s, (vz j) ^ 2) := by
  classical
  let S2 : ℝ := ∑ j : Fin s, (vz j) ^ 2
  have hS2_nonneg : 0 ≤ S2 := Finset.sum_nonneg (fun j hj => sq_nonneg _)
  have hnorm_sq : ‖vz‖ ^ 2 ≤ S2 := norm_sq_le_sum_sq vz
  have hu2 : |deriv (deriv (uFac eps r i)) u| ≤ 2 * eps ^ 8 :=
    uFac_lt_second_bound eps heps heps1 r i hir u hu
  have hu1 : |deriv (uFac eps r i) u| ≤ 2 * eps ^ 5 :=
    uFac_lt_deriv_bound eps heps heps1 r i hir u hu
  have hu0 : |uFac eps r i u - 1| ≤ 2 * eps ^ 2 :=
    uFac_lt_close_one eps heps heps1 r i hir u hu
  have hbdiff : termL2 (uFac eps r i) b u vy z vz -
      (fderiv ℝ (fderiv ℝ b) z vz) vz =
      deriv (deriv (uFac eps r i)) u * vy ^ 2 * b z +
        2 * (deriv (uFac eps r i) u * vy) *
          (fderiv ℝ b z vz) +
        (uFac eps r i u - 1) * ((fderiv ℝ (fderiv ℝ b) z vz) vz) := by
    simp only [termL2]
    ring
  rw [hbdiff]
  have h1 : |deriv (deriv (uFac eps r i)) u * vy ^ 2 * b z| ≤
      (2 * eps ^ 8 * B) * vy ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg vy)]
    have h := mul_le_mul hu2 hb0 (abs_nonneg _) (by positivity)
    calc |deriv (deriv (uFac eps r i)) u| * vy ^ 2 * |b z|
        = |deriv (deriv (uFac eps r i)) u| * |b z| * vy ^ 2 := by ring
      _ ≤ (2 * eps ^ 8 * B) * vy ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg vy)
          exact h
  have h2 : |2 * (deriv (uFac eps r i) u * vy) *
        fderiv ℝ b z vz| ≤
      (2 * eps ^ 5 * B) * (vy ^ 2 + ‖vz‖ ^ 2) := by
    rw [abs_mul, abs_mul, abs_mul]
    have hDb := hb1 vz
    have h2abs : |(2 : ℝ)| = 2 := by norm_num
    rw [h2abs]
    have hprod : 2 * (|deriv (uFac eps r i) u| * |vy|) * |fderiv ℝ b z vz| ≤
        2 * ((2 * eps ^ 5) * |vy|) * (B * ‖vz‖) := by
      have hleft := mul_le_mul hu1 (le_refl |vy|) (abs_nonneg _) (by positivity)
      have hmid := mul_le_mul hleft hDb (abs_nonneg _) (by positivity)
      nlinarith [hmid]
    have hcross : 2 * ((2 * eps ^ 5) * |vy|) * (B * ‖vz‖) =
        4 * eps ^ 5 * B * (|vy| * ‖vz‖) := by ring
    have hcrossle : 2 * |vy| * ‖vz‖ ≤ vy ^ 2 + ‖vz‖ ^ 2 := by
      have hsq : (|vy| - ‖vz‖) ^ 2 ≥ 0 := sq_nonneg _
      have hvy2 : |vy| ^ 2 = vy ^ 2 := sq_abs vy
      nlinarith
    have hcoeff : 0 ≤ 2 * eps ^ 5 * B := by positivity
    have h := mul_le_mul_of_nonneg_left hcrossle hcoeff
    have h4 : 4 * eps ^ 5 * B * (|vy| * ‖vz‖) ≤
        2 * eps ^ 5 * B * (vy ^ 2 + ‖vz‖ ^ 2) := by nlinarith [h]
    calc 2 * (|deriv (uFac eps r i) u| * |vy|) * |fderiv ℝ b z vz|
        ≤ 2 * ((2 * eps ^ 5) * |vy|) * (B * ‖vz‖) := hprod
      _ = 4 * eps ^ 5 * B * (|vy| * ‖vz‖) := hcross
      _ ≤ 2 * eps ^ 5 * B * (vy ^ 2 + ‖vz‖ ^ 2) := h4
  have h3 : |(uFac eps r i u - 1) * ((fderiv ℝ (fderiv ℝ b) z vz) vz)| ≤
      (2 * eps ^ 2 * B) * S2 := by
    rw [abs_mul]
    have h := mul_le_mul hu0 (hb2 vz) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hnorm_sq (by positivity : 0 ≤ 2 * eps ^ 2 * B)
    calc |uFac eps r i u - 1| * |(fderiv ℝ (fderiv ℝ b) z vz) vz|
        ≤ (2 * eps ^ 2) * (B * ‖vz‖ ^ 2) := h
      _ = (2 * eps ^ 2 * B) * ‖vz‖ ^ 2 := by ring
      _ ≤ (2 * eps ^ 2 * B) * S2 := h2
  have htri : |deriv (deriv (uFac eps r i)) u * vy ^ 2 * b z +
        2 * (deriv (uFac eps r i) u * vy) *
          (fderiv ℝ b z vz) +
        (uFac eps r i u - 1) * ((fderiv ℝ (fderiv ℝ b) z vz) vz)| ≤
      |deriv (deriv (uFac eps r i)) u * vy ^ 2 * b z| +
        |2 * (deriv (uFac eps r i) u * vy) * fderiv ℝ b z vz| +
        |(uFac eps r i u - 1) * ((fderiv ℝ (fderiv ℝ b) z vz) vz)| := by
    have hA := abs_add_le
      (deriv (deriv (uFac eps r i)) u * vy ^ 2 * b z +
        2 * (deriv (uFac eps r i) u * vy) * fderiv ℝ b z vz)
      ((uFac eps r i u - 1) * ((fderiv ℝ (fderiv ℝ b) z vz) vz))
    have hB := abs_add_le
      (deriv (deriv (uFac eps r i)) u * vy ^ 2 * b z)
      (2 * (deriv (uFac eps r i) u * vy) * fderiv ℝ b z vz)
    linarith
  have h2' : |2 * (deriv (uFac eps r i) u * vy) * fderiv ℝ b z vz| ≤
      (2 * eps ^ 5 * B) * (vy ^ 2 + S2) := by
    have h := mul_le_mul_of_nonneg_left hnorm_sq (by positivity : 0 ≤ 2 * eps ^ 5 * B)
    linarith
  have hfinal :
      (2 * eps ^ 8 * B) * vy ^ 2 +
          (2 * eps ^ 5 * B) * (vy ^ 2 + S2) +
          (2 * eps ^ 2 * B) * S2 =
        (2 * eps ^ 8 * B + 2 * eps ^ 5 * B) * vy ^ 2 +
          (2 * eps ^ 5 * B + 2 * eps ^ 2 * B) * S2 := by ring
  have hRHS : (2 * eps ^ 8 * B + 2 * eps ^ 5 * B) * vy ^ 2 +
        (2 * eps ^ 5 * B + 2 * eps ^ 2 * B) * (∑ j : Fin s, (vz j) ^ 2) =
      (2 * eps ^ 8 * B + 2 * eps ^ 5 * B) * vy ^ 2 +
        (2 * eps ^ 5 * B + 2 * eps ^ 2 * B) * S2 := rfl
  rw [hRHS]
  calc |deriv (deriv (uFac eps r i)) u * vy ^ 2 * b z +
        2 * (deriv (uFac eps r i) u * vy) * (fderiv ℝ b z vz) +
        (uFac eps r i u - 1) * ((fderiv ℝ (fderiv ℝ b) z vz) vz)|
      ≤ |deriv (deriv (uFac eps r i)) u * vy ^ 2 * b z| +
          |2 * (deriv (uFac eps r i) u * vy) * fderiv ℝ b z vz| +
          |(uFac eps r i u - 1) * ((fderiv ℝ (fderiv ℝ b) z vz) vz)| := htri
    _ ≤ (2 * eps ^ 8 * B) * vy ^ 2 +
          (2 * eps ^ 5 * B) * (vy ^ 2 + S2) +
          (2 * eps ^ 2 * B) * S2 := add_le_add (add_le_add h1 h2') h3
    _ = (2 * eps ^ 8 * B + 2 * eps ^ 5 * B) * vy ^ 2 +
          (2 * eps ^ 5 * B + 2 * eps ^ 2 * B) * S2 := hfinal

lemma gt_term_abs {s : ℕ} (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1 / 2)
    (r i k : ℕ) (hri : r < i) (hik : i < k) (b : Vec s → ℝ)
    (u vy : ℝ) (z vz : Vec s) (B : ℝ)
    (hB : 0 < B) (hu : |u| ≤ 1 / 4)
    (hb0 : |b z| ≤ B)
    (hb1 : ∀ v : Vec s, |fderiv ℝ b z v| ≤ B * ‖v‖)
    (hb2 : ∀ v : Vec s, |(fderiv ℝ (fderiv ℝ b) z v) v| ≤ B * ‖v‖ ^ 2) :
    |termL2 (uFac eps r i) b u vy z vz| ≤
      (Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) *
        ((10 * (eps ^ (12 * k))⁻¹ + 3 * (eps ^ (8 * k))⁻¹) * B)) * vy ^ 2 +
      (Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) *
        ((3 * (eps ^ (8 * k))⁻¹ + 1) * B)) *
        (∑ j : Fin s, (vz j) ^ 2) := by
  classical
  let E : ℝ := Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹)
  have hEpos : 0 < E := Real.exp_pos _
  have heps_le1 : eps ≤ 1 := by linarith
  let S2 : ℝ := ∑ j : Fin s, (vz j) ^ 2
  have hS2_nonneg : 0 ≤ S2 := Finset.sum_nonneg (fun j hj => sq_nonneg _)
  have hnorm_sq : ‖vz‖ ^ 2 ≤ S2 := norm_sq_le_sum_sq vz
  have hu2_i : |deriv (deriv (uFac eps r i)) u| ≤ 10 * (eps ^ (12 * i))⁻¹ * E :=
    uFac_gt_second_bound eps heps heps1 r i hri u hu
  have hu1_i : |deriv (uFac eps r i) u| ≤ 3 * (eps ^ (8 * i))⁻¹ * E :=
    uFac_gt_deriv_bound eps heps heps1 r i hri u hu
  have hup : uFac eps r i u ≤ E := uFac_gt_bound eps heps heps1 r i hri u hu
  have hu0 : |uFac eps r i u| ≤ E := by
    have hpos : 0 ≤ uFac eps r i u := le_of_lt (by rw [uFac_def]; exact Real.exp_pos _)
    rw [abs_of_nonneg hpos]; exact hup
  have hpow12 : eps ^ (12 * k) ≤ eps ^ (12 * i) := by
    apply pow_le_pow_of_le_one (le_of_lt heps) heps_le1; omega
  have hpow8 : eps ^ (8 * k) ≤ eps ^ (8 * i) := by
    apply pow_le_pow_of_le_one (le_of_lt heps) heps_le1; omega
  have hinv12 : (eps ^ (12 * i))⁻¹ ≤ (eps ^ (12 * k))⁻¹ :=
    (inv_le_inv₀ (pow_pos heps _) (pow_pos heps _)).2 hpow12
  have hinv8 : (eps ^ (8 * i))⁻¹ ≤ (eps ^ (8 * k))⁻¹ :=
    (inv_le_inv₀ (pow_pos heps _) (pow_pos heps _)).2 hpow8
  have hE0 : 0 ≤ E := le_of_lt hEpos
  have hu2 : |deriv (deriv (uFac eps r i)) u| ≤ 10 * (eps ^ (12 * k))⁻¹ * E :=
    le_trans hu2_i (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinv12 (by norm_num)) hE0)
  have hu1 : |deriv (uFac eps r i) u| ≤ 3 * (eps ^ (8 * k))⁻¹ * E :=
    le_trans hu1_i (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinv8 (by norm_num)) hE0)
  have hbdiff : termL2 (uFac eps r i) b u vy z vz =
      deriv (deriv (uFac eps r i)) u * vy ^ 2 * b z +
        2 * (deriv (uFac eps r i) u * vy) *
          fderiv ℝ b z vz +
        uFac eps r i u * ((fderiv ℝ (fderiv ℝ b) z vz) vz) := by
    simp only [termL2]
  rw [hbdiff]
  have h1 : |deriv (deriv (uFac eps r i)) u * vy ^ 2 * b z| ≤
      (10 * (eps ^ (12 * k))⁻¹ * E * B) * vy ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg vy)]
    calc |deriv (deriv (uFac eps r i)) u| * vy ^ 2 * |b z|
        = |deriv (deriv (uFac eps r i)) u| * |b z| * vy ^ 2 := by ring
      _ ≤ (10 * (eps ^ (12 * k))⁻¹ * E * B) * vy ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg vy)
          exact mul_le_mul hu2 hb0 (abs_nonneg _) (by positivity)
  have h2 : |2 * (deriv (uFac eps r i) u * vy) * fderiv ℝ b z vz| ≤
      (3 * (eps ^ (8 * k))⁻¹ * E * B) * (vy ^ 2 + S2) := by
    rw [abs_mul, abs_mul, abs_mul]
    have h2abs : |(2 : ℝ)| = 2 := by norm_num
    rw [h2abs]
    have hDb := hb1 vz
    have hprod : 2 * (|deriv (uFac eps r i) u| * |vy|) * |fderiv ℝ b z vz| ≤
        2 * ((3 * (eps ^ (8 * k))⁻¹ * E) * |vy|) * (B * ‖vz‖) := by
      have hleft := mul_le_mul hu1 (le_refl |vy|) (abs_nonneg _) (by positivity)
      have hmid := mul_le_mul hleft hDb (abs_nonneg _) (by positivity)
      nlinarith [hmid]
    have hcross : 2 * ((3 * (eps ^ (8 * k))⁻¹ * E) * |vy|) * (B * ‖vz‖) =
        6 * (eps ^ (8 * k))⁻¹ * E * B * (|vy| * ‖vz‖) := by ring
    have hcrossle : 2 * |vy| * ‖vz‖ ≤ vy ^ 2 + ‖vz‖ ^ 2 := by
      have hsq : (|vy| - ‖vz‖) ^ 2 ≥ 0 := sq_nonneg _
      have hvy2 : |vy| ^ 2 = vy ^ 2 := sq_abs vy
      nlinarith
    have hcoeff : 0 ≤ 3 * (eps ^ (8 * k))⁻¹ * E * B := by positivity
    have h3 := mul_le_mul_of_nonneg_left hcrossle hcoeff
    have h4 : 6 * (eps ^ (8 * k))⁻¹ * E * B * (|vy| * ‖vz‖) ≤
        3 * (eps ^ (8 * k))⁻¹ * E * B * (vy ^ 2 + ‖vz‖ ^ 2) := by nlinarith [h3]
    have h5 : 3 * (eps ^ (8 * k))⁻¹ * E * B * (vy ^ 2 + ‖vz‖ ^ 2) ≤
        3 * (eps ^ (8 * k))⁻¹ * E * B * (vy ^ 2 + S2) := by
      apply mul_le_mul_of_nonneg_left _ hcoeff
      linarith
    calc 2 * (|deriv (uFac eps r i) u| * |vy|) * |fderiv ℝ b z vz|
        ≤ 2 * ((3 * (eps ^ (8 * k))⁻¹ * E) * |vy|) * (B * ‖vz‖) := hprod
      _ = 6 * (eps ^ (8 * k))⁻¹ * E * B * (|vy| * ‖vz‖) := hcross
      _ ≤ 3 * (eps ^ (8 * k))⁻¹ * E * B * (vy ^ 2 + ‖vz‖ ^ 2) := h4
      _ ≤ 3 * (eps ^ (8 * k))⁻¹ * E * B * (vy ^ 2 + S2) := h5
  have h3 : |uFac eps r i u * ((fderiv ℝ (fderiv ℝ b) z vz) vz)| ≤
      (E * B) * S2 := by
    rw [abs_mul]
    have h := mul_le_mul hu0 (hb2 vz) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hnorm_sq (mul_nonneg hE0 (le_of_lt hB))
    calc |uFac eps r i u| * |(fderiv ℝ (fderiv ℝ b) z vz) vz|
        ≤ E * (B * ‖vz‖ ^ 2) := h
      _ = (E * B) * ‖vz‖ ^ 2 := by ring
      _ ≤ (E * B) * S2 := h2
  have htri : |termL2 (uFac eps r i) b u vy z vz| ≤
      |deriv (deriv (uFac eps r i)) u * vy ^ 2 * b z| +
        |2 * (deriv (uFac eps r i) u * vy) * fderiv ℝ b z vz| +
        |uFac eps r i u * ((fderiv ℝ (fderiv ℝ b) z vz) vz)| := by
    rw [hbdiff]
    have hA := abs_add_le
      (deriv (deriv (uFac eps r i)) u * vy ^ 2 * b z +
        2 * (deriv (uFac eps r i) u * vy) * fderiv ℝ b z vz)
      (uFac eps r i u * ((fderiv ℝ (fderiv ℝ b) z vz) vz))
    have hB := abs_add_le
      (deriv (deriv (uFac eps r i)) u * vy ^ 2 * b z)
      (2 * (deriv (uFac eps r i) u * vy) * fderiv ℝ b z vz)
    linarith
  have hfinal :
      (10 * (eps ^ (12 * k))⁻¹ * E * B) * vy ^ 2 +
        (3 * (eps ^ (8 * k))⁻¹ * E * B) * (vy ^ 2 + S2) +
        (E * B) * S2 =
      (E * ((10 * (eps ^ (12 * k))⁻¹ + 3 * (eps ^ (8 * k))⁻¹) * B)) * vy ^ 2 +
        (E * ((3 * (eps ^ (8 * k))⁻¹ + 1) * B)) * S2 := by ring
  have hRHS : (Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) *
        ((10 * (eps ^ (12 * k))⁻¹ + 3 * (eps ^ (8 * k))⁻¹) * B)) * vy ^ 2 +
      (Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) *
        ((3 * (eps ^ (8 * k))⁻¹ + 1) * B)) *
        (∑ j : Fin s, (vz j) ^ 2) =
      (E * ((10 * (eps ^ (12 * k))⁻¹ + 3 * (eps ^ (8 * k))⁻¹) * B)) * vy ^ 2 +
        (E * ((3 * (eps ^ (8 * k))⁻¹ + 1) * B)) * S2 := rfl
  rw [hRHS]
  calc |termL2 (uFac eps r i) b u vy z vz|
      ≤ |deriv (deriv (uFac eps r i)) u * vy ^ 2 * b z| +
          |2 * (deriv (uFac eps r i) u * vy) * fderiv ℝ b z vz| +
          |uFac eps r i u * ((fderiv ℝ (fderiv ℝ b) z vz) vz)| := htri
    _ ≤ (10 * (eps ^ (12 * k))⁻¹ * E * B) * vy ^ 2 +
          (3 * (eps ^ (8 * k))⁻¹ * E * B) * (vy ^ 2 + S2) +
          (E * B) * S2 := add_le_add (add_le_add h1 h2) h3
    _ = (E * ((10 * (eps ^ (12 * k))⁻¹ + 3 * (eps ^ (8 * k))⁻¹) * B)) * vy ^ 2 +
        (E * ((3 * (eps ^ (8 * k))⁻¹ + 1) * B)) * S2 := hfinal

end GmmUniversal
