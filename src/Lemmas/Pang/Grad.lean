module

public import Lemmas.Pang.Bounds
public import Mathlib

@[expose] public section

set_option autoImplicit false
open Set Filter
open scoped Topology

namespace GmmUniversal

lemma uFac_zero_eq_one (eps : ℝ) (heps : 0 < eps) (r : ℕ) :
    uFac eps r r 0 = 1 := by
  rw [uFac_eq_r eps heps r 0]
  simp

lemma uFac_deriv_zero_r (eps : ℝ) (heps : 0 < eps) (r : ℕ) :
    deriv (uFac eps r r) 0 = 0 := by
  have h := congr_fun (uFac_deriv_eq eps heps r r) 0
  rw [h]
  simp

lemma S_grad_U_bound {s : ℕ} (g : ℕ → GaussianTerm s) (r k : ℕ) (hrk : r < k)
    (z0 : Vec s) (eps B : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1 / 2) (hB : 0 < B)
    (hEval : ∀ i < k, |(g i).eval z0| ≤ B) :
    |∑ i ∈ Finset.range k, deriv (uFac eps r i) 0 * (g i).eval z0| ≤
      2 * eps ^ 5 * (k : ℝ) * B +
        3 * (k : ℝ) * B * (eps ^ (8 * k))⁻¹ *
          Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) := by
  classical
  let E : ℝ := Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹)
  have hEpos : 0 < E := Real.exp_pos _
  have heps_le1 : eps ≤ 1 := by linarith
  have hterm : ∀ i ∈ Finset.range k,
      |deriv (uFac eps r i) 0 * (g i).eval z0| ≤
        2 * eps ^ 5 * B + 3 * B * (eps ^ (8 * k))⁻¹ * E := by
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    have hbi : |(g i).eval z0| ≤ B := hEval i hik
    rw [abs_mul]
    by_cases hir : i < r
    · have hd : |deriv (uFac eps r i) 0| ≤ 2 * eps ^ 5 :=
        uFac_lt_deriv_bound eps heps heps1 r i hir 0 (by norm_num)
      have hprod : |deriv (uFac eps r i) 0| * |(g i).eval z0| ≤
          (2 * eps ^ 5) * B :=
        mul_le_mul hd hbi (abs_nonneg _) (by positivity)
      have hnonneg : 0 ≤ 3 * B * (eps ^ (8 * k))⁻¹ * E := by positivity
      linarith
    · by_cases hieq : i = r
      · subst hieq
        rw [uFac_deriv_zero_r eps heps i]
        simp only [zero_mul, abs_zero]
        have hnonneg1 : 0 ≤ 2 * eps ^ 5 * B := by positivity
        have hnonneg2 : 0 ≤ 3 * B * (eps ^ (8 * k))⁻¹ * E := by positivity
        linarith
      · have hri : r < i := Nat.lt_of_le_of_ne (le_of_not_gt hir) (Ne.symm hieq)
        have hd : |deriv (uFac eps r i) 0| ≤
            3 * (eps ^ (8 * i))⁻¹ * E :=
          uFac_gt_deriv_bound eps heps heps1 r i hri 0 (by norm_num)
        have hpow_le : eps ^ (8 * k) ≤ eps ^ (8 * i) := by
          apply pow_le_pow_of_le_one (le_of_lt heps) heps_le1
          omega
        have hinv_le : (eps ^ (8 * i))⁻¹ ≤ (eps ^ (8 * k))⁻¹ :=
          (inv_le_inv₀ (pow_pos heps _) (pow_pos heps _)).2 hpow_le
        have hd2 : |deriv (uFac eps r i) 0| ≤ 3 * (eps ^ (8 * k))⁻¹ * E :=
          le_trans hd (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hinv_le (by norm_num)) (le_of_lt hEpos))
        have hprod : |deriv (uFac eps r i) 0| * |(g i).eval z0| ≤
            (3 * (eps ^ (8 * k))⁻¹ * E) * B :=
          mul_le_mul hd2 hbi (abs_nonneg _) (by positivity)
        have hnonneg1 : 0 ≤ 2 * eps ^ 5 * B := by positivity
        have hrewrite : (3 * (eps ^ (8 * k))⁻¹ * E) * B =
            3 * B * (eps ^ (8 * k))⁻¹ * E := by ring
        linarith
  have hsum := Finset.abs_sum_le_sum_abs
    (fun i => deriv (uFac eps r i) 0 * (g i).eval z0) (Finset.range k)
  have hsumbound := Finset.sum_le_sum hterm
  calc |∑ i ∈ Finset.range k, deriv (uFac eps r i) 0 * (g i).eval z0|
      ≤ ∑ i ∈ Finset.range k, |deriv (uFac eps r i) 0 * (g i).eval z0| := hsum
    _ ≤ ∑ i ∈ Finset.range k,
          (2 * eps ^ 5 * B + 3 * B * (eps ^ (8 * k))⁻¹ * E) := hsumbound
    _ = (2 * eps ^ 5 * (k : ℝ) * B +
          3 * (k : ℝ) * B * (eps ^ (8 * k))⁻¹ * E) := by
        simp; ring
    _ = (2 * eps ^ 5 * (k : ℝ) * B +
          3 * (k : ℝ) * B * (eps ^ (8 * k))⁻¹ *
            Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹)) := by
        simp [E]

lemma S_grad_Z_bound {s : ℕ} (g : ℕ → GaussianTerm s) (r k : ℕ) (hrk : r < k)
    (z0 : Vec s) (hz : IsNondegMode (Pfun g (r + 1)) z0)
    (eps B bz : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1 / 2) (hB : 0 < B)
    (hbz : 0 ≤ bz)
    (hLin : ∀ i < k, ∀ v : Vec s,
      |fderiv ℝ (fun w : Vec s => (g i).eval w) z0 v| ≤ B * ‖v‖)
    (h : Vec (s + 1)) (hh : ∀ j : Fin s, |h j.succ| ≤ bz) :
    |∑ i ∈ Finset.range k, uFac eps r i 0 *
        fderiv ℝ (fun w : Vec s => (g i).eval w) z0 (tailVec h)| ≤
      (2 * eps ^ 2 * (k : ℝ) * B +
        (k : ℝ) * B * Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹)) * bz := by
  classical
  let hz0 : Vec s := tailVec h
  have hnorm_hz : ‖hz0‖ ≤ bz :=
    (pi_norm_le_iff_of_nonneg hbz).2 (fun j => by
      have := hh j
      simpa [hz0, tailVec, Real.norm_eq_abs] using this)
  let b : ℕ → Vec s → ℝ := fun i w => (g i).eval w
  let D : ℕ → ℝ := fun i => fderiv ℝ (b i) z0 hz0
  let E : ℝ := Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹)
  have hEpos : 0 < E := Real.exp_pos _
  have hPzero : fderiv ℝ (Pfun g (r + 1)) z0 hz0 = 0 := by
    rw [hz.2.1]; simp
  have hsumD : (∑ i ∈ Finset.range (r + 1), D i) = 0 := by
    have hP := Pfun_fderiv_apply g (r + 1) z0 hz0
    rw [← hP]
    exact hPzero
  have hDb : ∀ i < k, |D i| ≤ B * bz := by
    intro i hik
    have hlin := hLin i hik hz0
    have hnorm := mul_le_mul_of_nonneg_left hnorm_hz (le_of_lt hB)
    exact le_trans hlin hnorm
  let f : ℕ → ℝ := fun i => uFac eps r i 0 * D i
  let m : ℕ := k - (r + 1)
  have hr1 : r + 1 ≤ k := Nat.succ_le_of_lt hrk
  have hm : (r + 1) + m = k := Nat.add_sub_of_le hr1
  have hsplitk : (∑ i ∈ Finset.range k, f i) =
      (∑ i ∈ Finset.range (r + 1), f i) +
        ∑ j ∈ Finset.range m, f (r + 1 + j) := by
    rw [← hm]
    exact Finset.sum_range_add f (r + 1) m
  have hsplitr : (∑ i ∈ Finset.range (r + 1), f i) =
      (∑ i ∈ Finset.range r, f i) + f r := by
    rw [Finset.sum_range_succ]
  have hsumR : (∑ i ∈ Finset.range r, f i) =
      (∑ i ∈ Finset.range r, (uFac eps r i 0 - 1) * D i) +
        ∑ i ∈ Finset.range r, D i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi; dsimp [f]; ring
  have hPsum : (∑ i ∈ Finset.range r, D i) + D r = 0 := by
    rw [← Finset.sum_range_succ]
    exact hsumD
  have hfr : f r = D r := by
    dsimp [f]
    rw [uFac_zero_eq_one eps heps r]
    ring
  have hZeq : (∑ i ∈ Finset.range k, f i) =
      (∑ i ∈ Finset.range r, (uFac eps r i 0 - 1) * D i) +
        (∑ j ∈ Finset.range m, uFac eps r (r + 1 + j) 0 * D (r + 1 + j)) := by
    rw [hsplitk, hsplitr, hsumR, hfr]
    have htail : (∑ j ∈ Finset.range m, f (r + 1 + j)) =
        ∑ j ∈ Finset.range m, uFac eps r (r + 1 + j) 0 * D (r + 1 + j) := rfl
    rw [htail]
    calc (∑ i ∈ Finset.range r, (uFac eps r i 0 - 1) * D i) +
          ∑ i ∈ Finset.range r, D i + D r +
          ∑ j ∈ Finset.range m, uFac eps r (r + 1 + j) 0 * D (r + 1 + j)
        = (∑ i ∈ Finset.range r, (uFac eps r i 0 - 1) * D i) +
            ((∑ i ∈ Finset.range r, D i) + D r) +
            ∑ j ∈ Finset.range m, uFac eps r (r + 1 + j) 0 * D (r + 1 + j) := by ring
      _ = (∑ i ∈ Finset.range r, (uFac eps r i 0 - 1) * D i) +
            ∑ j ∈ Finset.range m, uFac eps r (r + 1 + j) 0 * D (r + 1 + j) := by
          rw [hPsum]; ring
  have hboundR : |∑ i ∈ Finset.range r, (uFac eps r i 0 - 1) * D i| ≤
      (r : ℝ) * (2 * eps ^ 2 * (B * bz)) := by
    calc |∑ i ∈ Finset.range r, (uFac eps r i 0 - 1) * D i|
        ≤ ∑ i ∈ Finset.range r, |(uFac eps r i 0 - 1) * D i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range r, (2 * eps ^ 2) * (B * bz) := by
          refine Finset.sum_le_sum ?_
          intro i hi
          have hir : i < r := Finset.mem_range.mp hi
          have hik : i < k := lt_trans hir hrk
          rw [abs_mul]
          have hu : |uFac eps r i 0 - 1| ≤ 2 * eps ^ 2 :=
            uFac_lt_close_one eps heps heps1 r i hir 0 (by norm_num)
          have hd : |D i| ≤ B * bz := hDb i hik
          exact mul_le_mul hu hd (abs_nonneg _) (by positivity)
      _ = (r : ℝ) * (2 * eps ^ 2 * (B * bz)) := by simp
  have hboundTail :
      |∑ j ∈ Finset.range m, uFac eps r (r + 1 + j) 0 * D (r + 1 + j)| ≤
        (m : ℝ) * (E * (B * bz)) := by
    calc |∑ j ∈ Finset.range m,
          uFac eps r (r + 1 + j) 0 * D (r + 1 + j)|
        ≤ ∑ j ∈ Finset.range m,
            |uFac eps r (r + 1 + j) 0 * D (r + 1 + j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range m, E * (B * bz) := by
          refine Finset.sum_le_sum ?_
          intro j hj
          have hjm : j < m := Finset.mem_range.mp hj
          have hij : r + 1 + j < k := by
            have : r + 1 + j < r + 1 + m := by omega
            rw [hm] at this
            exact this
          rw [abs_mul]
          have hri : r < r + 1 + j := by omega
          have hupper := uFac_gt_bound eps heps heps1 r (r + 1 + j) hri 0 (by norm_num)
          have hu_pos : 0 < uFac eps r (r + 1 + j) 0 :=
            Real.exp_pos _
          have huabs : |uFac eps r (r + 1 + j) 0| ≤ E := by
            rw [abs_of_pos hu_pos]; exact hupper
          have hd : |D (r + 1 + j)| ≤ B * bz := hDb (r + 1 + j) hij
          exact mul_le_mul huabs hd (abs_nonneg _) (by positivity)
      _ = (m : ℝ) * (E * (B * bz)) := by simp
  have hr_le_k : (r : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_of_lt hrk)
  have hm_le_k : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hc1_nonneg : 0 ≤ 2 * eps ^ 2 * (B * bz) := by positivity
  have hc2_nonneg : 0 ≤ E * (B * bz) := by positivity
  have hRle : (r : ℝ) * (2 * eps ^ 2 * (B * bz)) ≤
      (k : ℝ) * (2 * eps ^ 2 * (B * bz)) :=
    mul_le_mul_of_nonneg_right hr_le_k hc1_nonneg
  have hTle : (m : ℝ) * (E * (B * bz)) ≤ (k : ℝ) * (E * (B * bz)) :=
    mul_le_mul_of_nonneg_right hm_le_k hc2_nonneg
  rw [show (∑ i ∈ Finset.range k, uFac eps r i 0 *
        fderiv ℝ (fun w : Vec s => (g i).eval w) z0 (tailVec h)) =
      ∑ i ∈ Finset.range k, f i from rfl, hZeq]
  have htri' : |(∑ i ∈ Finset.range r, (uFac eps r i 0 - 1) * D i) +
      ∑ j ∈ Finset.range m, uFac eps r (r + 1 + j) 0 * D (r + 1 + j)| ≤
      |∑ i ∈ Finset.range r, (uFac eps r i 0 - 1) * D i| +
        |∑ j ∈ Finset.range m, uFac eps r (r + 1 + j) 0 * D (r + 1 + j)| :=
    abs_add_le _ _
  have hsum_bound := add_le_add (le_trans hboundR hRle) (le_trans hboundTail hTle)
  have hfinal : (k : ℝ) * (2 * eps ^ 2 * (B * bz)) +
      (k : ℝ) * (E * (B * bz)) =
      (2 * eps ^ 2 * (k : ℝ) * B +
        (k : ℝ) * B * Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹)) * bz := by
    simp [E]
    ring_nf
  linarith

end GmmUniversal
