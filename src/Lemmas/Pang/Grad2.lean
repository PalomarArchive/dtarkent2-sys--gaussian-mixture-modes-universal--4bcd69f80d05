module

public import Lemmas.Pang.Grad
public import Mathlib

@[expose] public section

set_option autoImplicit false
open Set Filter
open scoped Topology

namespace GmmUniversal

lemma S_gradient_bound {s : ℕ} (g : ℕ → GaussianTerm s) (r k : ℕ) (hrk : r < k)
    (z0 : Vec s) (hz : IsNondegMode (Pfun g (r + 1)) z0)
    (eps B : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1 / 2) (hB : 0 < B)
    (hEval : ∀ i < k, |(g i).eval z0| ≤ B)
    (hLin : ∀ i < k, ∀ v : Vec s,
      |fderiv ℝ (fun w : Vec s => (g i).eval w) z0 v| ≤ B * ‖v‖)
    (bu bz : ℝ) (hbu : 0 ≤ bu) (hbz : 0 ≤ bz) :
    ∀ h : Vec (s + 1), |h 0| ≤ bu → (∀ j : Fin s, |h j.succ| ≤ bz) →
      |fderiv ℝ (Sfun g eps r k) (Fin.cons (0 : ℝ) z0) h| ≤
        (2 * eps ^ 5 * (k : ℝ) * B +
            3 * (k : ℝ) * B * (eps ^ (8 * k))⁻¹ *
              Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹)) * bu +
          (2 * eps ^ 2 * (k : ℝ) * B +
            (k : ℝ) * B * Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹)) * bz := by
  classical
  intro h hh0 hhtail
  let x0 : Vec (s + 1) := Fin.cons (0 : ℝ) z0
  have hx0_tail : tailVec x0 = z0 := tailVec_cons_zero z0
  have hx0_zero : x0 0 = 0 := cons_zero_zero z0
  let hz0 : Vec s := tailVec h
  let U : ℝ := ∑ i ∈ Finset.range k, deriv (uFac eps r i) 0 * (g i).eval z0
  let Z : ℝ := ∑ i ∈ Finset.range k, uFac eps r i 0 *
    fderiv ℝ (fun w : Vec s => (g i).eval w) z0 hz0
  have hdecomp : fderiv ℝ (Sfun g eps r k) x0 h = h 0 * U + Z := by
    rw [S_first_line g eps r k heps x0 h]
    simp only [x0, hx0_zero, hx0_tail]
    have hsum : (∑ i ∈ Finset.range k,
        ((deriv (uFac eps r i) 0 * h 0) * (g i).eval z0 +
          uFac eps r i 0 *
            fderiv ℝ (fun z : Vec s => (g i).eval z) z0 hz0)) =
        h 0 * U + Z := by
      dsimp [U, Z]
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro i hi
      ring
    exact hsum
  change |fderiv ℝ (Sfun g eps r k) x0 h| ≤
    (2 * eps ^ 5 * (k : ℝ) * B +
        3 * (k : ℝ) * B * (eps ^ (8 * k))⁻¹ *
          Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹)) * bu +
      (2 * eps ^ 2 * (k : ℝ) * B +
        (k : ℝ) * B * Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹)) * bz
  rw [hdecomp]
  have htri := abs_add_le (h 0 * U) Z
  have hU_bound := S_grad_U_bound g r k hrk z0 eps B heps heps1 hB hEval
  have hZ_bound := S_grad_Z_bound g r k hrk z0 hz eps B bz heps heps1 hB hbz hLin h hhtail
  have hUabs : |h 0 * U| ≤ bu * |U| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hh0 (abs_nonneg _)
  have hU2 : bu * |U| ≤ bu * (2 * eps ^ 5 * (k : ℝ) * B +
      3 * (k : ℝ) * B * (eps ^ (8 * k))⁻¹ *
        Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹)) :=
    mul_le_mul_of_nonneg_left hU_bound hbu
  have hZ2 : |Z| ≤ (2 * eps ^ 2 * (k : ℝ) * B +
      (k : ℝ) * B * Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹)) * bz := by
    dsimp [Z, hz0]
    exact hZ_bound
  have hsumle : |h 0 * U| + |Z| ≤
      bu * (2 * eps ^ 5 * (k : ℝ) * B +
        3 * (k : ℝ) * B * (eps ^ (8 * k))⁻¹ *
          Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹)) +
        (2 * eps ^ 2 * (k : ℝ) * B +
          (k : ℝ) * B * Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹)) * bz :=
    add_le_add (le_trans hUabs hU2) hZ2
  have htarget : bu * (2 * eps ^ 5 * (k : ℝ) * B +
        3 * (k : ℝ) * B * (eps ^ (8 * k))⁻¹ *
          Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹)) +
        (2 * eps ^ 2 * (k : ℝ) * B +
          (k : ℝ) * B * Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹)) * bz =
      (2 * eps ^ 5 * (k : ℝ) * B +
            3 * (k : ℝ) * B * (eps ^ (8 * k))⁻¹ *
              Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹)) * bu +
          (2 * eps ^ 2 * (k : ℝ) * B +
            (k : ℝ) * B * Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹)) * bz := by ring
  rw [← htarget]
  exact le_trans htri hsumle

end GmmUniversal
