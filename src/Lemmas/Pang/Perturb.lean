module

public import Lemmas.Pang.Hessian
public import Lemmas.Pang.Mode
public import Mathlib

@[expose] public section

set_option autoImplicit false
open Set Filter
open scoped Topology

namespace GmmUniversal

lemma S_first_line {s : ℕ} (g : ℕ → GaussianTerm s) (eps : ℝ) (r k : ℕ)
    (heps : 0 < eps) (x v : Vec (s + 1)) :
    fderiv ℝ (Sfun g eps r k) x v =
      ∑ i ∈ Finset.range k,
        ((deriv (uFac eps r i) (x 0) * (v 0)) * (g i).eval (tailVec x) +
          uFac eps r i (x 0) *
            fderiv ℝ (fun z : Vec s => (g i).eval z) (tailVec x) (tailVec v)) := by
  classical
  let y : ℝ := x 0
  let vy : ℝ := v 0
  let z : Vec s := tailVec x
  let vz : Vec s := tailVec v
  let fi : ℕ → ℝ → ℝ := fun i t =>
    uFac eps r i (y + t * vy) * (g i).eval (z + t • vz)
  have hfun : (fun t : ℝ => Sfun g eps r k (x + t • v)) =
      fun t => ∑ i ∈ Finset.range k, fi i t := by
    funext t
    have htail := tailVec_add_smul x v t
    have hcoord : (x + t • v) 0 = y + t * vy := by
      simp [y, vy, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Sfun, fi, htail, hcoord, y, vy, z, vz]
  have hline := hasDerivAt_line (Sfun g eps r k) (S_differentiable g eps r k) x v 0
  have hS : fderiv ℝ (Sfun g eps r k) x v = deriv (fun t : ℝ => Sfun g eps r k (x + t • v)) 0 := by
    simpa using hline.deriv.symm
  rw [hS, hfun, deriv_fun_sum_eq]
  · refine Finset.sum_congr rfl ?_
    intro i hi
    have hz0 : z + (0 : ℝ) • vz = z := by simp
    have hy0 : y + (0 : ℝ) * vy = y := by ring
    have hu0' : HasDerivAt (fun t : ℝ => uFac eps r i (y + t * vy))
        (deriv (uFac eps r i) y * vy) 0 := by
      have h := scalar_line_hasDerivAt (uFac eps r i) (uFac_differentiable eps r i) y vy 0
      simpa [hy0] using h
    have hb0 : HasDerivAt (fun t : ℝ => (g i).eval (z + t • vz))
        (fderiv ℝ (fun z : Vec s => (g i).eval z) z vz) 0 := by
      have h := hasDerivAt_line (fun z : Vec s => (g i).eval z)
        (g_eval_differentiable (g i)) z vz 0
      simpa [hz0] using h
    have hprod := hu0'.mul hb0
    have hprod' : HasDerivAt (fun t : ℝ =>
        uFac eps r i (y + t * vy) * (g i).eval (z + t • vz))
        ((deriv (uFac eps r i) y * vy) * (g i).eval z +
          uFac eps r i y * fderiv ℝ (fun z : Vec s => (g i).eval z) z vz) 0 := by
      simpa [Pi.mul_def] using hprod
    have hder := hprod'.deriv
    simpa [fi, y, vy, z, vz, hy0, hz0, mul_assoc, mul_comm, mul_left_comm] using hder
  · intro i hi
    intro t
    have hu_diff : DifferentiableAt ℝ (fun t : ℝ => uFac eps r i (y + t * vy)) t := by
      have h := scalar_line_hasDerivAt (uFac eps r i) (uFac_differentiable eps r i) y vy t
      exact h.differentiableAt
    have hb_diff : DifferentiableAt ℝ (fun t : ℝ => (g i).eval (z + t • vz)) t :=
      (hasDerivAt_line (fun z : Vec s => (g i).eval z) (g_eval_differentiable (g i)) z vz t).differentiableAt
    exact hu_diff.mul hb_diff

lemma S_hess_line {s : ℕ} (g : ℕ → GaussianTerm s) (eps : ℝ) (r k : ℕ)
    (heps : 0 < eps) (x v : Vec (s + 1)) :
    (fderiv ℝ (fderiv ℝ (Sfun g eps r k)) x v) v =
      ∑ i ∈ Finset.range k,
        termL2 (uFac eps r i) (fun z : Vec s => (g i).eval z)
          (x 0) (v 0) (tailVec x) (tailVec v) := by
  classical
  let y : ℝ := x 0
  let vy : ℝ := v 0
  let z : Vec s := tailVec x
  let vz : Vec s := tailVec v
  let fi : ℕ → ℝ → ℝ := fun i t =>
    uFac eps r i (y + t * vy) * (g i).eval (z + t • vz)
  have hfun : (fun t : ℝ => Sfun g eps r k (x + t • v)) =
      fun t => ∑ i ∈ Finset.range k, fi i t := by
    funext t
    have htail := tailVec_add_smul x v t
    have hcoord : (x + t • v) 0 = y + t * vy := by
      simp [y, vy, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Sfun, fi, htail, hcoord, y, vy, z, vz]
  have hH : deriv (deriv (fun t : ℝ => Sfun g eps r k (x + t • v))) 0 =
      (fderiv ℝ (fderiv ℝ (Sfun g eps r k)) x v) v := by
    have h := line_second_deriv (Sfun g eps r k) (S_differentiable g eps r k)
      (S_fderiv_differentiable g eps r k) x v 0
    simpa using h
  rw [← hH, hfun]
  have hfi_diff : ∀ i ∈ Finset.range k, Differentiable ℝ (fi i) := by
    intro i hi t
    have hu_diff : DifferentiableAt ℝ (fun t : ℝ => uFac eps r i (y + t * vy)) t := by
      have h := scalar_line_hasDerivAt (uFac eps r i) (uFac_differentiable eps r i) y vy t
      exact h.differentiableAt
    have hb_diff : DifferentiableAt ℝ (fun t : ℝ => (g i).eval (z + t • vz)) t :=
      (hasDerivAt_line (fun z : Vec s => (g i).eval z) (g_eval_differentiable (g i)) z vz t).differentiableAt
    exact hu_diff.mul hb_diff
  have hfi2_diff : ∀ i ∈ Finset.range k, Differentiable ℝ (deriv (fi i)) := by
    intro i hi
    have hEq : deriv (fi i) = fun t : ℝ =>
        deriv (uFac eps r i) (y + t * vy) * vy * (g i).eval (z + t • vz) +
          uFac eps r i (y + t * vy) *
            fderiv ℝ (fun z : Vec s => (g i).eval z) (z + t • vz) vz := by
      funext t
      have hu_has : HasDerivAt (fun t : ℝ => uFac eps r i (y + t * vy))
          (deriv (uFac eps r i) (y + t * vy) * vy) t :=
        scalar_line_hasDerivAt (uFac eps r i) (uFac_differentiable eps r i) y vy t
      have hb_has : HasDerivAt (fun t : ℝ => (g i).eval (z + t • vz))
          (fderiv ℝ (fun z : Vec s => (g i).eval z) (z + t • vz) vz) t :=
        hasDerivAt_line (fun z : Vec s => (g i).eval z) (g_eval_differentiable (g i)) z vz t
      have hmul := hu_has.mul hb_has
      have hmul' : HasDerivAt (fun t : ℝ =>
          uFac eps r i (y + t * vy) * (g i).eval (z + t • vz))
          ((deriv (uFac eps r i) (y + t * vy) * vy) * (g i).eval (z + t • vz) +
            uFac eps r i (y + t * vy) *
              fderiv ℝ (fun z : Vec s => (g i).eval z) (z + t • vz) vz) t := by
        simpa [Pi.mul_def] using hmul
      exact hmul'.deriv
    rw [hEq]
    have hd1 : Differentiable ℝ (fun t : ℝ => deriv (uFac eps r i) (y + t * vy) * vy) := by
      intro t
      have h := scalar_line_hasDerivAt (deriv (uFac eps r i))
        (uFac_deriv_differentiable eps heps r i) y vy t
      exact h.differentiableAt.mul_const vy
    have hb_diff : Differentiable ℝ (fun t : ℝ => (g i).eval (z + t • vz)) :=
      fun t => (hasDerivAt_line (fun z : Vec s => (g i).eval z)
        (g_eval_differentiable (g i)) z vz t).differentiableAt
    have hu_diff : Differentiable ℝ (fun t : ℝ => uFac eps r i (y + t • vy)) :=
      fun t => (scalar_line_hasDerivAt (uFac eps r i) (uFac_differentiable eps r i) y vy t).differentiableAt
    have hd2 : Differentiable ℝ (fun t : ℝ =>
        fderiv ℝ (fun z : Vec s => (g i).eval z) (z + t • vz) vz) :=
      fun t => (hasDerivAt_line_grad (fun z : Vec s => (g i).eval z)
        (g_eval_fderiv_differentiable (g i)) z vz t).differentiableAt
    intro t
    exact (hd1 t).mul (hb_diff t) |>.add ((hu_diff t).mul (hd2 t))
  have hderiv_fun : deriv (deriv (fun t : ℝ => ∑ i ∈ Finset.range k, fi i t)) =
      fun t => ∑ i ∈ Finset.range k, deriv (deriv (fi i)) t :=
    deriv_deriv_sum_eq (Finset.range k) fi hfi_diff hfi2_diff
  rw [hderiv_fun]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hz0 : z + (0 : ℝ) • vz = z := by simp
  have hy0 : y + (0 : ℝ) * vy = y := by ring
  have h := product_line_second_l2 (uFac eps r i) (fun z : Vec s => (g i).eval z)
    (uFac_differentiable eps r i) (uFac_deriv_differentiable eps heps r i)
    (g_eval_differentiable (g i)) (g_eval_fderiv_differentiable (g i)) y vy z vz
  have hfi_eq : fi i = fun t : ℝ =>
      uFac eps r i (y + t * vy) * (g i).eval (z + t • vz) := rfl
  simpa [hfi_eq, fi, y, vy, z, vz, hy0, hz0] using h

end GmmUniversal
