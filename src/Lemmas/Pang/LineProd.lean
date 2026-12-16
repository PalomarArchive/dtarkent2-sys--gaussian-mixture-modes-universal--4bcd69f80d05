module

public import Lemmas.Defs
public import Lemmas.Pang.Persist
public import Mathlib

@[expose] public section

set_option autoImplicit false
open Set Filter

namespace GmmUniversal

lemma fderiv_real_apply (a : ℝ → ℝ) (y vy : ℝ) :
    fderiv ℝ a y vy = deriv a y * vy := by
  have h := fderiv_apply_one_eq_deriv (f := a) (x := y)
  calc fderiv ℝ a y vy = fderiv ℝ a y (vy • (1 : ℝ)) := by
        rw [smul_eq_mul, mul_one]
    _ = vy • (fderiv ℝ a y 1) := by rw [map_smul]
    _ = vy * deriv a y := by rw [h]; simp [smul_eq_mul]
    _ = deriv a y * vy := by ring

lemma scalar_line_hasDerivAt (a : ℝ → ℝ) (ha : Differentiable ℝ a)
    (y vy t : ℝ) :
    HasDerivAt (fun s : ℝ => a (y + s * vy)) (deriv a (y + t * vy) * vy) t := by
  have hlin : HasDerivAt (fun s : ℝ => y + s * vy) vy t := by
    have h1 : HasDerivAt (fun s : ℝ => s * vy) vy t := by
      simpa using (hasDerivAt_id t).mul_const vy
    simpa using h1.const_add y
  have hcomp := (ha (y + t * vy)).hasDerivAt.comp t hlin
  have hfun : (a ∘ fun s : ℝ => y + s * vy) = fun s : ℝ => a (y + s * vy) := rfl
  rw [hfun] at hcomp
  simpa [mul_comm] using hcomp

lemma scalar_line_deriv_hasDerivAt (a : ℝ → ℝ)
    (ha2 : Differentiable ℝ (deriv a)) (y vy t : ℝ) :
    HasDerivAt (fun s : ℝ => deriv a (y + s * vy))
      (deriv (deriv a) (y + t * vy) * vy) t := by
  have hlin : HasDerivAt (fun s : ℝ => y + s * vy) vy t := by
    have h1 : HasDerivAt (fun s : ℝ => s * vy) vy t := by
      simpa using (hasDerivAt_id t).mul_const vy
    simpa using h1.const_add y
  have hcomp := (ha2 (y + t * vy)).hasDerivAt.comp t hlin
  have hfun : (deriv a ∘ fun s : ℝ => y + s * vy) =
      fun s : ℝ => deriv a (y + s * vy) := rfl
  rw [hfun] at hcomp
  simpa [mul_comm] using hcomp

lemma product_line_second_deriv {s : ℕ} (a : ℝ → ℝ) (b : Vec s → ℝ)
    (ha : Differentiable ℝ a) (ha2 : Differentiable ℝ (deriv a))
    (hb : Differentiable ℝ b) (hb2 : Differentiable ℝ (fderiv ℝ b))
    (y vy : ℝ) (z vz : Vec s) :
    deriv (deriv (fun t : ℝ => a (y + t * vy) * b (z + t • vz))) 0 =
      deriv (deriv a) y * vy ^ 2 * b z
        + 2 * (deriv a y * vy) * (fderiv ℝ b z vz)
        + a y * ((fderiv ℝ (fderiv ℝ b) z vz) vz) := by
  classical
  let A0 : ℝ → ℝ := fun t => a (y + t * vy)
  let A1 : ℝ → ℝ := fun t => deriv a (y + t * vy) * vy
  let A2 : ℝ → ℝ := fun t => deriv (deriv a) (y + t * vy) * vy ^ 2
  let B0 : ℝ → ℝ := fun t => b (z + t • vz)
  let B1 : ℝ → ℝ := fun t => fderiv ℝ b (z + t • vz) vz
  let B2 : ℝ → ℝ := fun t => (fderiv ℝ (fderiv ℝ b) (z + t • vz) vz) vz
  have hA0 : ∀ t, HasDerivAt A0 (A1 t) t := by
    intro t
    have h := scalar_line_hasDerivAt a ha y vy t
    simpa [A0, A1] using h
  have hA1 : ∀ t, HasDerivAt A1 (A2 t) t := by
    intro t
    have hder := scalar_line_deriv_hasDerivAt a ha2 y vy t
    have h := hder.mul_const vy
    have hval : deriv (deriv a) (y + t * vy) * vy * vy =
        deriv (deriv a) (y + t * vy) * vy ^ 2 := by ring
    have hfun : (fun s : ℝ => deriv a (y + s * vy) * vy) = A1 := by
      funext s; simp [A1]
    rw [hfun, hval] at h
    simpa [A2] using h
  have hB0 : ∀ t, HasDerivAt B0 (B1 t) t := by
    intro t
    have h := hasDerivAt_line b hb z vz t
    simpa [B0, B1] using h
  have hB1 : ∀ t, HasDerivAt B1 (B2 t) t := by
    intro t
    have h := hasDerivAt_line_grad b hb2 z vz t
    simpa [B1, B2] using h
  have hP : ∀ t, HasDerivAt (fun t => A0 t * B0 t)
      (A1 t * B0 t + A0 t * B1 t) t := by
    intro t
    exact (hA0 t).mul (hB0 t)
  have hP' : ∀ t, HasDerivAt (fun t => A1 t * B0 t + A0 t * B1 t)
      (A2 t * B0 t + A1 t * B1 t + (A1 t * B1 t + A0 t * B2 t)) t := by
    intro t
    have h1 := (hA1 t).mul (hB0 t)
    have h2 := (hA0 t).mul (hB1 t)
    exact h1.add h2
  have hderivP : deriv (fun t => A0 t * B0 t) =
      fun t => A1 t * B0 t + A0 t * B1 t := by
    funext t
    exact (hP t).deriv
  have hderivP' : deriv (deriv (fun t => A0 t * B0 t)) 0 =
      A2 0 * B0 0 + A1 0 * B1 0 + (A1 0 * B1 0 + A0 0 * B2 0) := by
    rw [hderivP]
    exact (hP' 0).deriv
  have hfun : (fun t : ℝ => a (y + t * vy) * b (z + t • vz)) =
      fun t => A0 t * B0 t := by
    funext t; simp [A0, B0]
  rw [hfun, hderivP']
  simp only [A0, A1, A2, B0, B1, B2]
  have hzero : y + (0 : ℝ) * vy = y := by ring
  have hzero2 : z + (0 : ℝ) • vz = z := by simp
  simp only [hzero, hzero2]
  ring

end GmmUniversal
