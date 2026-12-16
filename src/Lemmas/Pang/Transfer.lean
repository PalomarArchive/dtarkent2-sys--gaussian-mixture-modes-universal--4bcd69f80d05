module

public import Lemmas.Defs
public import Lemmas.Pang.LineProd
public import Mathlib

@[expose] public section

set_option autoImplicit false
open Set Filter

namespace GmmUniversal

lemma product_line_first_deriv {s : ℕ} (a : ℝ → ℝ) (b : Vec s → ℝ)
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b)
    (y vy : ℝ) (z vz : Vec s) :
    deriv (fun t : ℝ => a (y + t * vy) * b (z + t • vz)) 0 =
      (deriv a y * vy) * b z + a y * (fderiv ℝ b z vz) := by
  classical
  let A0 : ℝ → ℝ := fun t => a (y + t * vy)
  let A1 : ℝ → ℝ := fun t => deriv a (y + t * vy) * vy
  let B0 : ℝ → ℝ := fun t => b (z + t • vz)
  let B1 : ℝ → ℝ := fun t => fderiv ℝ b (z + t • vz) vz
  have hA0 : HasDerivAt A0 (A1 0) 0 := by
    simpa [A0, A1] using scalar_line_hasDerivAt a ha y vy 0
  have hB0 : HasDerivAt B0 (B1 0) 0 := by
    simpa [B0, B1] using hasDerivAt_line b hb z vz 0
  have hprod := hA0.mul hB0
  have hprod' : HasDerivAt (fun t => A0 t * B0 t)
      (A1 0 * B0 0 + A0 0 * B1 0) 0 := by
    convert hprod using 1
  have hfun : (fun t : ℝ => a (y + t * vy) * b (z + t • vz)) =
      fun t => A0 t * B0 t := by
    funext t; simp [A0, B0]
  have hval : A1 0 * B0 0 + A0 0 * B1 0 =
      (deriv a y * vy) * b z + a y * (fderiv ℝ b z vz) := by
    simp only [A0, A1, B0, B1]
    simp
  rw [← hfun, hval] at hprod'
  exact hprod'.deriv

lemma isNondegMode_affine_preimage {n : ℕ}
    (L : Vec n ≃L[ℝ] Vec n) (c : Vec n) (f : Vec n → ℝ)
    (hf : ContDiff ℝ 2 f) {y0 : Vec n} (h : IsNondegMode f y0) :
    IsNondegMode (fun x => f (L.symm (x - c))) (c + L y0) := by
  classical
  let Ls : Vec n →L[ℝ] Vec n := L.symm.toContinuousLinearMap
  let x0 : Vec n := c + L y0
  let φ : Vec n → Vec n := fun x => L.symm (x - c)
  let U : Vec n → ℝ := fun x => f (L.symm (x - c))
  change IsNondegMode U x0
  have hφ0 : φ x0 = y0 := by
    simp only [φ, x0]
    have hx : (c + L y0) - c = L y0 := by abel
    rw [hx]
    exact L.symm_apply_apply y0
  have hφ_deriv : ∀ x, HasFDerivAt φ Ls x := by
    intro x
    have hsub : HasFDerivAt (fun x : Vec n => x - c)
        (ContinuousLinearMap.id ℝ (Vec n)) x :=
      (hasFDerivAt_id x).sub_const c
    have hcomp := Ls.hasFDerivAt.comp x hsub
    have hfun : (Ls ∘ fun x : Vec n => x - c) = φ := by
      funext y
      rfl
    rw [hfun] at hcomp
    simpa using hcomp
  have hU_cont : ContDiff ℝ 2 U := by
    have hφ_cont : ContDiff ℝ 2 φ := by
      have h1 : ContDiff ℝ 2 (fun x : Vec n => x - c) := by fun_prop
      have h2 : ContDiff ℝ 2 (Ls : Vec n → Vec n) := Ls.contDiff
      have hcomp := h2.comp h1
      have hfun : (Ls ∘ fun x : Vec n => x - c) = φ := by
        funext y; rfl
      rw [hfun] at hcomp
      exact hcomp
    have hUeq : (f ∘ φ) = U := rfl
    rw [← hUeq]
    exact hf.comp hφ_cont
  have hU_diff : DifferentiableAt ℝ U x0 := by
    have hd : Differentiable ℝ U := hU_cont.differentiable (by norm_num)
    exact hd x0
  have hU_fderiv : fderiv ℝ U x0 = 0 := by
    have hfy : HasFDerivAt f (fderiv ℝ f (φ x0)) (φ x0) :=
      (hf.differentiable (by norm_num) (φ x0)).hasFDerivAt
    have hcomp := hfy.comp x0 (hφ_deriv x0)
    have hfun : (f ∘ φ) = U := rfl
    rw [hfun] at hcomp
    have hzero : fderiv ℝ f (φ x0) = 0 := by
      rw [hφ0]
      exact h.2.1
    have hderiv_eq : fderiv ℝ U x0 = (fderiv ℝ f (φ x0)).comp Ls :=
      hcomp.fderiv
    rw [hderiv_eq, hzero]
    simp
  have hU_fderiv_diff : DifferentiableAt ℝ (fderiv ℝ U) x0 := by
    have hfderiv_cont : ContDiff ℝ 1 (fderiv ℝ U) :=
      hU_cont.fderiv_right (m := 1) (by norm_num)
    exact (hfderiv_cont.differentiable (by norm_num)) x0
  refine ⟨hU_diff, hU_fderiv, hU_fderiv_diff, ?_⟩
  intro v hv
  let w : Vec n := L.symm v
  have hwne : w ≠ 0 := by
    intro hw
    apply hv
    have hw' : L.symm v = 0 := hw
    have hL := congr_arg L hw'
    simpa [Ls] using hL
  have hU_diff' : Differentiable ℝ U := hU_cont.differentiable (by norm_num)
  have hU2 : Differentiable ℝ (fderiv ℝ U) := by
    have hc : ContDiff ℝ 1 (fderiv ℝ U) := hU_cont.fderiv_right (m := 1) (by norm_num)
    exact hc.differentiable (by norm_num)
  have hf_diff' : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (fderiv ℝ f) := by
    have hc : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
    exact hc.differentiable (by norm_num)
  have hhessU : (fderiv ℝ (fderiv ℝ U) x0 v) v =
      deriv (deriv (fun t : ℝ => U (x0 + t • v))) 0 := by
    have h0 : x0 + (0 : ℝ) • v = x0 := by simp
    have := (line_second_deriv U hU_diff' hU2 x0 v 0).symm
    simpa [h0] using this
  have hhessf : (fderiv ℝ (fderiv ℝ f) y0 w) w =
      deriv (deriv (fun t : ℝ => f (y0 + t • w))) 0 := by
    have h0 : y0 + (0 : ℝ) • w = y0 := by simp
    have := (line_second_deriv f hf_diff' hf2 y0 w 0).symm
    simpa [h0] using this
  have hline : (fun t : ℝ => U (x0 + t • v)) =
      fun t : ℝ => f (y0 + t • w) := by
    funext t
    have harg : x0 + t • v - c = L y0 + t • v := by
      simp only [x0]
      abel
    have h1 : U (x0 + t • v) = f (L.symm (L y0 + t • v)) := by
      simp only [U, harg]
    rw [h1]
    congr 1
    calc L.symm (L y0 + t • v) = Ls (L y0 + t • v) := by rfl
      _ = Ls (L y0) + Ls (t • v) := by rw [map_add]
      _ = y0 + t • Ls v := by
          rw [map_smul]
          congr 1
          change L.symm (L y0) = y0
          exact L.symm_apply_apply y0
      _ = y0 + t • w := by rfl
  rw [hhessU, hline, ← hhessf]
  exact h.2.2.2 w hwne

end GmmUniversal
