module

public import Lemmas.Defs
public import Lemmas.Planar.Defs
public import Lemmas.Planar.RidgeDefs
public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace GmmUniversal

noncomputable def linForm (c : Fin 3) : Vec 2 →L[ℝ] ℝ :=
  ∑ j : Fin 2, (dirn c j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j

theorem linForm_apply (c : Fin 3) (v : Vec 2) : linForm c v = dot2 (dirn c) v := by
  simp [linForm, dot2, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]

theorem ridgeRes_hasFDerivAt (c : Fin 3) (i : ℤ) (x : Vec 2) :
    HasFDerivAt (ridgeRes c i) (linForm c) x := by
  have h := (ContinuousLinearMap.hasFDerivAt (linForm c) (x := x)).sub_const (ridgeOff c i)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards with y
  simp [ridgeRes, linForm_apply]

theorem gf_hasDerivAt (s : ℝ) : HasDerivAt gf (-(s) * gf s) s := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have h2 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-s) s := by
    have h := h1.neg.div_const 2
    convert h using 1
    ring
  have h3 := h2.exp
  convert h3 using 1
  · ext t
    simp [gf]
  · simp [gf]
    ring

theorem gf_mul_neg_hasDerivAt (s : ℝ) :
    HasDerivAt (fun t : ℝ => -t * gf t) (((s ^ 2 - 1) * gf s)) s := by
  have hid : HasDerivAt (fun t : ℝ => -t) (-1 : ℝ) s := by
    convert (hasDerivAt_id s).neg using 1
    ext t
    simp
  have h := hid.mul (gf_hasDerivAt s)
  convert h using 1
  ring

theorem gf_grad_abs_le (s : ℝ) : |s * gf s| ≤ 1 := by
  have hpos : 0 < gf s := Real.exp_pos _
  rw [abs_mul, abs_of_pos hpos]
  have hexp : 1 + s ^ 2 / 2 ≤ Real.exp (s ^ 2 / 2) := by
    have h := Real.add_one_le_exp (s ^ 2 / 2)
    linarith
  have hlin : |s| ≤ 1 + s ^ 2 / 2 := by
    have h1 : |s| ^ 2 = s ^ 2 := sq_abs s
    have h2 : 0 ≤ (|s| - 1) ^ 2 := sq_nonneg _
    nlinarith [abs_nonneg s]
  have hgf : gf s = (Real.exp (s ^ 2 / 2))⁻¹ := by
    rw [gf, ← Real.exp_neg]
    congr 1
    ring
  rw [hgf, ← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos _)).mpr (le_trans hlin hexp)

theorem gf_second_abs_le (s : ℝ) : |(s ^ 2 - 1) * gf s| ≤ 1 := by
  have hpos : 0 < gf s := Real.exp_pos _
  rw [abs_mul, abs_of_pos hpos]
  have hgf_inv : gf s = (Real.exp (s ^ 2 / 2))⁻¹ := by
    rw [gf, ← Real.exp_neg]
    congr 1
    ring
  by_cases h : s ^ 2 ≤ 1
  · have h1 : |s ^ 2 - 1| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg s]
    have hgf : gf s ≤ 1 := by
      rw [gf, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg s])
    calc
      |s ^ 2 - 1| * gf s ≤ 1 * 1 := mul_le_mul h1 hgf (le_of_lt hpos) (by norm_num)
      _ = 1 := by norm_num
  · push_neg at h
    have h2 : |s ^ 2 - 1| ≤ s ^ 2 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hx : 0 ≤ s ^ 2 / 2 := by positivity
    have hexp : 1 + s ^ 2 / 2 + (s ^ 2 / 2) ^ 2 / 2 ≤ Real.exp (s ^ 2 / 2) := by
      have hsum := Real.sum_le_exp_of_nonneg hx 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have hle : s ^ 2 ≤ 1 + s ^ 2 / 2 + (s ^ 2 / 2) ^ 2 / 2 := by
      nlinarith [sq_nonneg (s ^ 2 - 2)]
    have hb : s ^ 2 * (Real.exp (s ^ 2 / 2))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one (Real.exp_pos _)).mpr (le_trans hle hexp)
    calc
      |s ^ 2 - 1| * gf s
          = |s ^ 2 - 1| * (Real.exp (s ^ 2 / 2))⁻¹ := by rw [hgf_inv]
      _ ≤ s ^ 2 * (Real.exp (s ^ 2 / 2))⁻¹ :=
          mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (le_of_lt (Real.exp_pos _)))
      _ ≤ 1 := hb

theorem ridgeFn_contDiff (c : Fin 3) (i : ℤ) : ContDiff ℝ 2 (ridgeFn c i) := by
  have hlin : ContDiff ℝ 2 (linForm c) := (linForm c).contDiff
  have hres : ContDiff ℝ 2 (ridgeRes c i) := by
    have h : ContDiff ℝ 2 (fun x : Vec 2 => linForm c x - ridgeOff c i) :=
      hlin.sub contDiff_const
    convert h using 1
    ext x
    simp [ridgeRes, linForm_apply]
  have hgf : ContDiff ℝ 2 gf := by
    unfold gf
    apply ContDiff.exp
    have h : ContDiff ℝ 2 (fun t : ℝ => t ^ 2) := by
      simpa using (contDiff_id (𝕜 := ℝ) (E := ℝ) (n := 2)).pow 2
    exact h.neg.div_const 2
  have hc := hgf.comp hres
  convert hc using 1
  ext x
  simp [ridgeFn]

theorem ridgeFn_hasFDerivAt (c : Fin 3) (i : ℤ) (x : Vec 2) :
    HasFDerivAt (ridgeFn c i)
      ((-(ridgeRes c i x) * gf (ridgeRes c i x)) • linForm c) x := by
  have hr := ridgeRes_hasFDerivAt c i x
  have hg := (gf_hasDerivAt (ridgeRes c i x)).hasFDerivAt
  have hcomp := hg.comp x hr
  convert hcomp using 1
  · ext y
    simp [ridgeFn]
  · ext v
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
    ring

theorem ridgeFn_fderiv_apply (c : Fin 3) (i : ℤ) (x v : Vec 2) :
    fderiv ℝ (ridgeFn c i) x v =
      -(ridgeRes c i x) * gf (ridgeRes c i x) * dot2 (dirn c) v := by
  rw [(ridgeFn_hasFDerivAt c i x).fderiv]
  simp [ContinuousLinearMap.smul_apply, linForm_apply]

theorem ridgeFn_fderiv_hasFDerivAt (c : Fin 3) (i : ℤ) (x : Vec 2) :
    HasFDerivAt (fderiv ℝ (ridgeFn c i))
      (((((ridgeRes c i x) ^ 2 - 1) * gf (ridgeRes c i x)) • linForm c).smulRight
        (linForm c)) x := by
  have hfun : fderiv ℝ (ridgeFn c i) =
      fun y => (-(ridgeRes c i y) * gf (ridgeRes c i y)) • linForm c := by
    funext y
    exact (ridgeFn_hasFDerivAt c i y).fderiv
  rw [hfun]
  have hr := ridgeRes_hasFDerivAt c i x
  have hg := (gf_mul_neg_hasDerivAt (ridgeRes c i x)).hasFDerivAt
  have hcomp := hg.comp x hr
  have ha : HasFDerivAt (fun y : Vec 2 => -(ridgeRes c i y) * gf (ridgeRes c i y))
      ((((ridgeRes c i x) ^ 2 - 1) * gf (ridgeRes c i x)) • linForm c) x := by
    convert hcomp using 1
    · ext y
      simp
    · ext v
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.toSpanSingleton_apply]
      ring
  exact ha.smul_const (linForm c)

theorem ridgeFn_hessian_apply (c : Fin 3) (i : ℤ) (x v : Vec 2) :
    (fderiv ℝ (fderiv ℝ (ridgeFn c i)) x v) v =
      ((ridgeRes c i x) ^ 2 - 1) * gf (ridgeRes c i x) * (dot2 (dirn c) v) ^ 2 := by
  rw [(ridgeFn_fderiv_hasFDerivAt c i x).fderiv]
  simp [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, linForm_apply]
  ring

theorem ridgeSum_contDiff (k : ℕ) : ContDiff ℝ 2 (ridgeSum k) := by
  have h : ContDiff ℝ 2 (fun x : Vec 2 => ∑ p ∈ pref k, ridgeFn p.1 p.2 x) := by
    apply ContDiff.sum
    intro p hp
    exact ridgeFn_contDiff p.1 p.2
  convert h using 1
  ext x
  simp [ridgeSum]

theorem ridgeSum_fderiv_apply (k : ℕ) (x v : Vec 2) :
    fderiv ℝ (ridgeSum k) x v =
      ∑ p ∈ pref k, -(ridgeRes p.1 p.2 x) * gf (ridgeRes p.1 p.2 x) * dot2 (dirn p.1) v := by
  have hdiff : ∀ p ∈ pref k, DifferentiableAt ℝ (ridgeFn p.1 p.2) x := by
    intro p hp
    exact (ridgeFn_hasFDerivAt p.1 p.2 x).differentiableAt
  have hsum : fderiv ℝ (ridgeSum k) x =
      ∑ p ∈ pref k, fderiv ℝ (ridgeFn p.1 p.2) x := by
    have h : ridgeSum k = fun y : Vec 2 => ∑ p ∈ pref k, ridgeFn p.1 p.2 y := by
      ext y
      simp [ridgeSum]
    rw [h]
    exact fderiv_fun_sum hdiff
  rw [hsum, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro p hp
  rw [ridgeFn_fderiv_apply]

theorem ridgeSum_hessian_apply (k : ℕ) (x v : Vec 2) :
    (fderiv ℝ (fderiv ℝ (ridgeSum k)) x v) v =
      ∑ p ∈ pref k, ((ridgeRes p.1 p.2 x) ^ 2 - 1) * gf (ridgeRes p.1 p.2 x) * (dot2 (dirn p.1) v) ^ 2 := by
  have hfun : fderiv ℝ (ridgeSum k) =
      fun y : Vec 2 => ∑ p ∈ pref k, fderiv ℝ (ridgeFn p.1 p.2) y := by
    funext y
    have hdiff : ∀ p ∈ pref k, DifferentiableAt ℝ (ridgeFn p.1 p.2) y := by
      intro p hp
      exact (ridgeFn_hasFDerivAt p.1 p.2 y).differentiableAt
    have h : ridgeSum k = fun z : Vec 2 => ∑ p ∈ pref k, ridgeFn p.1 p.2 z := by
      ext z
      simp [ridgeSum]
    rw [h]
    exact fderiv_fun_sum hdiff
  have hdiff2 : ∀ p ∈ pref k, DifferentiableAt ℝ (fderiv ℝ (ridgeFn p.1 p.2)) x := by
    intro p hp
    exact (ridgeFn_fderiv_hasFDerivAt p.1 p.2 x).differentiableAt
  have h2sum : fderiv ℝ (fderiv ℝ (ridgeSum k)) x =
      ∑ p ∈ pref k, fderiv ℝ (fderiv ℝ (ridgeFn p.1 p.2)) x := by
    rw [hfun]
    exact fderiv_fun_sum hdiff2
  rw [h2sum]
  simp only [ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro p hp
  rw [ridgeFn_hessian_apply]

end GmmUniversal
