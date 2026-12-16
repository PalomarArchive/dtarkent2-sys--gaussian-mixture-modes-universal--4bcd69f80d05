module

public import Lemmas.Planar.Defs
public import Lemmas.Planar.RidgeDefs
public import Lemmas.Planar.List
public import Lemmas.Planar.RidgeDeriv
public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter
open scoped Topology

namespace GmmUniversal

noncomputable def fanAlpha (K : ℕ) (c : Fin 3) (i : ℤ) : ℝ :=
  (20 * (K : ℝ)) ^ ((i - (iv K c).1).toNat)

noncomputable def fanRes (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (x : Vec 2) : ℝ :=
  (dot2 (dirn c) x + δ * fanAlpha K c i * dot2 (dirt c) x - ridgeOff c i) /
    Real.sqrt (1 + (δ * fanAlpha K c i) ^ 2)

noncomputable def fanSum (K : ℕ) (δ : ℝ) (k : ℕ) (x : Vec 2) : ℝ :=
  ∑ p ∈ pref k, gf (fanRes K δ p.1 p.2 x)

noncomputable def linFormT (c : Fin 3) : Vec 2 →L[ℝ] ℝ :=
  ∑ j : Fin 2, (dirt c j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j

theorem linFormT_apply (c : Fin 3) (v : Vec 2) : linFormT c v = dot2 (dirt c) v := by
  simp [linFormT, dot2]

noncomputable def fanLam (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) : Vec 2 →L[ℝ] ℝ :=
  linForm c + (δ * fanAlpha K c i) • linFormT c

theorem fanLam_apply (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (v : Vec 2) :
    fanLam K δ c i v = dot2 (dirn c) v + δ * fanAlpha K c i * dot2 (dirt c) v := by
  simp [fanLam, linForm_apply, linFormT_apply]

noncomputable def fanQ (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (x : Vec 2) : ℝ :=
  fanLam K δ c i x - ridgeOff c i

theorem fanQ_apply (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (x : Vec 2) :
    fanQ K δ c i x = dot2 (dirn c) x + δ * fanAlpha K c i * dot2 (dirt c) x - ridgeOff c i := by
  rw [fanQ, fanLam_apply]

noncomputable def fanSig (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) : ℝ :=
  1 + (δ * fanAlpha K c i) ^ 2

theorem fanSig_pos (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) : 0 < fanSig K δ c i := by
  unfold fanSig
  positivity

theorem fanRes_eq (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (x : Vec 2) :
    fanRes K δ c i x = fanQ K δ c i x / Real.sqrt (fanSig K δ c i) := by
  rw [fanRes, fanQ_apply, fanSig]

theorem fanSig_sqrt_sq (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) :
    (Real.sqrt (fanSig K δ c i)) ^ 2 = fanSig K δ c i :=
  Real.sq_sqrt (le_of_lt (fanSig_pos K δ c i))

noncomputable def fanExp (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (x : Vec 2) : ℝ :=
  Real.exp (-(fanQ K δ c i x ^ 2) / (2 * fanSig K δ c i))

theorem gf_fanRes_eq_fanExp (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (x : Vec 2) :
    gf (fanRes K δ c i x) = fanExp K δ c i x := by
  rw [gf, fanRes_eq, fanExp]
  congr 1
  have hσ : fanSig K δ c i ≠ 0 := ne_of_gt (fanSig_pos K δ c i)
  rw [div_pow, fanSig_sqrt_sq]
  field_simp

theorem fanExp_zero (K : ℕ) (c : Fin 3) (i : ℤ) (x : Vec 2) :
    fanExp K 0 c i x = ridgeFn c i x := by
  rw [fanExp, ridgeFn, gf, ridgeRes, fanQ_apply]
  simp [fanSig, fanAlpha]

theorem hasDerivAt_fanScalar (σ : ℝ) (hσ : 0 < σ) (q : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2) / (2 * σ)))
      (-(q / σ) * Real.exp (-(q ^ 2) / (2 * σ))) q := by
  have hσne : σ ≠ 0 := ne_of_gt hσ
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * q) q := by
    simpa using hasDerivAt_pow 2 q
  have h2 : HasDerivAt (fun t : ℝ => -(t ^ 2) / (2 * σ)) (-(2*q) / (2*σ)) q :=
    h1.neg.div_const (2*σ)
  have h3 := h2.exp
  convert h3 using 1
  field_simp

theorem hasDerivAt_fanScalarGrad (σ : ℝ) (hσ : 0 < σ) (q : ℝ) :
    HasDerivAt (fun t : ℝ => -(t / σ) * Real.exp (-(t ^ 2) / (2 * σ)))
      (((q ^ 2 - σ) / σ ^ 2) * Real.exp (-(q ^ 2) / (2 * σ))) q := by
  have hσne : σ ≠ 0 := ne_of_gt hσ
  have hlin : HasDerivAt (fun t : ℝ => -(t / σ)) (-(1 / σ)) q := by
    have h := ((hasDerivAt_id q).div_const σ).neg
    convert h using 1
    ext t
    simp
  have hE := hasDerivAt_fanScalar σ hσ q
  have h := hlin.mul hE
  convert h using 1
  field_simp
  ring

theorem fanQ_hasFDerivAt (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (x : Vec 2) :
    HasFDerivAt (fanQ K δ c i) (fanLam K δ c i) x := by
  have h := (ContinuousLinearMap.hasFDerivAt (fanLam K δ c i) (x := x)).sub_const (ridgeOff c i)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards with y
  simp [fanQ]

theorem fanExp_hasFDerivAt (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (x : Vec 2) :
    HasFDerivAt (fanExp K δ c i)
      ((-(fanQ K δ c i x / fanSig K δ c i) * fanExp K δ c i x) • fanLam K δ c i) x := by
  have hq := fanQ_hasFDerivAt K δ c i x
  have hσ := fanSig_pos K δ c i
  have hg := (hasDerivAt_fanScalar (fanSig K δ c i) hσ (fanQ K δ c i x)).hasFDerivAt
  have hcomp := hg.comp x hq
  have hfun : ((fun t : ℝ => Real.exp (-(t ^ 2) / (2 * fanSig K δ c i))) ∘ fanQ K δ c i) =
      fanExp K δ c i := by
    ext y
    simp [fanExp]
  have hderiv : (ContinuousLinearMap.toSpanSingleton ℝ
        (-(fanQ K δ c i x / fanSig K δ c i) * fanExp K δ c i x)) ∘SL fanLam K δ c i =
      (-(fanQ K δ c i x / fanSig K δ c i) * fanExp K δ c i x) • fanLam K δ c i := by
    ext v
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
    ring
  rw [← hderiv, ← hfun]
  exact hcomp

theorem fanExp_fderiv (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (x : Vec 2) :
    fderiv ℝ (fanExp K δ c i) x =
      (-(fanQ K δ c i x / fanSig K δ c i) * fanExp K δ c i x) • fanLam K δ c i :=
  (fanExp_hasFDerivAt K δ c i x).fderiv

theorem fanExp_fderiv_hasFDerivAt (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (x : Vec 2) :
    HasFDerivAt (fderiv ℝ (fanExp K δ c i))
      (((((fanQ K δ c i x ^ 2 - fanSig K δ c i) / (fanSig K δ c i) ^ 2) *
          fanExp K δ c i x) • fanLam K δ c i).smulRight (fanLam K δ c i)) x := by
  have hfun : fderiv ℝ (fanExp K δ c i) =
      fun y => (-(fanQ K δ c i y / fanSig K δ c i) * fanExp K δ c i y) • fanLam K δ c i := by
    funext y
    exact fanExp_fderiv K δ c i y
  rw [hfun]
  have hq := fanQ_hasFDerivAt K δ c i x
  have hσ := fanSig_pos K δ c i
  have hg := (hasDerivAt_fanScalarGrad (fanSig K δ c i) hσ (fanQ K δ c i x)).hasFDerivAt
  have hcomp := hg.comp x hq
  have hfun2 : ((fun t : ℝ => -(t / fanSig K δ c i) * Real.exp (-(t ^ 2) / (2 * fanSig K δ c i))) ∘
        fanQ K δ c i) =
      (fun y : Vec 2 => -(fanQ K δ c i y / fanSig K δ c i) * fanExp K δ c i y) := by
    ext y
    simp [fanExp]
  have hderiv : (ContinuousLinearMap.toSpanSingleton ℝ
        (((fanQ K δ c i x ^ 2 - fanSig K δ c i) / (fanSig K δ c i) ^ 2) * fanExp K δ c i x)) ∘SL
          fanLam K δ c i =
      ((((fanQ K δ c i x ^ 2 - fanSig K δ c i) / (fanSig K δ c i) ^ 2) *
          fanExp K δ c i x) • fanLam K δ c i) := by
    ext v
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
    ring
  have ha : HasFDerivAt
      (fun y : Vec 2 => -(fanQ K δ c i y / fanSig K δ c i) * fanExp K δ c i y)
      (((((fanQ K δ c i x ^ 2 - fanSig K δ c i) / (fanSig K δ c i) ^ 2) *
          fanExp K δ c i x) • fanLam K δ c i)) x := by
    rw [← hfun2, ← hderiv]
    exact hcomp
  exact ha.smul_const (fanLam K δ c i)

theorem fanExp_contDiff (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) :
    ContDiff ℝ 2 (fanExp K δ c i) := by
  unfold fanExp
  apply ContDiff.exp
  have hlin : ContDiff ℝ 2 (fanLam K δ c i) := (fanLam K δ c i).contDiff
  have hQ : ContDiff ℝ 2 (fanQ K δ c i) := by
    have h : ContDiff ℝ 2 (fun x : Vec 2 => fanLam K δ c i x - ridgeOff c i) :=
      hlin.sub contDiff_const
    convert h using 1
    ext x
    simp [fanQ]
  have hsq : ContDiff ℝ 2 (fun x : Vec 2 => (fanQ K δ c i x) ^ 2) := by
    simpa using hQ.pow 2
  have h := hsq.neg.div_const (2 * fanSig K δ c i)
  simpa using h

theorem fanSum_contDiff (K : ℕ) (δ : ℝ) (k : ℕ) : ContDiff ℝ 2 (fanSum K δ k) := by
  have h : ContDiff ℝ 2 (fun x : Vec 2 => ∑ p ∈ pref k, fanExp K δ p.1 p.2 x) :=
    ContDiff.sum fun p hp => fanExp_contDiff K δ p.1 p.2
  convert h using 1
  ext x
  simp [fanSum, gf_fanRes_eq_fanExp]

theorem fanSum_zero (K k : ℕ) : fanSum K 0 k = ridgeSum k := by
  funext x
  simp [fanSum, ridgeSum, gf_fanRes_eq_fanExp, fanExp_zero]

theorem fanSum_fderiv (K : ℕ) (δ : ℝ) (k : ℕ) (x : Vec 2) :
    fderiv ℝ (fanSum K δ k) x = ∑ p ∈ pref k, fderiv ℝ (fanExp K δ p.1 p.2) x := by
  have hdiff : ∀ p ∈ pref k, DifferentiableAt ℝ (fanExp K δ p.1 p.2) x := by
    intro p hp
    exact (fanExp_hasFDerivAt K δ p.1 p.2 x).differentiableAt
  have h : fanSum K δ k = fun y : Vec 2 => ∑ p ∈ pref k, fanExp K δ p.1 p.2 y := by
    ext y
    simp [fanSum, gf_fanRes_eq_fanExp]
  rw [h]
  exact fderiv_fun_sum hdiff

theorem fanSum_hessian (K : ℕ) (δ : ℝ) (k : ℕ) (x : Vec 2) :
    fderiv ℝ (fderiv ℝ (fanSum K δ k)) x =
      ∑ p ∈ pref k, fderiv ℝ (fderiv ℝ (fanExp K δ p.1 p.2)) x := by
  have hfun : fderiv ℝ (fanSum K δ k) =
      fun y : Vec 2 => ∑ p ∈ pref k, fderiv ℝ (fanExp K δ p.1 p.2) y := by
    funext y
    exact fanSum_fderiv K δ k y
  rw [hfun]
  have hdiff2 : ∀ p ∈ pref k, DifferentiableAt ℝ (fderiv ℝ (fanExp K δ p.1 p.2)) x := by
    intro p hp
    exact (fanExp_fderiv_hasFDerivAt K δ p.1 p.2 x).differentiableAt
  exact fderiv_fun_sum hdiff2

theorem continuous_fanLam (K : ℕ) (c : Fin 3) (i : ℤ) :
    Continuous (fun δ : ℝ => fanLam K δ c i) := by
  unfold fanLam
  fun_prop

theorem continuous_fanSig (K : ℕ) (c : Fin 3) (i : ℤ) :
    Continuous (fun z : ℝ × Vec 2 => fanSig K z.1 c i) := by
  unfold fanSig
  fun_prop

theorem continuous_fanQ (K : ℕ) (c : Fin 3) (i : ℤ) :
    Continuous (fun z : ℝ × Vec 2 => fanQ K z.1 c i z.2) := by
  simp only [fanQ_apply, dot2]
  fun_prop

theorem continuous_fanExp (K : ℕ) (c : Fin 3) (i : ℤ) :
    Continuous (fun z : ℝ × Vec 2 => fanExp K z.1 c i z.2) := by
  unfold fanExp
  have hQ := continuous_fanQ K c i
  have hSig := continuous_fanSig K c i
  have hnum : Continuous (fun z : ℝ × Vec 2 => -(fanQ K z.1 c i z.2 ^ 2)) := (hQ.pow 2).neg
  have hden : Continuous (fun z : ℝ × Vec 2 => 2 * fanSig K z.1 c i) :=
    continuous_const.mul hSig
  have hdiv : Continuous (fun z : ℝ × Vec 2 =>
      -(fanQ K z.1 c i z.2 ^ 2) / (2 * fanSig K z.1 c i)) :=
    hnum.div hden (fun z => by
      have := fanSig_pos K z.1 c i
      positivity)
  exact Real.continuous_exp.comp hdiv

theorem continuous_fanCoef (K : ℕ) (c : Fin 3) (i : ℤ) :
    Continuous (fun z : ℝ × Vec 2 =>
      -(fanQ K z.1 c i z.2 / fanSig K z.1 c i) * fanExp K z.1 c i z.2) := by
  have hQ := continuous_fanQ K c i
  have hSig := continuous_fanSig K c i
  have hExp := continuous_fanExp K c i
  have hdiv : Continuous (fun z : ℝ × Vec 2 => fanQ K z.1 c i z.2 / fanSig K z.1 c i) :=
    hQ.div hSig (fun z => ne_of_gt (fanSig_pos K z.1 c i))
  exact hdiv.neg.mul hExp

theorem continuous_fanHessCoef (K : ℕ) (c : Fin 3) (i : ℤ) :
    Continuous (fun z : ℝ × Vec 2 =>
      ((fanQ K z.1 c i z.2 ^ 2 - fanSig K z.1 c i) / (fanSig K z.1 c i) ^ 2) *
        fanExp K z.1 c i z.2) := by
  have hQ := continuous_fanQ K c i
  have hSig := continuous_fanSig K c i
  have hExp := continuous_fanExp K c i
  have hnum : Continuous (fun z : ℝ × Vec 2 => fanQ K z.1 c i z.2 ^ 2 - fanSig K z.1 c i) :=
    (hQ.pow 2).sub hSig
  have hden : Continuous (fun z : ℝ × Vec 2 => fanSig K z.1 c i ^ 2) := hSig.pow 2
  exact (hnum.div hden (fun z => pow_ne_zero 2 (ne_of_gt (fanSig_pos K z.1 c i)))).mul hExp

theorem continuous_fderiv_fanExp (K : ℕ) (c : Fin 3) (i : ℤ) :
    Continuous (fun z : ℝ × Vec 2 => fderiv ℝ (fanExp K z.1 c i) z.2) := by
  have hfun : (fun z : ℝ × Vec 2 => fderiv ℝ (fanExp K z.1 c i) z.2) =
      fun z => (-(fanQ K z.1 c i z.2 / fanSig K z.1 c i) * fanExp K z.1 c i z.2) •
        fanLam K z.1 c i := by
    funext z
    exact fanExp_fderiv K z.1 c i z.2
  rw [hfun]
  exact (continuous_fanCoef K c i).smul ((continuous_fanLam K c i).comp continuous_fst)

theorem continuous_hessian_fanExp_apply (K : ℕ) (c : Fin 3) (i : ℤ) (a : Fin 2) :
    Continuous (fun z : ℝ × Vec 2 =>
      (fderiv ℝ (fderiv ℝ (fanExp K z.1 c i)) z.2) (Pi.single a (1 : ℝ))) := by
  have hfun : (fun z : ℝ × Vec 2 =>
      (fderiv ℝ (fderiv ℝ (fanExp K z.1 c i)) z.2) (Pi.single a (1 : ℝ))) =
      fun z => (((((fanQ K z.1 c i z.2 ^ 2 - fanSig K z.1 c i) / (fanSig K z.1 c i) ^ 2) *
          fanExp K z.1 c i z.2) * fanLam K z.1 c i (Pi.single a (1 : ℝ))) • fanLam K z.1 c i) := by
    funext z
    rw [(fanExp_fderiv_hasFDerivAt K z.1 c i z.2).fderiv]
    simp [ContinuousLinearMap.smulRight_apply]
  rw [hfun]
  have hD : Continuous (fun z : ℝ × Vec 2 => fanLam K z.1 c i) :=
    (continuous_fanLam K c i).comp continuous_fst
  have hcoef := continuous_fanHessCoef K c i
  have hEval : Continuous (fun z : ℝ × Vec 2 => fanLam K z.1 c i (Pi.single a (1 : ℝ))) :=
    hD.clm_apply continuous_const
  exact (hcoef.mul hEval).smul hD

lemma fan_uniform_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℝ → Vec 2 → E) (hG : Continuous (fun z : ℝ × Vec 2 => G z.1 z.2))
    (x0 : Vec 2) (R : ℝ)
    (h0 : ∀ x : Vec 2, dist x x0 ≤ R → G 0 x = 0) :
    ∀ η > 0, ∀ᶠ δ in nhds (0 : ℝ), ∀ x : Vec 2, dist x x0 ≤ R → ‖G δ x‖ ≤ η := by
  intro η hη
  let Kset : Set (ℝ × Vec 2) := Metric.closedBall (0 : ℝ) 1 ×ˢ Metric.closedBall x0 R
  have hKcompact : IsCompact Kset :=
    (isCompact_closedBall (0 : ℝ) 1).prod (isCompact_closedBall x0 R)
  have huc : UniformContinuousOn (fun z : ℝ × Vec 2 => G z.1 z.2) Kset :=
    hKcompact.uniformContinuousOn_of_continuous hG.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨ε, hεpos, hε⟩ := huc η hη
  let δ' : ℝ := min ε 1
  have hδ'pos : 0 < δ' := lt_min hεpos one_pos
  have hball : Metric.ball (0 : ℝ) δ' ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds 0 hδ'pos
  filter_upwards [hball] with δ hδmem
  intro x hx
  have hδdist : dist δ 0 < δ' := hδmem
  have hδ1 : dist δ 0 ≤ 1 := le_of_lt (lt_of_lt_of_le hδdist (min_le_right ε 1))
  have hδε : dist δ 0 < ε := lt_of_lt_of_le hδdist (min_le_left ε 1)
  have hxball : x ∈ Metric.closedBall x0 R := hx
  have hz1 : (δ, x) ∈ Kset := ⟨hδ1, hxball⟩
  have hz0 : ((0 : ℝ), x) ∈ Kset := ⟨by simp, hxball⟩
  have hpair : dist (δ, x) ((0 : ℝ), x) < ε := by
    have : dist (δ, x) ((0 : ℝ), x) = dist δ 0 := by simp [Prod.dist_eq]
    rwa [this]
  have hclose : dist (G δ x) (G 0 x) < η := by
    simpa using hε (δ, x) hz1 ((0 : ℝ), x) hz0 hpair
  rw [dist_eq_norm, h0 x hx, sub_zero] at hclose
  exact le_of_lt hclose

lemma fan_uniform_sum_fderiv (K k : ℕ) (x0 : Vec 2) (R : ℝ) :
    ∀ η > 0, ∀ᶠ δ in nhds (0 : ℝ), ∀ x : Vec 2, dist x x0 ≤ R →
      ‖fderiv ℝ (fanSum K δ k) x - fderiv ℝ (fanSum K 0 k) x‖ ≤ η := by
  intro η hη
  let G1 : (Fin 3 × ℤ) → ℝ → Vec 2 → (Vec 2 →L[ℝ] ℝ) :=
    fun p δ x => fderiv ℝ (fanExp K δ p.1 p.2) x - fderiv ℝ (fanExp K 0 p.1 p.2) x
  have hG1 : ∀ p : Fin 3 × ℤ, Continuous (fun z : ℝ × Vec 2 => G1 p z.1 z.2) := by
    intro p
    have h1 : Continuous (fun z : ℝ × Vec 2 => fderiv ℝ (fanExp K z.1 p.1 p.2) z.2) :=
      continuous_fderiv_fanExp K p.1 p.2
    have hg : Continuous (fun z : ℝ × Vec 2 => ((0 : ℝ), z.2)) :=
      Continuous.prodMk (continuous_const : Continuous (fun _ : ℝ × Vec 2 => (0 : ℝ))) continuous_snd
    have h2 : Continuous (fun z : ℝ × Vec 2 => fderiv ℝ (fanExp K 0 p.1 p.2) z.2) := by
      have h := h1.comp hg
      simpa [Function.comp_def] using h
    exact h1.sub h2
  have hG10 : ∀ p x, dist x x0 ≤ R → G1 p 0 x = 0 := by
    intro p x hx
    simp [G1]
  have hper : ∀ (p : Fin 3 × ℤ), ∀ ε : ℝ, 0 < ε → ∀ᶠ δ in nhds (0 : ℝ),
      ∀ x : Vec 2, dist x x0 ≤ R → ‖G1 p δ x‖ ≤ ε := by
    intro p ε hε
    exact fan_uniform_zero (fun δ x => G1 p δ x) (hG1 p) x0 R (hG10 p) ε hε
  let ε : ℝ := η / ((pref k).card + 1)
  have hεpos : 0 < ε := by
    apply div_pos hη
    have : (0 : ℝ) ≤ (pref k).card := Nat.cast_nonneg _
    linarith
  have hev : ∀ᶠ δ in nhds (0 : ℝ), ∀ p ∈ pref k, ∀ x : Vec 2, dist x x0 ≤ R →
      ‖G1 p δ x‖ ≤ ε := by
    rw [eventually_all_finset]
    intro p hp
    exact hper p ε hεpos
  filter_upwards [hev] with δ hδ
  intro x hx
  have hdiff : fderiv ℝ (fanSum K δ k) x - fderiv ℝ (fanSum K 0 k) x =
      ∑ p ∈ pref k, G1 p δ x := by
    rw [fanSum_fderiv K δ k x, fanSum_fderiv K 0 k x, Finset.sum_sub_distrib]
  rw [hdiff]
  calc ‖∑ p ∈ pref k, G1 p δ x‖
      ≤ ∑ p ∈ pref k, ‖G1 p δ x‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ pref k, ε := Finset.sum_le_sum (fun p hp => hδ p hp x hx)
    _ = ((pref k).card : ℝ) * ε := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ η := by
        have hcard : (0 : ℝ) ≤ (pref k).card := Nat.cast_nonneg _
        have hpos : (0 : ℝ) < (pref k).card + 1 := by linarith
        calc ((pref k).card : ℝ) * ε
            = η * (((pref k).card : ℝ) / ((pref k).card + 1)) := by
              dsimp [ε]
              field_simp
          _ ≤ η * 1 := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hη)
              rw [div_le_one hpos]
              linarith
          _ = η := by ring

lemma hessian_norm_le_basis (H : Vec 2 →L[ℝ] (Vec 2 →L[ℝ] ℝ)) :
    ‖H‖ ≤ ‖H (Pi.single (0 : Fin 2) (1 : ℝ))‖ + ‖H (Pi.single (1 : Fin 2) (1 : ℝ))‖ := by
  have hM : 0 ≤ ‖H (Pi.single (0 : Fin 2) (1 : ℝ))‖ + ‖H (Pi.single (1 : Fin 2) (1 : ℝ))‖ := by
    positivity
  apply ContinuousLinearMap.opNorm_le_bound H hM
  intro v
  have hvec : v = v 0 • (Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2) +
      v 1 • (Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2) := by
    funext j
    fin_cases j <;> simp
  have hv0 : ‖v 0‖ ≤ ‖v‖ := norm_le_pi_norm v 0
  have hv1 : ‖v 1‖ ≤ ‖v‖ := norm_le_pi_norm v 1
  have hHv : H v = v 0 • H (Pi.single (0 : Fin 2) (1 : ℝ)) +
      v 1 • H (Pi.single (1 : Fin 2) (1 : ℝ)) := by
    conv_lhs => rw [hvec]
    rw [map_add, map_smul, map_smul]
  rw [hHv]
  calc ‖v 0 • H (Pi.single (0 : Fin 2) (1 : ℝ)) +
        v 1 • H (Pi.single (1 : Fin 2) (1 : ℝ))‖
      ≤ ‖v 0 • H (Pi.single (0 : Fin 2) (1 : ℝ))‖ +
          ‖v 1 • H (Pi.single (1 : Fin 2) (1 : ℝ))‖ := norm_add_le _ _
    _ = ‖v 0‖ * ‖H (Pi.single (0 : Fin 2) (1 : ℝ))‖ +
          ‖v 1‖ * ‖H (Pi.single (1 : Fin 2) (1 : ℝ))‖ := by
        rw [norm_smul, norm_smul]
    _ ≤ ‖v‖ * ‖H (Pi.single (0 : Fin 2) (1 : ℝ))‖ +
          ‖v‖ * ‖H (Pi.single (1 : Fin 2) (1 : ℝ))‖ := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hv0 (norm_nonneg _)
        · exact mul_le_mul_of_nonneg_right hv1 (norm_nonneg _)
    _ = (‖H (Pi.single (0 : Fin 2) (1 : ℝ))‖ + ‖H (Pi.single (1 : Fin 2) (1 : ℝ))‖) * ‖v‖ := by
        ring

lemma fan_uniform_sum_hessian (K k : ℕ) (x0 : Vec 2) (R : ℝ) :
    ∀ η > 0, ∀ᶠ δ in nhds (0 : ℝ), ∀ x : Vec 2, dist x x0 ≤ R →
      ‖fderiv ℝ (fderiv ℝ (fanSum K δ k)) x -
        fderiv ℝ (fderiv ℝ (fanSum K 0 k)) x‖ ≤ η := by
  intro η hη
  let G2 : (Fin 3 × ℤ) → Fin 2 → ℝ → Vec 2 → (Vec 2 →L[ℝ] ℝ) :=
    fun p a δ x => (fderiv ℝ (fderiv ℝ (fanExp K δ p.1 p.2)) x) (Pi.single a (1 : ℝ)) -
      (fderiv ℝ (fderiv ℝ (fanExp K 0 p.1 p.2)) x) (Pi.single a (1 : ℝ))
  have hG2 : ∀ p a, Continuous (fun z : ℝ × Vec 2 => G2 p a z.1 z.2) := by
    intro p a
    have h1 : Continuous (fun z : ℝ × Vec 2 =>
        (fderiv ℝ (fderiv ℝ (fanExp K z.1 p.1 p.2)) z.2) (Pi.single a (1 : ℝ))) :=
      continuous_hessian_fanExp_apply K p.1 p.2 a
    have hg : Continuous (fun z : ℝ × Vec 2 => ((0 : ℝ), z.2)) :=
      Continuous.prodMk (continuous_const : Continuous (fun _ : ℝ × Vec 2 => (0 : ℝ))) continuous_snd
    have h2 : Continuous (fun z : ℝ × Vec 2 =>
        (fderiv ℝ (fderiv ℝ (fanExp K 0 p.1 p.2)) z.2) (Pi.single a (1 : ℝ))) := by
      have h := h1.comp hg
      simpa [Function.comp_def] using h
    exact h1.sub h2
  have hG20 : ∀ p a x, dist x x0 ≤ R → G2 p a 0 x = 0 := by
    intro p a x hx
    simp [G2]
  have hper : ∀ (p : Fin 3 × ℤ) (a : Fin 2), ∀ ε : ℝ, 0 < ε → ∀ᶠ δ in nhds (0 : ℝ),
      ∀ x : Vec 2, dist x x0 ≤ R → ‖G2 p a δ x‖ ≤ ε := by
    intro p a ε hε
    exact fan_uniform_zero (fun δ x => G2 p a δ x) (hG2 p a) x0 R (hG20 p a) ε hε
  let ε : ℝ := η / (2 * ((pref k).card + 1))
  have hεpos : 0 < ε := by
    apply div_pos hη
    have hcard : (0 : ℝ) ≤ (pref k).card := Nat.cast_nonneg _
    linarith
  have hev : ∀ᶠ δ in nhds (0 : ℝ), ∀ p ∈ pref k, ∀ a : Fin 2,
      ∀ x : Vec 2, dist x x0 ≤ R → ‖G2 p a δ x‖ ≤ ε := by
    rw [eventually_all_finset]
    intro p hp
    have he0 : ∀ᶠ δ in nhds (0 : ℝ), ∀ x : Vec 2, dist x x0 ≤ R →
        ‖G2 p (0 : Fin 2) δ x‖ ≤ ε := hper p (0 : Fin 2) ε hεpos
    have he1 : ∀ᶠ δ in nhds (0 : ℝ), ∀ x : Vec 2, dist x x0 ≤ R →
        ‖G2 p (1 : Fin 2) δ x‖ ≤ ε := hper p (1 : Fin 2) ε hεpos
    filter_upwards [he0, he1] with δ hδ0 hδ1
    intro a x hx
    fin_cases a
    · exact hδ0 x hx
    · exact hδ1 x hx
  filter_upwards [hev] with δ hδ
  intro x hx
  have hdiff : fderiv ℝ (fderiv ℝ (fanSum K δ k)) x -
        fderiv ℝ (fderiv ℝ (fanSum K 0 k)) x =
      ∑ p ∈ pref k, (fderiv ℝ (fderiv ℝ (fanExp K δ p.1 p.2)) x -
        fderiv ℝ (fderiv ℝ (fanExp K 0 p.1 p.2)) x) := by
    rw [fanSum_hessian K δ k x, fanSum_hessian K 0 k x]
    exact (Finset.sum_sub_distrib (s := pref k)
      (f := fun p : Fin 3 × ℤ => fderiv ℝ (fderiv ℝ (fanExp K δ p.1 p.2)) x)
      (g := fun p : Fin 3 × ℤ => fderiv ℝ (fderiv ℝ (fanExp K 0 p.1 p.2)) x)).symm
  rw [hdiff]
  calc ‖∑ p ∈ pref k, (fderiv ℝ (fderiv ℝ (fanExp K δ p.1 p.2)) x -
        fderiv ℝ (fderiv ℝ (fanExp K 0 p.1 p.2)) x)‖
      ≤ ∑ p ∈ pref k, ‖fderiv ℝ (fderiv ℝ (fanExp K δ p.1 p.2)) x -
          fderiv ℝ (fderiv ℝ (fanExp K 0 p.1 p.2)) x‖ :=
        norm_sum_le (pref k) (fun p : Fin 3 × ℤ =>
          fderiv ℝ (fderiv ℝ (fanExp K δ p.1 p.2)) x -
            fderiv ℝ (fderiv ℝ (fanExp K 0 p.1 p.2)) x)
    _ ≤ ∑ p ∈ pref k, (2 * ε) := by
        apply Finset.sum_le_sum
        intro p hp
        let Hp : Vec 2 →L[ℝ] (Vec 2 →L[ℝ] ℝ) :=
          fderiv ℝ (fderiv ℝ (fanExp K δ p.1 p.2)) x -
            fderiv ℝ (fderiv ℝ (fanExp K 0 p.1 p.2)) x
        have hb := hessian_norm_le_basis Hp
        have h0 : ‖Hp (Pi.single (0 : Fin 2) (1 : ℝ))‖ ≤ ε := by
          have h := hδ p hp (0 : Fin 2) x hx
          have heq : G2 p (0 : Fin 2) δ x = Hp (Pi.single (0 : Fin 2) (1 : ℝ)) := by
            simp [G2, Hp]
          rwa [← heq]
        have h1 : ‖Hp (Pi.single (1 : Fin 2) (1 : ℝ))‖ ≤ ε := by
          have h := hδ p hp (1 : Fin 2) x hx
          have heq : G2 p (1 : Fin 2) δ x = Hp (Pi.single (1 : Fin 2) (1 : ℝ)) := by
            simp [G2, Hp]
          rwa [← heq]
        linarith
    _ = ((pref k).card : ℝ) * (2 * ε) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ η := by
        have hcard : (0 : ℝ) ≤ (pref k).card := Nat.cast_nonneg _
        have hpos : (0 : ℝ) < 2 * ((pref k).card + 2) := by linarith
        have hcardpos : (0 : ℝ) < (pref k).card + 1 := by linarith
        calc ((pref k).card : ℝ) * (2 * ε)
            = η * (((pref k).card : ℝ) / ((pref k).card + 1)) := by
              dsimp [ε]
              field_simp
          _ ≤ η * 1 := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hη)
              rw [div_le_one hcardpos]
              linarith
          _ = η := by ring

theorem fan_converges (K k : ℕ) (x0 : Vec 2) (R : ℝ) (hR : 0 < R) :
    (∀ δ : ℝ, ContDiff ℝ 2 (fanSum K δ k)) ∧
    ∀ η > 0, ∀ᶠ δ in nhds (0 : ℝ),
      (∀ x : Vec 2, dist x x0 ≤ R →
        ‖fderiv ℝ (fanSum K δ k) x - fderiv ℝ (ridgeSum k) x‖ ≤ η) ∧
      (∀ x : Vec 2, dist x x0 ≤ R →
        ‖fderiv ℝ (fderiv ℝ (fanSum K δ k)) x - fderiv ℝ (fderiv ℝ (ridgeSum k)) x‖ ≤ η) := by
  refine ⟨fun δ => fanSum_contDiff K δ k, ?_⟩
  intro η hη
  have hzero : ridgeSum k = fanSum K 0 k := (fanSum_zero K k).symm
  have h1 := fan_uniform_sum_fderiv K k x0 R η hη
  have h2 := fan_uniform_sum_hessian K k x0 R η hη
  filter_upwards [h1, h2] with δ hδ1 hδ2
  constructor
  · intro x hx
    simpa [hzero] using hδ1 x hx
  · intro x hx
    simpa [hzero] using hδ2 x hx

end GmmUniversal
