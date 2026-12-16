module

public import Lemmas.Pang.Estimates
public import Lemmas.Pang.Persist
public import Lemmas.Pang.ModeNbh
public import Lemmas.Pang.LineProd
public import Lemmas.Pang.Transfer
public import Mathlib

@[expose] public section

set_option autoImplicit false
open Set Filter
open scoped Topology

namespace GmmUniversal

def tailVec {s : ℕ} (x : Vec (s + 1)) : Vec s := fun j => x j.succ

noncomputable def Pfun {s : ℕ} (g : ℕ → GaussianTerm s) (k : ℕ) : Vec s → ℝ :=
  fun z => ∑ i ∈ Finset.range k, (g i).eval z

noncomputable def Sfun {s : ℕ} (g : ℕ → GaussianTerm s) (eps : ℝ) (r k : ℕ) :
    Vec (s + 1) → ℝ :=
  fun x => ∑ i ∈ Finset.range k, uFac eps r i (x 0) * (g i).eval (tailVec x)

noncomputable def modelA (Y : ℝ) : ℝ := Real.exp (-(1 / 2 : ℝ) * Y ^ 2)

noncomputable def Mmodel {s : ℕ} (g : ℕ → GaussianTerm s) (r : ℕ) :
    Vec (s + 1) → ℝ :=
  fun x => Pfun g r (tailVec x) + modelA (x 0) * (g r).eval (tailVec x)

noncomputable def termL2 {s : ℕ} (a : ℝ → ℝ) (b : Vec s → ℝ)
    (y vy : ℝ) (z vz : Vec s) : ℝ :=
  deriv (deriv a) y * vy ^ 2 * b z +
    2 * (deriv a y * vy) * (fderiv ℝ b z vz) +
    a y * ((fderiv ℝ (fderiv ℝ b) z vz) vz)

lemma g_eval_contDiff3 {s : ℕ} (g : GaussianTerm s) :
    ContDiff ℝ 3 (fun z : Vec s => g.eval z) := by
  classical
  unfold GaussianTerm.eval quadForm
  fun_prop

lemma Pfun_contDiff3 {s : ℕ} (g : ℕ → GaussianTerm s) (k : ℕ) :
    ContDiff ℝ 3 (Pfun g k) := by
  classical
  have h : ∀ i ∈ Finset.range k,
      ContDiff ℝ 3 (fun z : Vec s => (g i).eval z) := fun i hi => g_eval_contDiff3 (g i)
  exact ContDiff.sum h

lemma Pfun_differentiable {s : ℕ} (g : ℕ → GaussianTerm s) (k : ℕ) :
    Differentiable ℝ (Pfun g k) :=
  (Pfun_contDiff3 g k).differentiable (by norm_num)

lemma Pfun_fderiv_differentiable {s : ℕ} (g : ℕ → GaussianTerm s) (k : ℕ) :
    Differentiable ℝ (fderiv ℝ (Pfun g k)) := by
  have h : ContDiff ℝ 1 (fderiv ℝ (Pfun g k)) :=
    (Pfun_contDiff3 g k).fderiv_right (m := 1) (by norm_num)
  exact h.differentiable (by norm_num)

lemma g_eval_differentiable {s : ℕ} (g : GaussianTerm s) :
    Differentiable ℝ (fun z : Vec s => g.eval z) :=
  (g_eval_contDiff3 g).differentiable (by norm_num)

lemma g_eval_fderiv_differentiable {s : ℕ} (g : GaussianTerm s) :
    Differentiable ℝ (fderiv ℝ (fun z : Vec s => g.eval z)) := by
  have h : ContDiff ℝ 1 (fderiv ℝ (fun z : Vec s => g.eval z)) :=
    (g_eval_contDiff3 g).fderiv_right (m := 1) (by norm_num)
  exact h.differentiable (by norm_num)

lemma S_contDiff2 {s : ℕ} (g : ℕ → GaussianTerm s) (eps : ℝ) (r k : ℕ) :
    ContDiff ℝ 2 (Sfun g eps r k) := by
  classical
  have hterm : ∀ i ∈ Finset.range k,
      ContDiff ℝ 2 (fun x : Vec (s + 1) => uFac eps r i (x 0) * (g i).eval (tailVec x)) := by
    intro i hi
    unfold tailVec uFac hfac GaussianTerm.eval quadForm
    fun_prop
  exact ContDiff.sum hterm

lemma S_differentiable {s : ℕ} (g : ℕ → GaussianTerm s) (eps : ℝ) (r k : ℕ) :
    Differentiable ℝ (Sfun g eps r k) :=
  (S_contDiff2 g eps r k).differentiable (by norm_num)

lemma S_fderiv_differentiable {s : ℕ} (g : ℕ → GaussianTerm s) (eps : ℝ) (r k : ℕ) :
    Differentiable ℝ (fderiv ℝ (Sfun g eps r k)) := by
  have h : ContDiff ℝ 1 (fderiv ℝ (Sfun g eps r k)) :=
    (S_contDiff2 g eps r k).fderiv_right (m := 1) (by norm_num)
  exact h.differentiable (by norm_num)

lemma Mmodel_contDiff3 {s : ℕ} (g : ℕ → GaussianTerm s) (r : ℕ) :
    ContDiff ℝ 3 (Mmodel g r) := by
  classical
  have hP : ContDiff ℝ 3 (fun x : Vec (s + 1) => Pfun g r (tailVec x)) := by
    exact (Pfun_contDiff3 g r).comp (by
      unfold tailVec
      fun_prop)
  have hTerm : ContDiff ℝ 3 (fun x : Vec (s + 1) =>
      modelA (x 0) * (g r).eval (tailVec x)) := by
    have hA : ContDiff ℝ 3 (fun x : Vec (s + 1) => modelA (x 0)) := by
      unfold modelA
      fun_prop
    have hB : ContDiff ℝ 3 (fun x : Vec (s + 1) => (g r).eval (tailVec x)) := by
      have h := (g_eval_contDiff3 (g r)).comp (by
        unfold tailVec
        fun_prop : ContDiff ℝ 3 (fun x : Vec (s + 1) => tailVec x))
      exact h
    exact hA.mul hB
  unfold Mmodel
  exact hP.add hTerm

lemma Mmodel_differentiable {s : ℕ} (g : ℕ → GaussianTerm s) (r : ℕ) :
    Differentiable ℝ (Mmodel g r) :=
  (Mmodel_contDiff3 g r).differentiable (by norm_num)

lemma Mmodel_fderiv_differentiable {s : ℕ} (g : ℕ → GaussianTerm s) (r : ℕ) :
    Differentiable ℝ (fderiv ℝ (Mmodel g r)) := by
  have h : ContDiff ℝ 1 (fderiv ℝ (Mmodel g r)) :=
    (Mmodel_contDiff3 g r).fderiv_right (m := 1) (by norm_num)
  exact h.differentiable (by norm_num)

lemma modelA_hasDerivAt (Y : ℝ) :
    HasDerivAt modelA (-Y * modelA Y) Y := by
  have hinner : HasDerivAt (fun y : ℝ => -(1 / 2 : ℝ) * y ^ 2) (-Y) Y := by
    have h := (hasDerivAt_pow 2 Y).const_mul (-(1 / 2 : ℝ))
    convert h using 1
    ring
  have hcomp := hinner.exp
  have hfun : (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) = modelA := by
    funext x; simp [modelA]
  rw [hfun] at hcomp
  convert hcomp using 1
  simp [modelA]
  ring

lemma modelA_deriv : deriv modelA = fun Y => -Y * modelA Y := by
  funext Y; exact (modelA_hasDerivAt Y).deriv

lemma modelA_hasDerivAt_deriv (Y : ℝ) :
    HasDerivAt (deriv modelA) ((Y ^ 2 - 1) * modelA Y) Y := by
  rw [modelA_deriv]
  have h1 : HasDerivAt (fun y : ℝ => -y) (-1) Y := by
    simpa using (hasDerivAt_id Y).const_mul (-1 : ℝ)
  have h2 := h1.mul (modelA_hasDerivAt Y)
  convert h2 using 1
  ring

lemma modelA_differentiable : Differentiable ℝ modelA := fun Y =>
  (modelA_hasDerivAt Y).differentiableAt

lemma modelA_deriv_differentiable : Differentiable ℝ (deriv modelA) := fun Y =>
  (modelA_hasDerivAt_deriv Y).differentiableAt

lemma product_line_second_l2 {s : ℕ} (a : ℝ → ℝ) (b : Vec s → ℝ)
    (ha : Differentiable ℝ a) (ha2 : Differentiable ℝ (deriv a))
    (hb : Differentiable ℝ b) (hb2 : Differentiable ℝ (fderiv ℝ b))
    (y vy : ℝ) (z vz : Vec s) :
    deriv (deriv (fun t : ℝ => a (y + t * vy) * b (z + t • vz))) 0 =
      termL2 a b y vy z vz := by
  simpa [termL2] using product_line_second_deriv a b ha ha2 hb hb2 y vy z vz

lemma product_line_deriv_hasDerivAt {s : ℕ} (a : ℝ → ℝ) (b : Vec s → ℝ)
    (ha : Differentiable ℝ a) (ha2 : Differentiable ℝ (deriv a))
    (hb : Differentiable ℝ b) (hb2 : Differentiable ℝ (fderiv ℝ b))
    (y vy : ℝ) (z vz : Vec s) :
    HasDerivAt (deriv (fun t : ℝ => a (y + t * vy) * b (z + t • vz)))
      (termL2 a b y vy z vz) 0 := by
  classical
  let A0 : ℝ → ℝ := fun t => a (y + t * vy)
  let A1 : ℝ → ℝ := fun t => deriv a (y + t * vy) * vy
  let A2 : ℝ → ℝ := fun t => deriv (deriv a) (y + t * vy) * vy ^ 2
  let B0 : ℝ → ℝ := fun t => b (z + t • vz)
  let B1 : ℝ → ℝ := fun t => fderiv ℝ b (z + t • vz) vz
  let B2 : ℝ → ℝ := fun t => (fderiv ℝ (fderiv ℝ b) (z + t • vz) vz) vz
  have hA0 : ∀ t, HasDerivAt A0 (A1 t) t := by
    intro t; simpa [A0, A1] using scalar_line_hasDerivAt a ha y vy t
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
    intro t; simpa [B0, B1] using hasDerivAt_line b hb z vz t
  have hB1 : ∀ t, HasDerivAt B1 (B2 t) t := by
    intro t; simpa [B1, B2] using hasDerivAt_line_grad b hb2 z vz t
  have hP : ∀ t, HasDerivAt (fun t => A0 t * B0 t)
      (A1 t * B0 t + A0 t * B1 t) t := by
    intro t; exact (hA0 t).mul (hB0 t)
  have hderivP : deriv (fun t : ℝ => A0 t * B0 t) =
      fun t => A1 t * B0 t + A0 t * B1 t := by
    funext t; exact (hP t).deriv
  have hP' : ∀ t, HasDerivAt (fun t => A1 t * B0 t + A0 t * B1 t)
      (A2 t * B0 t + A1 t * B1 t + (A1 t * B1 t + A0 t * B2 t)) t := by
    intro t
    exact ((hA1 t).mul (hB0 t)).add ((hA0 t).mul (hB1 t))
  have hfun : (fun t : ℝ => a (y + t * vy) * b (z + t • vz)) =
      fun t => A0 t * B0 t := by
    funext t; simp [A0, B0]
  rw [hfun, hderivP]
  have h := hP' 0
  convert h using 1
  simp only [A0, A1, A2, B0, B1, B2]
  have hzero : y + (0 : ℝ) * vy = y := by ring
  have hzero2 : z + (0 : ℝ) • vz = z := by simp
  simp only [hzero, hzero2]
  simp [termL2]
  ring

end GmmUniversal
