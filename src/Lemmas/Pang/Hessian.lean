module

public import Lemmas.Pang.Model
public import Mathlib

@[expose] public section

set_option autoImplicit false
open Set Filter
open scoped Topology

namespace GmmUniversal

lemma deriv_fun_sum_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Differentiable ℝ (f i)) :
    deriv (fun t : ℝ => ∑ i ∈ s, f i t) = fun t => ∑ i ∈ s, deriv (f i) t := by
  funext t
  exact deriv_fun_sum (fun i hi => (hf i hi) t)

lemma deriv_deriv_sum_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Differentiable ℝ (f i))
    (hf2 : ∀ i ∈ s, Differentiable ℝ (deriv (f i))) :
    deriv (deriv (fun t : ℝ => ∑ i ∈ s, f i t)) =
      fun t => ∑ i ∈ s, deriv (deriv (f i)) t := by
  funext t
  rw [deriv_fun_sum_eq s f hf]
  exact deriv_fun_sum (fun i hi => (hf2 i hi) t)

lemma deriv_deriv_add_at {f g : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf2 : DifferentiableAt ℝ (deriv f) 0)
    (hg2 : DifferentiableAt ℝ (deriv g) 0) :
    deriv (deriv (fun x : ℝ => f x + g x)) 0 =
      deriv (deriv f) 0 + deriv (deriv g) 0 := by
  have h1 : deriv (fun x : ℝ => f x + g x) = fun x => deriv f x + deriv g x := by
    funext x; exact deriv_fun_add (hf x) (hg x)
  rw [h1]
  exact deriv_fun_add hf2 hg2

lemma tailVec_add_smul {s : ℕ} (x v : Vec (s + 1)) (t : ℝ) :
    tailVec (x + t • v) = tailVec x + t • tailVec v := by
  funext j
  simp [tailVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

lemma Mmodel_first_line {s : ℕ} (g : ℕ → GaussianTerm s) (r : ℕ)
    (x v : Vec (s + 1)) :
    fderiv ℝ (Mmodel g r) x v =
      (∑ i ∈ Finset.range r,
        fderiv ℝ (fun z : Vec s => (g i).eval z) (tailVec x) (tailVec v)) +
      deriv modelA (x 0) * (v 0) * (g r).eval (tailVec x) +
      modelA (x 0) * fderiv ℝ (fun z : Vec s => (g r).eval z) (tailVec x) (tailVec v) := by
  classical
  let y : ℝ := x 0
  let vy : ℝ := v 0
  let z : Vec s := tailVec x
  let vz : Vec s := tailVec v
  let b : ℕ → Vec s → ℝ := fun i w => (g i).eval w
  let fi : ℕ → ℝ → ℝ := fun i t => b i (z + t • vz)
  let A : ℝ → ℝ := fun t => ∑ i ∈ Finset.range r, fi i t
  let B : ℝ → ℝ := fun t => modelA (y + t * vy) * b r (z + t • vz)
  have hfun : (fun t : ℝ => Mmodel g r (x + t • v)) = fun t => A t + B t := by
    funext t
    have htail := tailVec_add_smul x v t
    have hcoord : (x + t • v) 0 = y + t * vy := by
      simp [y, vy, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Mmodel, Pfun, A, B, fi, b, htail, hcoord, y, vy, z, vz]
  have hline := hasDerivAt_line (Mmodel g r) (Mmodel_differentiable g r) x v 0
  have hM : fderiv ℝ (Mmodel g r) x v = deriv (fun t : ℝ => Mmodel g r (x + t • v)) 0 := by
    simpa using hline.deriv.symm
  rw [hM, hfun]
  have hz0 : z + (0 : ℝ) • vz = z := by simp
  have hy0 : y + (0 : ℝ) * vy = y := by ring
  have hfi_has : ∀ i ∈ Finset.range r,
      HasDerivAt (fi i) (fderiv ℝ (b i) z vz) 0 := by
    intro i hi
    have h := hasDerivAt_line (b i) (g_eval_differentiable (g i)) z vz 0
    simpa [fi, hz0] using h
  have hA_has : HasDerivAt A (∑ i ∈ Finset.range r, fderiv ℝ (b i) z vz) 0 := by
    simpa [A, Finset.sum_fn] using HasDerivAt.sum hfi_has
  have hA0 : HasDerivAt (fun t : ℝ => modelA (y + t * vy))
      (deriv modelA y * vy) 0 := by
    have h := scalar_line_hasDerivAt modelA modelA_differentiable y vy 0
    simpa [hy0] using h
  have hB0 : HasDerivAt (fun t : ℝ => b r (z + t • vz))
      (fderiv ℝ (b r) z vz) 0 := by
    have h := hasDerivAt_line (b r) (g_eval_differentiable (g r)) z vz 0
    simpa [b, hz0] using h
  have hB_has : HasDerivAt B
      ((deriv modelA y * vy) * b r z + modelA y * fderiv ℝ (b r) z vz) 0 := by
    have h := hA0.mul hB0
    simpa [B, Pi.mul_def, hz0, hy0] using h
  have hAB_has := hA_has.add hB_has
  have hder := hAB_has.deriv
  have hfun_add : (fun t : ℝ => A t + B t) = A + B := rfl
  rw [hfun_add, hder]
  simp only [A, B, b, fi, y, vy, z, vz]
  ring

lemma Pfun_fderiv_apply {s : ℕ} (g : ℕ → GaussianTerm s) (k : ℕ)
    (z h : Vec s) :
    fderiv ℝ (Pfun g k) z h =
      ∑ i ∈ Finset.range k, fderiv ℝ (fun w : Vec s => (g i).eval w) z h := by
  classical
  have hline := (hasDerivAt_line (Pfun g k) (Pfun_differentiable g k) z h 0).deriv
  have h0 : z + (0 : ℝ) • h = z := by simp
  have hdiff_line : ∀ i ∈ Finset.range k,
      Differentiable ℝ (fun t : ℝ => (g i).eval (z + t • h)) := by
    intro i hi t
    exact (hasDerivAt_line (fun w : Vec s => (g i).eval w)
      (g_eval_differentiable (g i)) z h t).differentiableAt
  have hderiv_fun : deriv (fun t : ℝ => Pfun g k (z + t • h)) =
      fun t => ∑ i ∈ Finset.range k, deriv (fun t : ℝ => (g i).eval (z + t • h)) t := by
    have hfun : (fun t : ℝ => Pfun g k (z + t • h)) =
        fun t => ∑ i ∈ Finset.range k, (g i).eval (z + t • h) := rfl
    rw [hfun]
    exact deriv_fun_sum_eq (Finset.range k)
      (fun i t => (g i).eval (z + t • h)) hdiff_line
  have hEq : (∑ i ∈ Finset.range k, deriv (fun t : ℝ => (g i).eval (z + t • h)) 0) =
      fderiv ℝ (Pfun g k) z h := by
    have hthis := hline
    rw [hderiv_fun] at hthis
    simpa [h0] using hthis
  rw [← hEq]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have h := (hasDerivAt_line (fun w : Vec s => (g i).eval w)
    (g_eval_differentiable (g i)) z h 0).deriv
  simpa [h0] using h

lemma Pfun_hess_apply {s : ℕ} (g : ℕ → GaussianTerm s) (k : ℕ)
    (z h : Vec s) :
    (fderiv ℝ (fderiv ℝ (Pfun g k)) z h) h =
      ∑ i ∈ Finset.range k,
        (fderiv ℝ (fderiv ℝ (fun w : Vec s => (g i).eval w)) z h) h := by
  classical
  have hline := line_second_deriv (Pfun g k) (Pfun_differentiable g k)
    (Pfun_fderiv_differentiable g k) z h 0
  have h0 : z + (0 : ℝ) • h = z := by simp
  have hdiff_line : ∀ i ∈ Finset.range k,
      Differentiable ℝ (fun t : ℝ => (g i).eval (z + t • h)) := by
    intro i hi t
    exact (hasDerivAt_line (fun w : Vec s => (g i).eval w)
      (g_eval_differentiable (g i)) z h t).differentiableAt
  have hdiff_line2 : ∀ i ∈ Finset.range k,
      Differentiable ℝ (deriv (fun t : ℝ => (g i).eval (z + t • h))) := by
    intro i hi
    have hEq : deriv (fun t : ℝ => (g i).eval (z + t • h)) =
        fun t => fderiv ℝ (fun w : Vec s => (g i).eval w) (z + t • h) h := by
      funext t
      exact (hasDerivAt_line (fun w : Vec s => (g i).eval w)
        (g_eval_differentiable (g i)) z h t).deriv
    rw [hEq]
    intro t
    exact (hasDerivAt_line_grad (fun w : Vec s => (g i).eval w)
      (g_eval_fderiv_differentiable (g i)) z h t).differentiableAt
  have hderiv_fun : deriv (deriv (fun t : ℝ => Pfun g k (z + t • h))) =
      fun t => ∑ i ∈ Finset.range k,
        deriv (deriv (fun t : ℝ => (g i).eval (z + t • h))) t := by
    have hfun : (fun t : ℝ => Pfun g k (z + t • h)) =
        fun t => ∑ i ∈ Finset.range k, (g i).eval (z + t • h) := rfl
    rw [hfun]
    exact deriv_deriv_sum_eq (Finset.range k)
      (fun i t => (g i).eval (z + t • h)) hdiff_line hdiff_line2
  have hEq : (∑ i ∈ Finset.range k,
        deriv (deriv (fun t : ℝ => (g i).eval (z + t • h))) 0) =
      (fderiv ℝ (fderiv ℝ (Pfun g k)) z h) h := by
    have hthis := hline
    rw [hderiv_fun] at hthis
    simpa [h0] using hthis
  rw [← hEq]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have h := line_second_deriv (fun w : Vec s => (g i).eval w)
    (g_eval_differentiable (g i)) (g_eval_fderiv_differentiable (g i)) z h 0
  simpa [h0] using h

lemma Mmodel_hess_line {s : ℕ} (g : ℕ → GaussianTerm s) (r : ℕ)
    (x v : Vec (s + 1)) :
    (fderiv ℝ (fderiv ℝ (Mmodel g r)) x v) v =
      (∑ i ∈ Finset.range r,
        (fderiv ℝ (fderiv ℝ (fun z : Vec s => (g i).eval z))
          (tailVec x) (tailVec v)) (tailVec v)) +
      termL2 modelA (fun z : Vec s => (g r).eval z)
        (x 0) (v 0) (tailVec x) (tailVec v) := by
  classical
  let y : ℝ := x 0
  let vy : ℝ := v 0
  let z : Vec s := tailVec x
  let vz : Vec s := tailVec v
  let b : ℕ → Vec s → ℝ := fun i w => (g i).eval w
  let fi : ℕ → ℝ → ℝ := fun i t => b i (z + t • vz)
  let A : ℝ → ℝ := fun t => ∑ i ∈ Finset.range r, fi i t
  let B : ℝ → ℝ := fun t => modelA (y + t * vy) * b r (z + t • vz)
  have hfun : (fun t : ℝ => Mmodel g r (x + t • v)) = fun t => A t + B t := by
    funext t
    have htail := tailVec_add_smul x v t
    have hcoord : (x + t • v) 0 = y + t * vy := by
      simp [y, vy, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Mmodel, Pfun, A, B, fi, b, htail, hcoord, y, vy, z, vz]
  have hH : deriv (deriv (fun t : ℝ => Mmodel g r (x + t • v))) 0 =
      (fderiv ℝ (fderiv ℝ (Mmodel g r)) x v) v := by
    have h := line_second_deriv (Mmodel g r) (Mmodel_differentiable g r)
      (Mmodel_fderiv_differentiable g r) x v 0
    simpa using h
  rw [← hH, hfun]
  have hz0 : z + (0 : ℝ) • vz = z := by simp
  have hy0 : y + (0 : ℝ) * vy = y := by ring
  have hfi_diff : ∀ i ∈ Finset.range r, Differentiable ℝ (fi i) := by
    intro i hi t
    exact (hasDerivAt_line (b i) (g_eval_differentiable (g i)) z vz t).differentiableAt
  have hfi2_diff : ∀ i ∈ Finset.range r, Differentiable ℝ (deriv (fi i)) := by
    intro i hi
    have hEq : deriv (fi i) = fun t : ℝ => fderiv ℝ (b i) (z + t • vz) vz := by
      funext t
      exact (hasDerivAt_line (b i) (g_eval_differentiable (g i)) z vz t).deriv
    rw [hEq]
    intro t
    exact (hasDerivAt_line_grad (b i) (g_eval_fderiv_differentiable (g i)) z vz t).differentiableAt
  have hA_diff : Differentiable ℝ A := by
    have h : Differentiable ℝ (fun t : ℝ => ∑ i ∈ Finset.range r, fi i t) :=
      by simpa [Finset.sum_fn] using (Differentiable.sum hfi_diff)
    simpa [A] using h
  have hscalar_diff : Differentiable ℝ (fun t : ℝ => modelA (y + t * vy)) :=
    fun t => (scalar_line_hasDerivAt modelA modelA_differentiable y vy t).differentiableAt
  have hbline_diff : Differentiable ℝ (fun t : ℝ => b r (z + t • vz)) :=
    fun t => (hasDerivAt_line (b r) (g_eval_differentiable (g r)) z vz t).differentiableAt
  have hB_diff : Differentiable ℝ B := by
    have h := hscalar_diff.mul hbline_diff
    simpa [B, Pi.mul_def] using h
  have hderA : deriv A = fun t : ℝ =>
      ∑ i ∈ Finset.range r, fderiv ℝ (b i) (z + t • vz) vz := by
    have hfunA : A = fun t : ℝ => ∑ i ∈ Finset.range r, fi i t := rfl
    rw [hfunA, deriv_fun_sum_eq (Finset.range r) fi hfi_diff]
    funext t
    refine Finset.sum_congr rfl ?_
    intro i hi
    exact (hasDerivAt_line (b i) (g_eval_differentiable (g i)) z vz t).deriv
  have hA2at : DifferentiableAt ℝ (deriv A) 0 := by
    rw [hderA]
    have hsum_has : HasDerivAt (fun t : ℝ =>
        ∑ i ∈ Finset.range r, fderiv ℝ (b i) (z + t • vz) vz)
        (∑ i ∈ Finset.range r, (fderiv ℝ (fderiv ℝ (b i)) z vz) vz) 0 := by
      have hsum := HasDerivAt.sum (u := Finset.range r)
        (A := fun i t => fderiv ℝ (b i) (z + t • vz) vz)
        (A' := fun i => (fderiv ℝ (fderiv ℝ (b i)) z vz) vz)
        (fun i hi => by
          have h := hasDerivAt_line_grad (b i) (g_eval_fderiv_differentiable (g i)) z vz 0
          simpa [hz0] using h)
      simpa [Finset.sum_fn] using hsum
    exact hsum_has.differentiableAt
  have hB2at : DifferentiableAt ℝ (deriv B) 0 := by
    have h := product_line_deriv_hasDerivAt modelA (b r)
      modelA_differentiable modelA_deriv_differentiable
      (g_eval_differentiable (g r)) (g_eval_fderiv_differentiable (g r)) y vy z vz
    have h' : HasDerivAt (deriv B) (termL2 modelA (b r) y vy z vz) 0 := by
      simpa [B] using h
    exact h'.differentiableAt
  have hadd := deriv_deriv_add_at hA_diff hB_diff hA2at hB2at
  rw [hadd]
  have hAsecond : deriv (deriv A) 0 =
      ∑ i ∈ Finset.range r, (fderiv ℝ (fderiv ℝ (b i)) z vz) vz := by
    have hfunA : A = fun t : ℝ => ∑ i ∈ Finset.range r, fi i t := rfl
    rw [hfunA, deriv_deriv_sum_eq (Finset.range r) fi hfi_diff hfi2_diff]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have h := line_second_deriv (b i) (g_eval_differentiable (g i))
      (g_eval_fderiv_differentiable (g i)) z vz 0
    simpa [fi, hz0] using h
  have hBsecond : deriv (deriv B) 0 =
      termL2 modelA (b r) y vy z vz := by
    have h := product_line_second_l2 modelA (b r)
      modelA_differentiable modelA_deriv_differentiable
      (g_eval_differentiable (g r)) (g_eval_fderiv_differentiable (g r)) y vy z vz
    simpa [B] using h
  rw [hAsecond, hBsecond]

end GmmUniversal
