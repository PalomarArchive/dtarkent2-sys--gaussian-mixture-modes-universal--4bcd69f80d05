module

public import Lemmas.Pang.Hessian
public import Mathlib

@[expose] public section

set_option autoImplicit false
open Set Filter
open scoped Topology

namespace GmmUniversal

lemma tailVec_cons_zero {s : ℕ} (z : Vec s) :
    tailVec (Fin.cons (0 : ℝ) z) = z := by
  funext j; simp [tailVec]

lemma cons_zero_zero {s : ℕ} (z : Vec s) : (Fin.cons (0 : ℝ) z : Vec (s + 1)) 0 = 0 := by
  simp

lemma g_eval_pos {s : ℕ} (g : GaussianTerm s) (z : Vec s) : 0 < g.eval z := by
  unfold GaussianTerm.eval
  exact mul_pos g.coeff_pos (Real.exp_pos _)

lemma eq_zero_of_zero_tail {s : ℕ} {v : Vec (s + 1)}
    (h0 : v 0 = 0) (ht : tailVec v = 0) : v = 0 := by
  funext i
  induction i using Fin.cases with
  | zero => simpa using h0
  | succ j =>
      have := congr_fun ht j
      simpa [tailVec] using this

lemma Mmodel_isNondegMode {s : ℕ} (g : ℕ → GaussianTerm s) (r : ℕ)
    (z0 : Vec s)
    (hmode : IsNondegMode (Pfun g (r + 1)) z0) :
    IsNondegMode (Mmodel g r) (Fin.cons (0 : ℝ) z0) := by
  classical
  let x0 : Vec (s + 1) := Fin.cons (0 : ℝ) z0
  have hx0_tail : tailVec x0 = z0 := tailVec_cons_zero z0
  have hx0_zero : x0 0 = 0 := cons_zero_zero z0
  have hA0 : modelA 0 = 1 := by simp [modelA]
  have hAder0 : deriv modelA 0 = 0 := by
    rw [modelA_deriv]; simp [modelA]
  have hAder20 : deriv (deriv modelA) 0 = -1 := by
    have h := (modelA_hasDerivAt_deriv 0).deriv
    simpa [hA0] using h
  have hMdiff : DifferentiableAt ℝ (Mmodel g r) x0 :=
    (Mmodel_differentiable g r) x0
  have hM2 : DifferentiableAt ℝ (fderiv ℝ (Mmodel g r)) x0 :=
    (Mmodel_fderiv_differentiable g r) x0
  have hgrad : fderiv ℝ (Mmodel g r) x0 = 0 := by
    ext v
    have h := Mmodel_first_line g r x0 v
    have h1 : fderiv ℝ (Mmodel g r) x0 v =
        (∑ i ∈ Finset.range r,
          fderiv ℝ (fun z : Vec s => (g i).eval z) z0 (tailVec v)) +
        fderiv ℝ (fun z : Vec s => (g r).eval z) z0 (tailVec v) := by
      rw [h]
      simp only [hx0_tail, hx0_zero, hAder0, hA0, zero_mul, one_mul, add_zero]
    have hP := Pfun_fderiv_apply g (r + 1) z0 (tailVec v)
    have hP0 : fderiv ℝ (Pfun g (r + 1)) z0 (tailVec v) = 0 := by
      rw [hmode.2.1]
      simp
    have hsum0 : (∑ i ∈ Finset.range (r + 1),
        fderiv ℝ (fun z : Vec s => (g i).eval z) z0 (tailVec v)) = 0 := by
      rw [← hP]
      exact hP0
    have hsum_split : (∑ i ∈ Finset.range (r + 1),
        fderiv ℝ (fun z : Vec s => (g i).eval z) z0 (tailVec v)) =
        (∑ i ∈ Finset.range r,
          fderiv ℝ (fun z : Vec s => (g i).eval z) z0 (tailVec v)) +
        fderiv ℝ (fun z : Vec s => (g r).eval z) z0 (tailVec v) := by
      rw [Finset.sum_range_succ]
    rw [h1, ← hsum_split]
    exact hsum0
  refine ⟨hMdiff, hgrad, hM2, ?_⟩
  intro v hv
  change (fderiv ℝ (fderiv ℝ (Mmodel g r)) x0 v) v < 0
  have hH := Mmodel_hess_line g r x0 v
  have hH' : (fderiv ℝ (fderiv ℝ (Mmodel g r)) x0 v) v =
      (∑ i ∈ Finset.range r,
        (fderiv ℝ (fderiv ℝ (fun z : Vec s => (g i).eval z))
          z0 (tailVec v)) (tailVec v)) +
      termL2 modelA (fun z : Vec s => (g r).eval z)
        0 (v 0) z0 (tailVec v) := by
    rw [hH]
    simp only [hx0_tail, hx0_zero]
  have hterm : termL2 modelA (fun z : Vec s => (g r).eval z)
      0 (v 0) z0 (tailVec v) =
      -((v 0) ^ 2) * (g r).eval z0 +
        (fderiv ℝ (fderiv ℝ (fun z : Vec s => (g r).eval z)) z0 (tailVec v)) (tailVec v) := by
    simp only [termL2, hAder20, hAder0, hA0, zero_mul, mul_zero, one_mul]
    ring
  have hPhess := Pfun_hess_apply g (r + 1) z0 (tailVec v)
  have hsumhess : (∑ i ∈ Finset.range r,
        (fderiv ℝ (fderiv ℝ (fun z : Vec s => (g i).eval z))
          z0 (tailVec v)) (tailVec v)) +
        (fderiv ℝ (fderiv ℝ (fun z : Vec s => (g r).eval z))
          z0 (tailVec v)) (tailVec v) =
      (fderiv ℝ (fderiv ℝ (Pfun g (r + 1))) z0 (tailVec v)) (tailVec v) := by
    have hsplit : (∑ i ∈ Finset.range (r + 1),
        (fderiv ℝ (fderiv ℝ (fun z : Vec s => (g i).eval z))
          z0 (tailVec v)) (tailVec v)) =
        (∑ i ∈ Finset.range r,
          (fderiv ℝ (fderiv ℝ (fun z : Vec s => (g i).eval z))
            z0 (tailVec v)) (tailVec v)) +
        (fderiv ℝ (fderiv ℝ (fun z : Vec s => (g r).eval z))
          z0 (tailVec v)) (tailVec v) := by
      rw [Finset.sum_range_succ]
    rw [← hsplit, ← hPhess]
  rw [hH', hterm]
  have hsumrewrite : (∑ i ∈ Finset.range r,
        (fderiv ℝ (fderiv ℝ (fun z : Vec s => (g i).eval z))
          z0 (tailVec v)) (tailVec v)) +
      (-((v 0) ^ 2) * (g r).eval z0 +
        (fderiv ℝ (fderiv ℝ (fun z : Vec s => (g r).eval z))
          z0 (tailVec v)) (tailVec v)) =
      (fderiv ℝ (fderiv ℝ (Pfun g (r + 1))) z0 (tailVec v)) (tailVec v) -
        ((v 0) ^ 2) * (g r).eval z0 := by
    have := hsumhess
    linarith
  rw [hsumrewrite]
  have htail_zero_or_ne : tailVec v = 0 ∨ tailVec v ≠ 0 := eq_or_ne _ _
  have hgpos : 0 < (g r).eval z0 := g_eval_pos (g r) z0
  have hsq_nonneg : 0 ≤ (v 0) ^ 2 := sq_nonneg _
  rcases htail_zero_or_ne with htz | htz
  · have hv0ne : v 0 ≠ 0 := by
      intro hv0
      apply hv
      exact eq_zero_of_zero_tail hv0 htz
    have hv0sq : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero hv0ne
    have hpzero : (fderiv ℝ (fderiv ℝ (Pfun g (r + 1))) z0 (tailVec v)) (tailVec v) = 0 := by
      rw [htz]; simp
    rw [hpzero]
    have hprod : 0 < ((v 0) ^ 2) * (g r).eval z0 :=
      mul_pos hv0sq hgpos
    nlinarith
  · have hmode_neg := hmode.2.2.2 (tailVec v) htz
    nlinarith

end GmmUniversal
