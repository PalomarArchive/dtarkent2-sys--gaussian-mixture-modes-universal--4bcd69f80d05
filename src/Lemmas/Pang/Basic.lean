module

public import Lemmas.Defs
public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace GmmUniversal

lemma quadForm_zero {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) :
    quadForm P (fun _ => 0) = 0 := by
  simp [quadForm]

lemma PosDefMat.quadForm_nonneg {d : ℕ} (P : PosDefMat d) (v : Vec d) :
    0 ≤ quadForm P.mat v := by
  by_cases h : ∃ i, v i ≠ 0
  · exact le_of_lt (P.pos v h)
  · have hv : v = fun _ => 0 := by
      funext i
      by_contra hi
      exact h ⟨i, hi⟩
    rw [hv, quadForm_zero]

noncomputable def blockMat {s : ℕ} (alpha : ℝ) (B : Matrix (Fin s) (Fin s) ℝ) :
    Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ :=
  Matrix.of fun p q =>
    Fin.cases (Fin.cases alpha (fun _ => 0) q)
      (fun p' => Fin.cases 0 (fun q' => B p' q') q) p

lemma quadForm_blockMat {s : ℕ} (alpha : ℝ) (B : Matrix (Fin s) (Fin s) ℝ)
    (v : Vec (s + 1)) :
    quadForm (blockMat alpha B) v =
      alpha * (v 0) ^ 2 + quadForm B (fun i => v i.succ) := by
  unfold quadForm
  simp only [blockMat, Matrix.of_apply]
  simp_rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero, zero_add, add_zero,
    Finset.sum_const_zero]
  ring

lemma blockMat_symm {s : ℕ} (alpha : ℝ) (B : Matrix (Fin s) (Fin s) ℝ)
    (hB : ∀ i j, B i j = B j i) :
    ∀ p q, blockMat alpha B p q = blockMat alpha B q p := by
  intro p q
  induction p using Fin.cases with
  | zero =>
      induction q using Fin.cases with
      | zero => simp [blockMat]
      | succ q' => simp [blockMat]
  | succ p' =>
      induction q using Fin.cases with
      | zero => simp [blockMat]
      | succ q' => simp [blockMat, hB p' q']

lemma tail_ne_zero_of_cons_eq_zero {s : ℕ} (v : Vec (s + 1)) (h0 : v 0 = 0)
    (hv : ∃ i, v i ≠ 0) : ∃ j : Fin s, v j.succ ≠ 0 := by
  rcases hv with ⟨i, hi⟩
  induction i using Fin.cases with
  | zero => exact absurd h0 hi
  | succ j => exact ⟨j, hi⟩

lemma blockMat_pos {s : ℕ} (alpha : ℝ) (halpha : 0 < alpha)
    (B : PosDefMat s) :
    ∀ v : Vec (s + 1), (∃ i, v i ≠ 0) → 0 < quadForm (blockMat alpha B.mat) v := by
  intro v hv
  rw [quadForm_blockMat]
  by_cases h0 : v 0 = 0
  · have htail : ∃ j : Fin s, v j.succ ≠ 0 := tail_ne_zero_of_cons_eq_zero v h0 hv
    have hpos := B.pos (fun j => v j.succ) htail
    rw [h0]
    simpa using hpos
  · have hsq : 0 < (v 0) ^ 2 := by positivity
    have hnonneg : 0 ≤ quadForm B.mat (fun i => v i.succ) := B.quadForm_nonneg _
    nlinarith [mul_pos halpha hsq]

noncomputable def liftTerm {s : ℕ} (eps : ℝ) (heps : 0 < eps)
    (g : GaussianTerm s) (i : ℕ) : GaussianTerm (s + 1) :=
  { mean := Fin.cons (eps ^ (3 * i + 1)) g.mean
    prec := {
      mat := blockMat (1 / (eps ^ (3 * i)) ^ 2) g.prec.mat
      symm := blockMat_symm _ _ g.prec.symm
      pos := blockMat_pos _ (by positivity) g.prec
    }
    coeff := g.coeff
    coeff_pos := g.coeff_pos }

lemma liftTerm_eval_cons {s : ℕ} (eps : ℝ) (heps : 0 < eps) (g : GaussianTerm s)
    (i : ℕ) (y : ℝ) (z : Vec s) :
    (liftTerm eps heps g i).eval (Fin.cons y z) =
      Real.exp (-(1 / 2 : ℝ) * ((y - eps ^ (3 * i + 1)) / (eps ^ (3 * i))) ^ 2) * g.eval z := by
  unfold GaussianTerm.eval
  simp only [liftTerm]
  let sigma : ℝ := eps ^ (3 * i)
  have hsigma : 0 < sigma := pow_pos heps _
  have hmean : (fun j => Fin.cons y z j - Fin.cons (eps ^ (3 * i + 1)) g.mean j) =
      Fin.cons (y - eps ^ (3 * i + 1)) (fun k => z k - g.mean k) := by
    funext j
    induction j using Fin.cases with
    | zero => simp
    | succ j' => simp
  rw [hmean, quadForm_blockMat]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have hblock : (1 / (eps ^ (3 * i)) ^ 2) * (y - eps ^ (3 * i + 1)) ^ 2 =
      ((y - eps ^ (3 * i + 1)) / sigma) ^ 2 := by
    simp only [sigma, div_pow, one_div]
    field_simp [hsigma.ne']
  rw [hblock]
  have hexp : -(1 / 2 : ℝ) *
      (((y - eps ^ (3 * i + 1)) / sigma) ^ 2 +
        quadForm g.prec.mat (fun k => z k - g.mean k)) =
      (-(1 / 2 : ℝ) * ((y - eps ^ (3 * i + 1)) / sigma) ^ 2) +
        (-(1 / 2 : ℝ) * quadForm g.prec.mat (fun k => z k - g.mean k)) := by ring
  rw [hexp, Real.exp_add]
  simp only [sigma]
  ring_nf

end GmmUniversal
