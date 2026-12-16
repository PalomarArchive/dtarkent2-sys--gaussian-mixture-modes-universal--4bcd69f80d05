module

public import Lemmas.Planar.CrossAux2

@[expose] public section

set_option autoImplicit false

namespace GmmUniversal

lemma dot2_sep {c c' : Fin 3} (hc : c ≠ c') (v : Vec 2)
    (h1 : dot2 (dirn c) v = 0) (h2 : dot2 (dirn c') v = 0) : v = 0 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  fin_cases c <;> fin_cases c' <;> simp at hc
  all_goals
    funext k
    fin_cases k <;>
      (simp [dot2, dirn, Fin.sum_univ_two] at h1 h2 ⊢
       nlinarith [h1, h2, h3, hsqpos])

lemma hessian_bound_at {k : ℕ} {c c' c'' : Fin 3} (hc : c ≠ c')
    (h1 : c'' ≠ c) (h2 : c'' ≠ c') {i j : ℤ} (hi : i ∈ ivs k c) (hj : j ∈ ivs k c')
    {x : Vec 2} {u v : ℝ} (huc : ridgeRes c i x = u) (hvc : ridgeRes c' j x = v)
    (hu : |u| ≤ 9 / 50) (hv : |v| ≤ 9 / 50) (d : Vec 2) :
    (fderiv ℝ (fderiv ℝ (ridgeSum k)) x d) d ≤
      -crossC0 * ((dot2 (dirn c) d) ^ 2 + (dot2 (dirn c') d) ^ 2) := by
  set U : ℝ := dot2 (dirn c) d with hUdef
  set V : ℝ := dot2 (dirn c') d with hVdef
  have hres_sum : (fderiv ℝ (fderiv ℝ (ridgeSum k)) x d) d =
      ∑ p ∈ pref k, psiR (ridgeRes p.1 p.2 x) * (dot2 (dirn p.1) d) ^ 2 := by
    rw [ridgeSum_hessian_apply]
    refine Finset.sum_congr rfl ?_
    intro p hp
    unfold psiR
    ring
  rw [hres_sum]
  let F : Fin 3 → ℝ :=
    fun cc => ∑ l ∈ ivs k cc, psiR (ridgeRes cc l x) * (dot2 (dirn cc) d) ^ 2
  have hfam_eq : ∑ p ∈ pref k, psiR (ridgeRes p.1 p.2 x) * (dot2 (dirn p.1) d) ^ 2 =
      F c + F c' + F c'' := by
    have hrew : ∑ p ∈ pref k, psiR (ridgeRes p.1 p.2 x) * (dot2 (dirn p.1) d) ^ 2 =
        ∑ cc : Fin 3, F cc := by
      rw [sum_pref_eq k (fun p => psiR (ridgeRes p.1 p.2 x) * (dot2 (dirn p.1) d) ^ 2)]
    rw [hrew]
    exact sum_fin3_three c c' c'' hc h1 h2 F
  rw [hfam_eq]
  have hFc : F c ≤ (-crossA + 2 / 799) * U ^ 2 := by
    have hsum := family_sum_bound_c (k := k) (c := c) (i := i) hi huc hu
    have hEq : F c = (∑ l ∈ ivs k c, psiR (ridgeRes c l x)) * (dot2 (dirn c) d) ^ 2 := by
      dsimp [F]
      rw [Finset.sum_mul]
    rw [hEq, hUdef]
    exact mul_le_mul_of_nonneg_right hsum (sq_nonneg U)
  have hFc' : F c' ≤ (-crossA + 2 / 799) * V ^ 2 := by
    have hsum := family_sum_bound_c (k := k) (c := c') (i := j) hj hvc hv
    have hEq : F c' = (∑ l ∈ ivs k c', psiR (ridgeRes c' l x)) * (dot2 (dirn c') d) ^ 2 := by
      dsimp [F]
      rw [Finset.sum_mul]
    rw [hEq, hVdef]
    exact mul_le_mul_of_nonneg_right hsum (sq_nonneg V)
  have hdotc'' : dot2 (dirn c'') d = -(U + V) := by
    have hdir := third_dirn c c' c'' hc h1 h2
    rw [hdir, dot2_neg_left, dot2_add_left, hUdef, hVdef]
  have hFc'' : F c'' ≤ ((3 / 10 + 1 / 6) + 2 / 799) * (U + V) ^ 2 := by
    have hsum := family_sum_bound_third (k := k) hc h1 h2 i j huc hvc hu hv
    have hEq : F c'' =
        (∑ l ∈ ivs k c'', psiR (ridgeRes c'' l x)) * (dot2 (dirn c'') d) ^ 2 := by
      dsimp [F]
      rw [Finset.sum_mul]
    rw [hEq, hdotc'']
    have hsq : (-(U + V)) ^ 2 = (U + V) ^ 2 := by ring
    rw [hsq]
    exact mul_le_mul_of_nonneg_right hsum (sq_nonneg (U + V))
  have hsum_le : F c + F c' + F c'' ≤
      (-crossA + 2 / 799) * U ^ 2 + (-crossA + 2 / 799) * V ^ 2 +
        ((3 / 10 + 1 / 6) + 2 / 799) * (U + V) ^ 2 := by
    linarith [hFc, hFc', hFc'']
  have hUV : (U + V) ^ 2 ≤ 2 * (U ^ 2 + V ^ 2) := by
    nlinarith [sq_nonneg (U - V)]
  have hcoef_nonneg : (0 : ℝ) ≤ (3 / 10 + 1 / 6) + 2 / 799 := by norm_num
  have hthird_le : ((3 / 10 + 1 / 6) + 2 / 799) * (U + V) ^ 2 ≤
      ((3 / 10 + 1 / 6) + 2 / 799) * (2 * (U ^ 2 + V ^ 2)) :=
    mul_le_mul_of_nonneg_left hUV hcoef_nonneg
  have hfinal : (-crossA + 2 / 799) * U ^ 2 + (-crossA + 2 / 799) * V ^ 2 +
      ((3 / 10 + 1 / 6) + 2 / 799) * (U + V) ^ 2 ≤ -crossC0 * (U ^ 2 + V ^ 2) := by
    calc (-crossA + 2 / 799) * U ^ 2 + (-crossA + 2 / 799) * V ^ 2 +
          ((3 / 10 + 1 / 6) + 2 / 799) * (U + V) ^ 2
        ≤ (-crossA + 2 / 799) * U ^ 2 + (-crossA + 2 / 799) * V ^ 2 +
            ((3 / 10 + 1 / 6) + 2 / 799) * (2 * (U ^ 2 + V ^ 2)) := by linarith [hthird_le]
      _ = -crossC0 * (U ^ 2 + V ^ 2) := by unfold crossC0; ring
  exact le_trans hsum_le hfinal

end GmmUniversal
