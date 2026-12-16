module

public import Lemmas.Defs

@[expose] public section

set_option autoImplicit false

namespace GmmUniversal

lemma dotProduct_mulVec_eq_quadForm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Vec d) :
    v ⬝ᵥ M.mulVec v = quadForm M v := by
  simp only [dotProduct, Matrix.mulVec, quadForm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma posDefMat_det_pos {d : ℕ} (P : PosDefMat d) : 0 < P.mat.det := by
  have hHerm : P.mat.IsHermitian :=
    Matrix.IsHermitian.ext (fun i j => by simpa using P.symm j i)
  have hpos : ∀ v : Vec d, v ≠ 0 → 0 < star v ⬝ᵥ P.mat.mulVec v := by
    intro v hv
    have hstar : star v = v := by funext i; simp
    rw [hstar, dotProduct_mulVec_eq_quadForm]
    apply P.pos v
    by_contra hcon
    push Not at hcon
    exact hv (funext hcon)
  have hPD : P.mat.PosDef := (Matrix.posDef_iff_dotProduct_mulVec).mpr ⟨hHerm, hpos⟩
  exact hPD.det_pos

lemma isNondegMode_const_mul_univ {d : ℕ} {f : Vec d → ℝ} {x : Vec d} {c : ℝ} (hc : 0 < c)
    (h : IsNondegMode f x) : IsNondegMode (fun y => c * f y) x := by
  obtain ⟨hdiff, hderiv, hdiff2, hhess⟩ := h
  have hF : (fun y => c * f y) = c • f := by
    funext y
    simp [smul_eq_mul]
  have h1 : fderiv ℝ (fun y => c * f y) = c • fderiv ℝ f := by
    rw [hF]
    exact fderiv_const_smul_field c
  have h2 : fderiv ℝ (fderiv ℝ (fun y => c * f y)) = c • fderiv ℝ (fderiv ℝ f) := by
    rw [h1]
    exact fderiv_const_smul_field (f := fderiv ℝ f) c
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hF]
    exact hdiff.const_smul c
  · rw [h1]
    simp [hderiv]
  · rw [h1]
    exact hdiff2.const_smul c
  · intro v hv
    have hA : fderiv ℝ (fderiv ℝ (fun y => c * f y)) x = c • fderiv ℝ (fderiv ℝ f) x := by
      rw [h2]
      rw [Pi.smul_apply]
    rw [hA]
    have hsmul : ((c • fderiv ℝ (fderiv ℝ f) x) v) v
        = c * ((fderiv ℝ (fderiv ℝ f) x) v) v := by
      simp [smul_eq_mul]
    rw [hsmul]
    exact mul_neg_of_pos_of_neg hc (hhess v hv)

lemma hasAtLeastModes_const_mul {d : ℕ} {f : Vec d → ℝ} {c : ℝ} (hc : 0 < c) {N : ℕ}
    (h : HasAtLeastModes f N) : HasAtLeastModes (fun y => c * f y) N := by
  obtain ⟨p, hinj, hp⟩ := h
  exact ⟨p, hinj, fun j => isNondegMode_const_mul_univ hc (hp j)⟩

theorem term_sum_to_mixture (d k N : ℕ) (hk : 1 ≤ k) (g : ℕ → GaussianTerm d)
    (h : HasAtLeastModes (fun x => ∑ i ∈ Finset.range k, (g i).eval x) N) :
    ∃ M : GaussianMixture d k, HasAtLeastModes M.eval N := by
  classical
  let C0 : ℝ := 1 / (2 * Real.pi) ^ ((d : ℝ) / 2)
  have hC0 : 0 < C0 := by
    have h2pi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
    have hpow : 0 < (2 * Real.pi) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos h2pi _
    exact div_pos zero_lt_one hpow
  have hdet : ∀ i, 0 < (g i).prec.mat.det := fun i => posDefMat_det_pos (g i).prec
  let w : Fin k → ℝ := fun i => (g i.val).coeff / (C0 * Real.sqrt (g i.val).prec.mat.det)
  have hwpos : ∀ i, 0 < w i := by
    intro i
    exact div_pos (g i.val).coeff_pos
      (mul_pos hC0 (Real.sqrt_pos.mpr (hdet i.val)))
  let S : ℝ := ∑ i, w i
  have hSpos : 0 < S := by
    have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact Finset.sum_pos (fun i _ => hwpos i) hne
  have hSne : S ≠ 0 := ne_of_gt hSpos
  let M : GaussianMixture d k :=
    { mean := fun i => (g i.val).mean
      prec := fun i => (g i.val).prec
      weight := fun i => w i / S
      weight_pos := fun i => div_pos (hwpos i) hSpos
      weight_sum := by
        show ∑ i : Fin k, w i / S = 1
        rw [← Finset.sum_div]
        change S / S = 1
        exact div_self hSne }
  have hMeval : ∀ x : Vec d, M.eval x = (1 / S) * (∑ i ∈ Finset.range k, (g i).eval x) := by
    intro x
    have hterm : ∀ i : Fin k,
        M.weight i * gaussianDensity d (M.mean i) (M.prec i) x
          = (1 / S) * (g i.val).eval x := by
      intro i
      have hP : (2 * Real.pi) ^ ((d : ℝ) / 2) ≠ 0 := by
        have h2pi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
        exact ne_of_gt (Real.rpow_pos_of_pos h2pi _)
      have hsq : Real.sqrt (g i.val).prec.mat.det ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (hdet i.val))
      show (w i / S) * gaussianDensity d (g i.val).mean (g i.val).prec x
          = (1 / S) * (g i.val).eval x
      simp only [w, C0, gaussianDensity, GaussianTerm.eval]
      field_simp [hP, hsq, hSne]
    rw [GaussianMixture.eval]
    have hcongr : ∑ i : Fin k, M.weight i * gaussianDensity d (M.mean i) (M.prec i) x
        = ∑ i : Fin k, (1 / S) * (g i.val).eval x :=
      Finset.sum_congr rfl (fun i _ => hterm i)
    rw [hcongr, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i => (g i).eval x) k]
  refine ⟨M, ?_⟩
  have hscale : HasAtLeastModes
      (fun x => (1 / S) * (∑ i ∈ Finset.range k, (g i).eval x)) N :=
    hasAtLeastModes_const_mul (one_div_pos.mpr hSpos) h
  have heq : (fun x => (1 / S) * (∑ i ∈ Finset.range k, (g i).eval x)) = M.eval := by
    funext x
    exact (hMeval x).symm
  rw [heq] at hscale
  exact hscale

end GmmUniversal
