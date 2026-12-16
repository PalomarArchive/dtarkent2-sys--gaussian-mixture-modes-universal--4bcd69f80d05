module

public import Lemmas.Planar.TgAltCombine
public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3000000
open Filter
open scoped Topology

namespace GmmUniversal

lemma isNondegMode_const_mul {f : Vec 2 → ℝ} {x : Vec 2} {c : ℝ}
    (hc : 0 < c) (hf : ContDiff ℝ 2 f) (h : IsNondegMode f x) :
    IsNondegMode (fun y => c * f y) x := by
  let g : Vec 2 → ℝ := fun y => c * f y
  have hg_eq : g = fun y => c • f y := by funext y; simp [g]
  have hfderiv_eq : fderiv ℝ g = fun y => c • fderiv ℝ f y := by
    funext y
    have hfy : DifferentiableAt ℝ f y := (hf.differentiable (by norm_num)) y
    rw [hg_eq]
    exact (hfy.hasFDerivAt.const_smul c).fderiv
  have hg_diff : DifferentiableAt ℝ g x := by
    rw [hg_eq]
    exact (h.1.hasFDerivAt.const_smul c).differentiableAt
  have hg_zero : fderiv ℝ g x = 0 := by
    rw [hfderiv_eq]
    change c • fderiv ℝ f x = 0
    rw [h.2.1, smul_zero]
  have hg_diff2 : DifferentiableAt ℝ (fderiv ℝ g) x := by
    rw [hfderiv_eq]
    exact h.2.2.1.const_smul c
  have hg_hess : fderiv ℝ (fderiv ℝ g) x = c • fderiv ℝ (fderiv ℝ f) x := by
    rw [hfderiv_eq]
    exact (h.2.2.1.hasFDerivAt.const_smul c).fderiv
  refine ⟨hg_diff, hg_zero, hg_diff2, ?_⟩
  intro v hv
  rw [hg_hess]
  have hneg := h.2.2.2 v hv
  change (c • fderiv ℝ (fderiv ℝ f) x) v v < 0
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  exact mul_neg_of_pos_of_neg hc hneg

lemma tgSumU_outer_modes {K k : ℕ} {δ : ℝ} (e : ℕ → Fin 3 × ℤ)
    (he_inj : Function.Injective e) (he_img : ∀ k, (Finset.range k).image e = pref k)
    (hk1 : 1 ≤ k) (hkK : k ≤ K) (hgood : goodDelta K δ)
    {σ : ℝ} (hσ1 : 1 ≤ σ)
    (hCoff : 2 * tgDmax K δ + 1 ≤ tgSmin K δ * σ / 2)
    (hB1 : 384 * (k : ℝ) / (tgSmin K δ ^ 2 / 16) ^ 3 < σ)
    (hB2 : 768 * (k : ℝ) / (tgSmin K δ ^ 2 / 8) ^ 3 < σ) :
    ∃ modes : Fin k → Vec 2, Function.Injective modes ∧
      (∀ i, IsNondegMode (tgSumU K δ k (1 / σ)) (modes i)) ∧
      (∀ i, TgAltSlab.distSq (ptOf (modes i))
        (TgAltSlab.liftedMean (enumSlab K δ e k i) σ) < (1 / 2 : ℝ) ^ 2) := by
  classical
  have hex : ∀ i0 : Fin k, ∃ p : Vec 2,
      IsNondegMode (tgSumU K δ k (1 / σ)) p ∧
      TgAltSlab.distSq (ptOf p) (TgAltSlab.liftedMean (enumSlab K δ e k i0) σ) <
        (1 / 2 : ℝ) ^ 2 :=
    fun i0 => tgSumU_outer_mode_one e he_inj he_img hk1 hkK hgood i0 hσ1 hCoff hB1 hB2
  let modes : Fin k → Vec 2 := fun i => Classical.choose (hex i)
  have hmodes : ∀ i, IsNondegMode (tgSumU K δ k (1 / σ)) (modes i) ∧
      TgAltSlab.distSq (ptOf (modes i))
        (TgAltSlab.liftedMean (enumSlab K δ e k i) σ) < (1 / 2 : ℝ) ^ 2 :=
    fun i => Classical.choose_spec (hex i)
  refine ⟨modes, ?_, fun i => (hmodes i).1, fun i => (hmodes i).2⟩
  intro i j heq
  by_contra hij
  have hs_pos : 0 < tgSmin K δ := tgSmin_pos hgood
  have hσpos : 0 < σ := by linarith
  have hd_le : ∀ i : Fin k, |(enumSlab K δ e k i).offset| ≤ tgDmax K δ := by
    intro i
    have hemem : e i.1 ∈ pref k := by
      rw [← he_img k]
      exact Finset.mem_image.mpr ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩
    have hp : e i.1 ∈ pref K := pref_mono hkK hemem
    simpa [enumSlab, tgSlab] using tgDmax_le K δ hp
  have hsin_pair : ∀ j i : Fin k, j ≠ i →
      tgSmin K δ ≤ |Real.sin ((enumSlab K δ e k j).angle - (enumSlab K δ e k i).angle)| := by
    intro j i hji
    exact enumSlab_hsin (K := K) (k := k) (δ := δ) e he_inj he_img hkK hgood i j hji
  have hsep : 2 * tgDmax K δ + 2 ≤ σ * tgSmin K δ := by
    have hdpos := tgDmax_pos K δ
    have := hCoff
    nlinarith
  have hcenter := liftedMean_sep (enumSlab K δ e k) (i := i) (j := j) hσpos hs_pos
    hsin_pair hd_le hsep (Ne.symm hij)
  let p : Vec 2 := modes i
  have hpj : p = modes j := heq
  have hdisk_i : TgAltSlab.distSq (ptOf p)
      (TgAltSlab.liftedMean (enumSlab K δ e k i) σ) < (1 / 2 : ℝ) ^ 2 := (hmodes i).2
  have hdisk_j : TgAltSlab.distSq (ptOf p)
      (TgAltSlab.liftedMean (enumSlab K δ e k j) σ) < (1 / 2 : ℝ) ^ 2 := by
    have h := (hmodes j).2
    rw [hpj]
    exact h
  have hlt1 : Real.sqrt (TgAltSlab.distSq
      (TgAltSlab.liftedMean (enumSlab K δ e k i) σ) (ptOf p)) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 2)]
    simpa [TgAltSlab.distSq_comm] using hdisk_i
  have hlt2 : Real.sqrt (TgAltSlab.distSq (ptOf p)
      (TgAltSlab.liftedMean (enumSlab K δ e k j) σ)) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 2)]
    exact hdisk_j
  have htri := TgAltSlab.distSq_triangle
    (TgAltSlab.liftedMean (enumSlab K δ e k i) σ) (ptOf p)
    (TgAltSlab.liftedMean (enumSlab K δ e k j) σ)
  linarith

end GmmUniversal
