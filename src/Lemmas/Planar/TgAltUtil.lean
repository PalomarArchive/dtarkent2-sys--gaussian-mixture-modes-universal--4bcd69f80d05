module

public import Lemmas.Planar.TgAltCombine2
public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3000000
open Filter
open scoped Topology

namespace GmmUniversal

lemma euc_le_two_dist (x y : Vec 2) :
    Real.sqrt (TgAltSlab.distSq (ptOf x) (ptOf y)) ≤ 2 * dist x y := by
  have hx0 : |x 0 - y 0| ≤ dist x y := by
    have h := norm_le_pi_norm (x - y) (0 : Fin 2)
    rw [dist_eq_norm]
    simpa [Pi.sub_apply, Real.norm_eq_abs] using h
  have hx1 : |x 1 - y 1| ≤ dist x y := by
    have h := norm_le_pi_norm (x - y) (1 : Fin 2)
    rw [dist_eq_norm]
    simpa [Pi.sub_apply, Real.norm_eq_abs] using h
  have hsq : TgAltSlab.distSq (ptOf x) (ptOf y) ≤ (2 * dist x y) ^ 2 := by
    unfold TgAltSlab.distSq ptOf
    have h0 : (x 0 - y 0) ^ 2 ≤ (dist x y) ^ 2 := by
      rw [← sq_abs (x 0 - y 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) hx0 2
    have h1 : (x 1 - y 1) ^ 2 ≤ (dist x y) ^ 2 := by
      rw [← sq_abs (x 1 - y 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) hx1 2
    nlinarith [sq_nonneg (dist x y)]
  calc
    Real.sqrt (TgAltSlab.distSq (ptOf x) (ptOf y)) ≤
        Real.sqrt ((2 * dist x y) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 2 * dist x y := Real.sqrt_sq (by positivity)

lemma distSq_liftedMean_zero (s : TgAltSlab.Slab2D) (σ : ℝ) :
    TgAltSlab.distSq (TgAltSlab.liftedMean s σ) (0, 0) = s.offset ^ 2 + σ ^ 2 := by
  unfold TgAltSlab.distSq TgAltSlab.liftedMean
  have hsc := Real.sin_sq_add_cos_sq s.angle
  calc
    (s.offset * Real.cos s.angle - σ * Real.sin s.angle - 0) ^ 2 +
        (s.offset * Real.sin s.angle + σ * Real.cos s.angle - 0) ^ 2
        = (s.offset ^ 2 + σ ^ 2) * ((Real.sin s.angle) ^ 2 + (Real.cos s.angle) ^ 2) := by ring
    _ = s.offset ^ 2 + σ ^ 2 := by rw [hsc, mul_one]

lemma liftedMean_euc_ge (s : TgAltSlab.Slab2D) {σ : ℝ} (hσ : 0 < σ) :
    σ ≤ Real.sqrt (TgAltSlab.distSq (TgAltSlab.liftedMean s σ) (0, 0)) := by
  rw [distSq_liftedMean_zero]
  rw [Real.le_sqrt' hσ]
  nlinarith [sq_nonneg s.offset]

end GmmUniversal
