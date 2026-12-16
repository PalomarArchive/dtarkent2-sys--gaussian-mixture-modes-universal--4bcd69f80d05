module

public import Lemmas.Planar.TgAltPersist
public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3000000
open Filter
open scoped Topology

namespace GmmUniversal

lemma exists_disjoint_radius {n : ℕ} (p : Fin n → Vec 2) (hinj : Function.Injective p) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ ∀ i j : Fin n, i ≠ j → 2 * r < dist (p i) (p j) := by
  classical
  let pairs : Finset (Fin n × Fin n) :=
    (Finset.univ.product Finset.univ).filter (fun q => q.1 ≠ q.2)
  by_cases hne : pairs.Nonempty
  · let vals : Finset ℝ := pairs.image (fun q => dist (p q.1) (p q.2))
    have hvals_ne : vals.Nonempty := by
      obtain ⟨q, hq⟩ := hne
      exact ⟨dist (p q.1) (p q.2), Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩
    let dmin : ℝ := vals.min' hvals_ne
    have hdmin_pos : 0 < dmin := by
      rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
      have hqmem := Finset.mem_filter.mp hq
      have hqp : q.1 ≠ q.2 := hqmem.2
      have hpq : p q.1 ≠ p q.2 := fun heq => hqp (hinj heq)
      exact dist_pos.mpr hpq
    let r : ℝ := min (1 / 4) (dmin / 3)
    have hrpos : 0 < r := lt_min (by norm_num) (by positivity)
    have hrle : r ≤ 1 / 4 := min_le_left _ _
    refine ⟨r, hrpos, hrle, ?_⟩
    intro i j hij
    have hpair : (i, j) ∈ pairs := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩
    have hvalmem : dist (p i) (p j) ∈ vals := by
      exact Finset.mem_image.mpr ⟨(i, j), hpair, rfl⟩
    have hdmin_le : dmin ≤ dist (p i) (p j) := Finset.min'_le _ _ hvalmem
    have hr_le_dmin : 2 * r ≤ (2 / 3) * dmin := by
      dsimp [r]
      have h1 : 2 * min (1 / 4) (dmin / 3) ≤ 2 * (dmin / 3) := by
        gcongr
        exact min_le_right _ _
      linarith
    have hlt : (2 / 3) * dmin < dmin := by nlinarith [hdmin_pos]
    linarith
  · refine ⟨1 / 4, by norm_num, le_rfl, ?_⟩
    intro i j hij
    have hpair : (i, j) ∈ pairs := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩
    exact (hne ⟨(i, j), hpair⟩).elim

lemma liftedMean_sep {k : ℕ} (S : Fin k → TgAltSlab.Slab2D) {σ s_min d_max : ℝ}
    (hσpos : 0 < σ) (hs_pos : 0 < s_min)
    (hsin : ∀ j i : Fin k, j ≠ i →
      s_min ≤ |Real.sin ((S j).angle - (S i).angle)|)
    (hd_le : ∀ i, |(S i).offset| ≤ d_max)
    (hsep : 2 * d_max + 2 ≤ σ * s_min)
    {i j : Fin k} (hij : j ≠ i) :
    1 < Real.sqrt (TgAltSlab.distSq (TgAltSlab.liftedMean (S i) σ)
      (TgAltSlab.liftedMean (S j) σ)) := by
  let ti : TgAltSlab.Pt2 := (-σ * Real.sin (S i).angle, σ * Real.cos (S i).angle)
  let tj : TgAltSlab.Pt2 := (-σ * Real.sin (S j).angle, σ * Real.cos (S j).angle)
  have hsqrt_t : σ * s_min ≤ Real.sqrt (TgAltSlab.distSq ti tj) := by
    have hid : TgAltSlab.distSq ti tj = σ ^ 2 * (2 * (1 - Real.cos ((S i).angle - (S j).angle))) := by
      unfold TgAltSlab.distSq ti tj
      rw [Real.cos_sub]
      have h1 := Real.sin_sq_add_cos_sq (S i).angle
      have h2 := Real.sin_sq_add_cos_sq (S j).angle
      calc
        (-σ * Real.sin (S i).angle - -σ * Real.sin (S j).angle) ^ 2 +
            (σ * Real.cos (S i).angle - σ * Real.cos (S j).angle) ^ 2
            = σ ^ 2 * ((Real.sin (S i).angle ^ 2 + Real.cos (S i).angle ^ 2) +
                (Real.sin (S j).angle ^ 2 + Real.cos (S j).angle ^ 2) -
                2 * (Real.cos (S i).angle * Real.cos (S j).angle +
                  Real.sin (S i).angle * Real.sin (S j).angle)) := by ring
        _ = σ ^ 2 * (2 * (1 - (Real.cos (S i).angle * Real.cos (S j).angle +
              Real.sin (S i).angle * Real.sin (S j).angle))) := by rw [h1, h2]; ring
    have hsin' : (Real.sin ((S i).angle - (S j).angle)) ^ 2 ≤
        2 * (1 - Real.cos ((S i).angle - (S j).angle)) := by
      have hsc := Real.sin_sq_add_cos_sq ((S i).angle - (S j).angle)
      nlinarith only [hsc, sq_nonneg (1 - Real.cos ((S i).angle - (S j).angle))]
    have hsinij : s_min ≤ |Real.sin ((S i).angle - (S j).angle)| := by
      simpa using hsin i j (Ne.symm hij)
    have hsle : s_min ^ 2 ≤ (Real.sin ((S i).angle - (S j).angle)) ^ 2 := by
      rw [← sq_abs (Real.sin _)]
      exact pow_le_pow_left₀ hs_pos.le hsinij 2
    have htsq : (σ * s_min) ^ 2 ≤ TgAltSlab.distSq ti tj := by
      rw [hid]
      nlinarith only [hsin', hsle, sq_pos_of_pos hσpos]
    rw [← Real.sqrt_sq (show 0 ≤ σ * s_min by positivity)]
    exact Real.sqrt_le_sqrt htsq
  have hdi : Real.sqrt (TgAltSlab.distSq ti (TgAltSlab.liftedMean (S i) σ)) = |(S i).offset| := by
    have heq : TgAltSlab.distSq ti (TgAltSlab.liftedMean (S i) σ) = ((S i).offset) ^ 2 := by
      unfold TgAltSlab.distSq ti TgAltSlab.liftedMean
      have hsc := Real.sin_sq_add_cos_sq (S i).angle
      calc
        (-σ * Real.sin (S i).angle - ((S i).offset * Real.cos (S i).angle - σ * Real.sin (S i).angle)) ^ 2 +
            (σ * Real.cos (S i).angle - ((S i).offset * Real.sin (S i).angle + σ * Real.cos (S i).angle)) ^ 2
            = (S i).offset ^ 2 * ((Real.sin (S i).angle) ^ 2 + (Real.cos (S i).angle) ^ 2) := by ring
        _ = ((S i).offset) ^ 2 := by rw [hsc, mul_one]
    rw [heq, Real.sqrt_sq_eq_abs]
  have hdj : Real.sqrt (TgAltSlab.distSq (TgAltSlab.liftedMean (S j) σ) tj) = |(S j).offset| := by
    have heq : TgAltSlab.distSq (TgAltSlab.liftedMean (S j) σ) tj = ((S j).offset) ^ 2 := by
      unfold TgAltSlab.distSq tj TgAltSlab.liftedMean
      have hsc := Real.sin_sq_add_cos_sq (S j).angle
      calc
        ((S j).offset * Real.cos (S j).angle - σ * Real.sin (S j).angle - -σ * Real.sin (S j).angle) ^ 2 +
            ((S j).offset * Real.sin (S j).angle + σ * Real.cos (S j).angle - σ * Real.cos (S j).angle) ^ 2
            = (S j).offset ^ 2 * ((Real.sin (S j).angle) ^ 2 + (Real.cos (S j).angle) ^ 2) := by ring
        _ = ((S j).offset) ^ 2 := by rw [hsc, mul_one]
    rw [heq, Real.sqrt_sq_eq_abs]
  have htri1 := TgAltSlab.distSq_triangle ti (TgAltSlab.liftedMean (S i) σ) tj
  have htri2 := TgAltSlab.distSq_triangle (TgAltSlab.liftedMean (S i) σ)
    (TgAltSlab.liftedMean (S j) σ) tj
  have hsum_d : |(S i).offset| + |(S j).offset| ≤ 2 * d_max := by
    linarith [hd_le i, hd_le j]
  linarith

end GmmUniversal
