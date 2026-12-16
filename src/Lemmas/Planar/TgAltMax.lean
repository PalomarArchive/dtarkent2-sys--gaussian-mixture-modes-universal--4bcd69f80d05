module

public import Lemmas.Planar.TgAltSlab
public import Lemmas.Planar.TgAltGeom
public import Lemmas.Pang.Persist
public import Mathlib

@[expose] public section

set_option autoImplicit false
open Set Filter
open scoped Topology

namespace TgAltSlab

def IsStrictLocalMaxPt (f : Pt2 → ℝ) (z : Pt2) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ y : Pt2, y ≠ z → distSq y z < r ^ 2 → f y < f z

lemma continuous_distSq_left (p : Pt2) : Continuous (fun y : Pt2 => distSq y p) := by
  unfold distSq
  fun_prop

lemma isClosed_closedDisk (p : Pt2) (r : ℝ) : IsClosed (closedDisk p r) :=
  isClosed_Iic.preimage (continuous_distSq_left p)

lemma isCompact_closedDisk (p : Pt2) (r : ℝ) (hr : 0 ≤ r) : IsCompact (closedDisk p r) := by
  have hsub : closedDisk p r ⊆ Set.Icc (p.1 - r) (p.1 + r) ×ˢ Set.Icc (p.2 - r) (p.2 + r) := by
    intro y hy
    have hsq1 : (y.1 - p.1) ^ 2 ≤ r ^ 2 := by
      have : distSq y p ≤ r ^ 2 := hy
      unfold distSq at this
      nlinarith [sq_nonneg (y.2 - p.2)]
    have hsq2 : (y.2 - p.2) ^ 2 ≤ r ^ 2 := by
      have : distSq y p ≤ r ^ 2 := hy
      unfold distSq at this
      nlinarith [sq_nonneg (y.1 - p.1)]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_closedDisk p r) hsub

lemma isCompact_circle (p : Pt2) (r : ℝ) (hr : 0 ≤ r) :
    IsCompact {y : Pt2 | distSq y p = r ^ 2} := by
  have hclosed : IsClosed {y : Pt2 | distSq y p = r ^ 2} :=
    isClosed_singleton.preimage (continuous_distSq_left p)
  have hsub : {y : Pt2 | distSq y p = r ^ 2} ⊆ closedDisk p r := by
    intro y hy
    show distSq y p ≤ r ^ 2
    linarith [show distSq y p = r ^ 2 from hy]
  exact (isCompact_closedDisk p r hr).of_isClosed_subset hclosed hsub

lemma boundary_gap_of_lt {f : Pt2 → ℝ} {p : Pt2} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (closedDisk p r))
    (hbdy : ∀ y : Pt2, distSq y p = r ^ 2 → f y < f p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : Pt2, distSq y p = r ^ 2 → f y ≤ f p - δ := by
  let S : Set Pt2 := {y : Pt2 | distSq y p = r ^ 2}
  have hSsub : S ⊆ closedDisk p r := fun y hy => le_of_eq hy
  have hSne : S.Nonempty := ⟨(p.1 + r, p.2), by show distSq _ p = r ^ 2; unfold distSq; ring⟩
  have hScmp : IsCompact S := isCompact_circle p r hr.le
  obtain ⟨y0, hy0mem, hy0max⟩ := hScmp.exists_isMaxOn hSne (hf.mono hSsub)
  refine ⟨f p - f y0, sub_pos.mpr (hbdy y0 hy0mem), ?_⟩
  intro y hy
  have hy_le : f y ≤ f y0 := hy0max hy
  linarith

lemma strict_local_max_of_strongly_concave_disk {f : Pt2 → ℝ} {p : Pt2} {r c : ℝ}
    (hr : 0 < r) (hf : ContinuousOn f (closedDisk p r))
    (hconc : IsStronglyConcaveOn f (closedDisk p r) c)
    (hbdy : ∀ y : Pt2, distSq y p = r ^ 2 → f y < f p) :
    ∃ z : Pt2, distSq z p < r ^ 2 ∧ IsStrictLocalMaxPt f z := by
  have hcmp := isCompact_closedDisk p r hr.le
  obtain ⟨z, hz_mem, hz_max⟩ := hcmp.exists_isMaxOn ⟨p, center_mem_closedDisk p r⟩ hf
  have hz_lt : distSq z p < r ^ 2 := by
    refine lt_of_le_of_ne hz_mem ?_
    intro heq
    have h1 : f z < f p := hbdy z heq
    have h2 : f p ≤ f z := hz_max (center_mem_closedDisk p r)
    linarith
  have hstrict : ∀ y ∈ closedDisk p r, y ≠ z → f y < f z := by
    intro y hy hne
    let mid : Pt2 := ((1 - (1 / 2 : ℝ)) * z.1 + (1 / 2 : ℝ) * y.1,
      (1 - (1 / 2 : ℝ)) * z.2 + (1 / 2 : ℝ) * y.2)
    have hmid_mem : mid ∈ closedDisk p r :=
      seg_mem_closedDisk hz_mem hy (by norm_num) (by norm_num)
    have hmid_le : f mid ≤ f z := hz_max hmid_mem
    have hsc := hconc.2 z hz_mem y hy (1 / 2) (by norm_num) (by norm_num)
    have hdist : 0 < distSq z y := distSq_pos_of_ne hne.symm
    have hbound : f mid ≥ (1 - (1 / 2 : ℝ)) * f z + (1 / 2 : ℝ) * f y +
        (c / 2) * (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * distSq z y := hsc
    nlinarith [hconc.1]
  let ε : ℝ := r - Real.sqrt (distSq z p)
  have hsqrt_lt : Real.sqrt (distSq z p) < r := by
    rw [Real.sqrt_lt' hr]
    exact hz_lt
  have hε : 0 < ε := sub_pos.mpr hsqrt_lt
  refine ⟨z, hz_lt, ε, hε, ?_⟩
  intro y hy_ne hy_ball
  have hy_sqrt : Real.sqrt (distSq y z) < ε := by
    rw [Real.sqrt_lt' hε]
    exact hy_ball
  have hy_disk : y ∈ closedDisk p r := by
    show distSq y p ≤ r ^ 2
    have htri := distSq_triangle y z p
    have hsqrt_p : Real.sqrt (distSq y p) < r := by
      have : Real.sqrt (distSq y z) + Real.sqrt (distSq z p) < r := by linarith [hy_sqrt]
      linarith
    have hsq : distSq y p ≤ r ^ 2 := by
      have hn : 0 ≤ Real.sqrt (distSq y p) := Real.sqrt_nonneg _
      have hs : Real.sqrt (distSq y p) ^ 2 = distSq y p := Real.sq_sqrt (distSq_nonneg y p)
      nlinarith
    exact hsq
  exact hstrict y hy_disk hy_ne

lemma rawSum_contDiff {k : ℕ} (S : Fin k → Slab2D) (σ : ℝ) :
    ContDiff ℝ 2 (rawSum S σ) := by
  unfold rawSum quadLifted normProj tangProj
  fun_prop

lemma outer_other_coeff_le {k : ℕ} {σ s_min : ℝ} (hσ1 : 1 ≤ σ) (hs_pos : 0 < s_min)
    (hB1 : 384 * (k : ℝ) / (s_min ^ 2 / 16) ^ 3 < σ) :
    4 * (k : ℝ) * Real.exp (-((s_min ^ 2 / 8 / 2) * σ ^ 2)) ≤ 5 / (16 * σ ^ 2) := by
  have hσpos : 0 < σ := by linarith
  let α : ℝ := s_min ^ 2 / 8
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hexp_bd : Real.exp (-((α / 2) * σ ^ 2)) ≤ 6 / ((α / 2) * σ ^ 2) ^ 3 :=
    exp_neg_le_div_cube (by positivity)
  have hmul : 4 * (k : ℝ) * Real.exp (-((α / 2) * σ ^ 2)) ≤
      24 * (k : ℝ) / ((α / 2) ^ 3 * σ ^ 6) := by
    calc
      4 * (k : ℝ) * Real.exp (-((α / 2) * σ ^ 2))
          ≤ 4 * (k : ℝ) * (6 / ((α / 2) * σ ^ 2) ^ 3) := by gcongr
      _ = 24 * (k : ℝ) / ((α / 2) ^ 3 * σ ^ 6) := by ring
  have ha2 : α / 2 = s_min ^ 2 / 16 := by dsimp [α]; ring
  have hle516 : 24 * (k : ℝ) / ((α / 2) ^ 3 * σ ^ 6) ≤ 5 / (16 * σ ^ 2) := by
    rw [ha2]
    have h1 : 384 * (k : ℝ) ≤ (s_min ^ 2 / 16) ^ 3 * σ := by
      have hlt := ((div_lt_iff₀ (by positivity : 0 < (s_min ^ 2 / 16) ^ 3)).mp hB1).le
      linarith [show σ * (s_min ^ 2 / 16) ^ 3 = (s_min ^ 2 / 16) ^ 3 * σ by ring]
    have hsig36 : σ ^ 3 ≤ σ ^ 6 := by
      have hsig2 : 1 ≤ σ ^ 2 := by nlinarith only [hσ1]
      have hsig3 : 1 ≤ σ ^ 3 := by nlinarith only [hσ1, hsig2]
      nlinarith only [hσpos, hsig3]
    have ha_pos : 0 < (s_min ^ 2 / 16) ^ 3 := by positivity
    have hpol : 384 * (k : ℝ) * σ ^ 2 ≤ ((s_min ^ 2 / 16) ^ 3 * σ) * σ ^ 2 := by
      nlinarith only [h1, sq_nonneg σ]
    have hpol2 : 24 * (k : ℝ) * (16 * σ ^ 2) ≤ 5 * ((s_min ^ 2 / 16) ^ 3 * σ ^ 6) := by
      have hsig_eq : ((s_min ^ 2 / 16) ^ 3 * σ) * σ ^ 2 = (s_min ^ 2 / 16) ^ 3 * σ ^ 3 := by ring
      have hle_big : (s_min ^ 2 / 16) ^ 3 * σ ^ 3 ≤ (s_min ^ 2 / 16) ^ 3 * σ ^ 6 := by
        nlinarith only [ha_pos, hsig36]
      have h24 : 24 * (k : ℝ) * (16 * σ ^ 2) = 384 * (k : ℝ) * σ ^ 2 := by ring
      have h5x : (s_min ^ 2 / 16) ^ 3 * σ ^ 6 ≤ 5 * ((s_min ^ 2 / 16) ^ 3 * σ ^ 6) := by
        have hpos6 : 0 ≤ (s_min ^ 2 / 16) ^ 3 * σ ^ 6 := mul_nonneg ha_pos.le (pow_nonneg hσpos.le 6)
        linarith
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact hpol2
  calc
    4 * (k : ℝ) * Real.exp (-((s_min ^ 2 / 8 / 2) * σ ^ 2))
        = 4 * (k : ℝ) * Real.exp (-((α / 2) * σ ^ 2)) := by dsimp [α]
    _ ≤ 24 * (k : ℝ) / ((α / 2) ^ 3 * σ ^ 6) := hmul
    _ ≤ 5 / (16 * σ ^ 2) := hle516

lemma outer_disk_line_bound {k : ℕ} (S : Fin k → Slab2D) (i0 : Fin k)
    {σ s_min d_max : ℝ} (hσ1 : 1 ≤ σ) (hs_pos : 0 < s_min)
    (hsin : ∀ j, j ≠ i0 → s_min ≤ |Real.sin ((S j).angle - (S i0).angle)|)
    (hd_le : ∀ i, |(S i).offset| ≤ d_max)
    (hCoff_le : 2 * d_max + 1 ≤ s_min * σ / 2)
    (hB1 : 384 * (k : ℝ) / (s_min ^ 2 / 16) ^ 3 < σ) :
    ∀ {x y : Pt2}, x ∈ closedDisk (liftedMean (S i0) σ) (1 / 2) →
      y ∈ closedDisk (liftedMean (S i0) σ) (1 / 2) →
      ∃ ψ' ψ'' : ℝ → ℝ,
        (∀ t : ℝ, HasDerivAt (fun u => rawSum S σ
          ((1 - u) * x.1 + u * y.1, (1 - u) * x.2 + u * y.2)) (ψ' t) t) ∧
        (∀ t : ℝ, HasDerivAt ψ' (ψ'' t) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ψ'' t ≤ -(1 / (4 * σ ^ 2)) * distSq x y) := by
  classical
  intro x y hx hy
  have hσpos : 0 < σ := by linarith
  let α : ℝ := s_min ^ 2 / 8
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hother_q : ∀ j : Fin k, j ≠ i0 → ∀ w : Pt2,
      distSq w (liftedMean (S i0) σ) ≤ (1 / 2 : ℝ) ^ 2 → α * σ ^ 2 ≤ quadLifted (S j) σ w :=
    fun j hji _ hw => outer_other_quad_ge (S i0) (S j) hσpos hs_pos (hsin j hji)
      (hd_le i0) (hd_le j) hCoff_le hw
  obtain ⟨ψs', ψs'', hs1, hs2, hsle⟩ := (outer_self_bounds (S i0) hσ1 hx hy).2
  have hterms : ∀ j : Fin k, j ≠ i0 → ∃ ψ' ψ'' : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt (fun u => Real.exp (-(quadLifted (S j) σ
        ((1 - u) * x.1 + u * y.1, (1 - u) * x.2 + u * y.2)))) (ψ' t) t) ∧
      (∀ t : ℝ, HasDerivAt ψ' (ψ'' t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ψ'' t ≤ 4 * Real.exp (-((α / 2) * σ ^ 2)) * distSq x y) :=
    fun j hji => outer_other_bounds (S i0) (S j) hσ1 hα_pos (hother_q j hji) hx hy
  let ψ'_sub : Fin k → ℝ → ℝ := fun j =>
    if h : j = i0 then fun _ => 0 else Classical.choose (hterms j h)
  let ψ''_sub : Fin k → ℝ → ℝ := fun j =>
    if h : j = i0 then fun _ => 0 else Classical.choose (Classical.choose_spec (hterms j h))
  let ψo' : ℝ → ℝ := fun t => ∑ j ∈ Finset.univ.erase i0, ψ'_sub j t
  let ψo'' : ℝ → ℝ := fun t => ∑ j ∈ Finset.univ.erase i0, ψ''_sub j t
  have ho1 : ∀ t : ℝ, HasDerivAt (fun u => ∑ j ∈ Finset.univ.erase i0,
      Real.exp (-(quadLifted (S j) σ ((1 - u) * x.1 + u * y.1, (1 - u) * x.2 + u * y.2))))
      (ψo' t) t := by
    intro t
    have hsub1 : ∀ j ∈ Finset.univ.erase i0,
        HasDerivAt (fun u => Real.exp (-(quadLifted (S j) σ
          ((1 - u) * x.1 + u * y.1, (1 - u) * x.2 + u * y.2)))) (ψ'_sub j t) t := by
      intro j hj
      have hne : j ≠ i0 := (Finset.mem_erase.mp hj).1
      dsimp [ψ'_sub]
      simp only [hne, ↓reduceDIte]
      exact (Classical.choose_spec (Classical.choose_spec (hterms j hne))).1 t
    have hs := HasDerivAt.sum hsub1
    have hfun : (∑ i ∈ Finset.univ.erase i0, fun u => Real.exp (-(quadLifted (S i) σ
        ((1 - u) * x.1 + u * y.1, (1 - u) * x.2 + u * y.2)))) =
        fun u => ∑ j ∈ Finset.univ.erase i0, Real.exp (-(quadLifted (S j) σ
          ((1 - u) * x.1 + u * y.1, (1 - u) * x.2 + u * y.2))) := by
      ext u
      rw [Finset.sum_apply]
    have hder : (∑ i ∈ Finset.univ.erase i0, ψ'_sub i t) = ψo' t := rfl
    rw [hfun, hder] at hs
    exact hs
  have ho2 : ∀ t : ℝ, HasDerivAt ψo' (ψo'' t) t := by
    intro t
    have hsub2 : ∀ j ∈ Finset.univ.erase i0, HasDerivAt (ψ'_sub j) (ψ''_sub j t) t := by
      intro j hj
      have hne : j ≠ i0 := (Finset.mem_erase.mp hj).1
      dsimp [ψ'_sub, ψ''_sub]
      simp only [hne, ↓reduceDIte]
      exact (Classical.choose_spec (Classical.choose_spec (hterms j hne))).2.1 t
    have hs := HasDerivAt.sum hsub2
    have hfun : (∑ i ∈ Finset.univ.erase i0, ψ'_sub i) = ψo' := by
      ext u
      rw [Finset.sum_apply]
    have hder : (∑ i ∈ Finset.univ.erase i0, ψ''_sub i t) = ψo'' t := rfl
    rw [hfun, hder] at hs
    exact hs
  have hole : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ψo'' t ≤ (4 * (k : ℝ) * Real.exp (-((α / 2) * σ ^ 2))) * distSq x y := by
    intro t ht
    calc
      ψo'' t ≤ ∑ _j ∈ Finset.univ.erase i0,
              (4 * Real.exp (-((α / 2) * σ ^ 2)) * distSq x y) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hne : j ≠ i0 := (Finset.mem_erase.mp hj).1
            dsimp [ψ''_sub, ψo'']
            simp only [hne, ↓reduceDIte]
            exact (Classical.choose_spec (Classical.choose_spec (hterms j hne))).2.2 t ht
      _ = ((Finset.univ.erase i0).card : ℝ) *
              (4 * Real.exp (-((α / 2) * σ ^ 2)) * distSq x y) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * (4 * Real.exp (-((α / 2) * σ ^ 2)) * distSq x y) := by
            have hcard : ((Finset.univ.erase i0).card : ℝ) ≤ (k : ℝ) := by
              exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i0)).trans_eq (Fintype.card_fin k)
            gcongr
            exact mul_nonneg (by positivity) (distSq_nonneg x y)
      _ = (4 * (k : ℝ) * Real.exp (-((α / 2) * σ ^ 2))) * distSq x y := by ring
  refine ⟨fun t => ψs' t + ψo' t, fun t => ψs'' t + ψo'' t, ?_, ?_, ?_⟩
  · intro t
    have hfun : (fun u => rawSum S σ ((1 - u) * x.1 + u * y.1, (1 - u) * x.2 + u * y.2)) =
        fun u => Real.exp (-(quadLifted (S i0) σ ((1 - u) * x.1 + u * y.1, (1 - u) * x.2 + u * y.2))) +
          ∑ j ∈ Finset.univ.erase i0,
            Real.exp (-(quadLifted (S j) σ ((1 - u) * x.1 + u * y.1, (1 - u) * x.2 + u * y.2))) := by
      funext u
      unfold rawSum
      exact (Finset.add_sum_erase Finset.univ
        (fun j => Real.exp (-(quadLifted (S j) σ ((1 - u) * x.1 + u * y.1, (1 - u) * x.2 + u * y.2))))
        (Finset.mem_univ i0)).symm
    rw [hfun]
    exact (hs1 t).add (ho1 t)
  · intro t
    exact (hs2 t).add (ho2 t)
  · intro t ht
    have hsbound := hsle t ht
    have hobound := hole t ht
    have hcoeff := outer_other_coeff_le (k := k) (σ := σ) (s_min := s_min) hσ1 hs_pos hB1
    have hcoeff' : 4 * (k : ℝ) * Real.exp (-((α / 2) * σ ^ 2)) ≤ 5 / (16 * σ ^ 2) := by
      simpa [α] using hcoeff
    have hdistnn : 0 ≤ distSq x y := distSq_nonneg x y
    have hcge : 1 / (4 * σ ^ 2) ≤ 9 / (16 * σ ^ 2) - 4 * (k : ℝ) * Real.exp (-((α / 2) * σ ^ 2)) := by
      have h416 : 1 / (4 * σ ^ 2) = 4 / (16 * σ ^ 2) := by ring
      have h945 : 9 / (16 * σ ^ 2) - 5 / (16 * σ ^ 2) = 4 / (16 * σ ^ 2) := by ring
      linarith
    have hsum := add_le_add hsbound hobound
    have hrew : -(9 / (16 * σ ^ 2)) * distSq x y +
        (4 * (k : ℝ) * Real.exp (-((α / 2) * σ ^ 2))) * distSq x y =
        -(9 / (16 * σ ^ 2) - 4 * (k : ℝ) * Real.exp (-((α / 2) * σ ^ 2))) * distSq x y := by ring
    rw [hrew] at hsum
    have hle : -(9 / (16 * σ ^ 2) - 4 * (k : ℝ) * Real.exp (-((α / 2) * σ ^ 2))) * distSq x y
        ≤ -(1 / (4 * σ ^ 2)) * distSq x y :=
      mul_le_mul_of_nonneg_right (by linarith) hdistnn
    linarith

end TgAltSlab
