module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace TgAltSlab

abbrev Pt2 := ℝ × ℝ

def distSq (x y : Pt2) : ℝ :=
  (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2

def closedDisk (p : Pt2) (r : ℝ) : Set Pt2 :=
  {y | distSq y p ≤ r ^ 2}

def IsStronglyConcaveOn (f : Pt2 → ℝ) (s : Set Pt2) (c : ℝ) : Prop :=
  0 < c ∧ ∀ x ∈ s, ∀ y ∈ s, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    f ((1 - t) * x.1 + t * y.1, (1 - t) * x.2 + t * y.2) ≥
      (1 - t) * f x + t * f y + (c / 2) * t * (1 - t) * distSq x y

structure Slab2D where
  angle : ℝ
  offset : ℝ

noncomputable def slabDensity {k : ℕ} (S : Fin k → Slab2D) (x : Pt2) : ℝ :=
  ∑ i : Fin k, Real.exp (-(1 / 2 : ℝ) *
    (Real.cos (S i).angle * x.1 + Real.sin (S i).angle * x.2 - (S i).offset) ^ 2)

lemma distSq_nonneg (x y : Pt2) : 0 ≤ distSq x y := by
  unfold distSq
  positivity

lemma distSq_comm (x y : Pt2) : distSq x y = distSq y x := by
  unfold distSq
  ring

lemma distSq_eq_zero (x y : Pt2) : distSq x y = 0 ↔ x = y := by
  unfold distSq
  constructor
  · intro h
    have h1 : (x.1 - y.1) ^ 2 = 0 := by nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
    have h2 : (x.2 - y.2) ^ 2 = 0 := by nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
    rw [sq_eq_zero_iff, sub_eq_zero] at h1 h2
    exact Prod.ext h1 h2
  · rintro rfl
    ring

lemma distSq_pos_of_ne {x y : Pt2} (h : x ≠ y) : 0 < distSq x y :=
  lt_of_le_of_ne (distSq_nonneg x y) (fun h0 => h ((distSq_eq_zero x y).mp h0.symm))

lemma distSq_triangle (x y z : Pt2) :
    Real.sqrt (distSq x z) ≤ Real.sqrt (distSq x y) + Real.sqrt (distSq y z) := by
  have ha : 0 ≤ Real.sqrt (distSq x y) := Real.sqrt_nonneg _
  have hb : 0 ≤ Real.sqrt (distSq y z) := Real.sqrt_nonneg _
  rw [Real.sqrt_le_left (add_nonneg ha hb)]
  have hsa : Real.sqrt (distSq x y) ^ 2 = distSq x y := Real.sq_sqrt (distSq_nonneg x y)
  have hsb : Real.sqrt (distSq y z) ^ 2 = distSq y z := Real.sq_sqrt (distSq_nonneg y z)
  have hcs : ((x.1 - y.1) * (y.1 - z.1) + (x.2 - y.2) * (y.2 - z.2)) ^ 2 ≤
      distSq x y * distSq y z := by
    unfold distSq
    nlinarith [sq_nonneg ((x.1 - y.1) * (y.2 - z.2) - (x.2 - y.2) * (y.1 - z.1))]
  have hsqab : (Real.sqrt (distSq x y) * Real.sqrt (distSq y z)) ^ 2 = distSq x y * distSq y z := by
    rw [mul_pow, hsa, hsb]
  have hprod : ((x.1 - y.1) * (y.1 - z.1) + (x.2 - y.2) * (y.2 - z.2)) ≤
      Real.sqrt (distSq x y) * Real.sqrt (distSq y z) := by
    nlinarith [mul_nonneg ha hb, sq_nonneg (Real.sqrt (distSq x y) * Real.sqrt (distSq y z) -
      ((x.1 - y.1) * (y.1 - z.1) + (x.2 - y.2) * (y.2 - z.2)))]
  have hexp : distSq x z = distSq x y + distSq y z +
      2 * ((x.1 - y.1) * (y.1 - z.1) + (x.2 - y.2) * (y.2 - z.2)) := by
    unfold distSq
    ring
  nlinarith [hsa, hsb, hprod, hexp]

lemma distSq_seg_eq (x y p : Pt2) (t : ℝ) :
    distSq ((1 - t) * x.1 + t * y.1, (1 - t) * x.2 + t * y.2) p =
      (1 - t) * distSq x p + t * distSq y p - t * (1 - t) * distSq x y := by
  unfold distSq
  ring

lemma seg_mem_closedDisk {x y p : Pt2} {r t : ℝ}
    (hx : x ∈ closedDisk p r) (hy : y ∈ closedDisk p r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) * x.1 + t * y.1, (1 - t) * x.2 + t * y.2) ∈ closedDisk p r := by
  show distSq _ p ≤ r ^ 2
  rw [distSq_seg_eq]
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have h2 : 0 ≤ t * (1 - t) * distSq x y := mul_nonneg (mul_nonneg ht0 h1) (distSq_nonneg x y)
  have h3 : (1 - t) * distSq x p + t * distSq y p ≤ r ^ 2 := by
    nlinarith [show distSq x p ≤ r ^ 2 from hx, show distSq y p ≤ r ^ 2 from hy]
  linarith

lemma center_mem_closedDisk (p : Pt2) (r : ℝ) : p ∈ closedDisk p r := by
  show distSq p p ≤ r ^ 2
  rw [(distSq_eq_zero p p).mpr rfl]
  exact sq_nonneg r

lemma convexOn_Icc_of_deriv2_nonneg {θ θ' θ'' : ℝ → ℝ}
    (h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt θ (θ' t) t)
    (h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt θ' (θ'' t) t)
    (hnn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ θ'' t) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) θ := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) (f' := θ') (f'' := θ'') ?_ ?_ ?_ ?_
  · intro t ht
    exact (h1 t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (h1 t (interior_subset ht)).hasDerivWithinAt
  · intro t ht
    exact (h2 t (interior_subset ht)).hasDerivWithinAt
  · intro t ht
    exact hnn t (interior_subset ht)

lemma strongly_concave_of_deriv2_le {K : ℝ}
    {φ φ' φ'' : ℝ → ℝ}
    (h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t)
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ'' t ≤ -K) :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      φ t ≥ (1 - t) * φ 0 + t * φ 1 + (K / 2) * t * (1 - t) := by
  let θ : ℝ → ℝ := fun t => -φ t - (K / 2) * t ^ 2
  let θ' : ℝ → ℝ := fun t => -φ' t - K * t
  let θ'' : ℝ → ℝ := fun t => -φ'' t - K
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) θ := by
    refine convexOn_Icc_of_deriv2_nonneg (θ' := θ') (θ'' := θ'') ?_ ?_ ?_
    · intro t ht
      have hkt : HasDerivAt (fun u : ℝ => (K / 2) * u ^ 2) ((K / 2) * (2 * t)) t := by
        simpa using ((hasDerivAt_pow 2 t).const_mul (K / 2))
      have hsub := (h1 t ht).neg.sub hkt
      convert hsub using 1
      dsimp [θ']
      ring
    · intro t ht
      have hkt : HasDerivAt (fun u : ℝ => K * u) K t := by
        simpa using ((hasDerivAt_id t).const_mul K)
      exact (h2 t ht).neg.sub hkt
    · intro t ht
      have := hle t ht
      dsimp [θ'']
      linarith
  intro t ht0 ht1
  have hcv := hconv.2 (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
    (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, zero_add, mul_zero, sub_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, one_pow, θ] at hcv
  linarith

lemma strongly_concave_add_of_deriv2_bound {f h : Pt2 → ℝ} {s : Set Pt2} {c ε : ℝ}
    (hf : IsStronglyConcaveOn f s c) (hε : ε < c)
    (hh : ∀ x ∈ s, ∀ y ∈ s, ∃ ψ' ψ'' : ℝ → ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun u => h ((1 - u) * x.1 + u * y.1, (1 - u) * x.2 + u * y.2)) (ψ' t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ' (ψ'' t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ψ'' t ≤ ε * distSq x y)) :
    IsStronglyConcaveOn (fun x => f x + h x) s (c - ε) := by
  refine ⟨sub_pos.mpr hε, ?_⟩
  intro x hx y hy t ht0 ht1
  obtain ⟨ψ', ψ'', h1, h2, hle⟩ := hh x hx y hy
  let θ : ℝ → ℝ := fun u =>
    (ε * distSq x y / 2) * u ^ 2 -
      h ((1 - u) * x.1 + u * y.1, (1 - u) * x.2 + u * y.2)
  let θ' : ℝ → ℝ := fun u => ε * distSq x y * u - ψ' u
  let θ'' : ℝ → ℝ := fun u => ε * distSq x y - ψ'' u
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) θ := by
    refine convexOn_Icc_of_deriv2_nonneg (θ' := θ') (θ'' := θ'') ?_ ?_ ?_
    · intro u hu
      have hkt : HasDerivAt (fun v : ℝ => (ε * distSq x y / 2) * v ^ 2)
          ((ε * distSq x y / 2) * (2 * u)) u := by
        simpa using ((hasDerivAt_pow 2 u).const_mul (ε * distSq x y / 2))
      have hsub := hkt.sub (h1 u hu)
      convert hsub using 1
      dsimp [θ']
      ring
    · intro u hu
      have hkt : HasDerivAt (fun v : ℝ => ε * distSq x y * v) (ε * distSq x y) u := by
        simpa using ((hasDerivAt_id u).const_mul (ε * distSq x y))
      exact hkt.sub (h2 u hu)
    · intro u hu
      have := hle u hu
      dsimp [θ'']
      linarith
  have hcv := hconv.2 (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
    (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, zero_add, add_zero, sub_zero, sub_self, zero_mul, one_mul, mul_zero,
    mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow, θ] at hcv
  have hfx := hf.2 x hx y hy t ht0 ht1
  linarith

noncomputable def liftedMean (s : Slab2D) (σ : ℝ) : Pt2 :=
  (s.offset * Real.cos s.angle - σ * Real.sin s.angle,
   s.offset * Real.sin s.angle + σ * Real.cos s.angle)

noncomputable def normProj (s : Slab2D) (x : Pt2) : ℝ :=
  Real.cos s.angle * x.1 + Real.sin s.angle * x.2 - s.offset

noncomputable def tangProj (s : Slab2D) (x : Pt2) : ℝ :=
  -Real.sin s.angle * x.1 + Real.cos s.angle * x.2

noncomputable def quadLifted (s : Slab2D) (σ : ℝ) (x : Pt2) : ℝ :=
  (normProj s x) ^ 2 / 2 + (tangProj s x - σ) ^ 2 / (2 * σ ^ 2)

noncomputable def rawSum {k : ℕ} (S : Fin k → Slab2D) (σ : ℝ) (x : Pt2) : ℝ :=
  ∑ i : Fin k, Real.exp (-(quadLifted (S i) σ x))

lemma norm_tang_sq (θ dx dy : ℝ) :
    (Real.cos θ * dx + Real.sin θ * dy) ^ 2 + (-Real.sin θ * dx + Real.cos θ * dy) ^ 2 =
      dx ^ 2 + dy ^ 2 := by
  have hsc : (Real.sin θ) ^ 2 + (Real.cos θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  calc
    (Real.cos θ * dx + Real.sin θ * dy) ^ 2 + (-Real.sin θ * dx + Real.cos θ * dy) ^ 2
        = ((Real.sin θ) ^ 2 + (Real.cos θ) ^ 2) * (dx ^ 2 + dy ^ 2) := by ring
    _ = dx ^ 2 + dy ^ 2 := by rw [hsc, one_mul]

lemma normProj_seg (s : Slab2D) (x y : Pt2) (t : ℝ) :
    normProj s ((1 - t) * x.1 + t * y.1, (1 - t) * x.2 + t * y.2) =
      normProj s x + t * (Real.cos s.angle * (y.1 - x.1) + Real.sin s.angle * (y.2 - x.2)) := by
  unfold normProj
  ring

lemma tangProj_seg (s : Slab2D) (x y : Pt2) (t : ℝ) :
    tangProj s ((1 - t) * x.1 + t * y.1, (1 - t) * x.2 + t * y.2) =
      tangProj s x + t * (-Real.sin s.angle * (y.1 - x.1) + Real.cos s.angle * (y.2 - x.2)) := by
  unfold tangProj
  ring

lemma abs_mul_exp_neg_sq_le_one (u : ℝ) : |u * Real.exp (-(u ^ 2 / 2))| ≤ 1 := by
  have h1 : 1 + u ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (u ^ 2 / 2)]
  have h2 : |u| ≤ 1 + u ^ 2 / 2 := by
    have hsq : (|u| - 1) ^ 2 ≥ 0 := sq_nonneg _
    have hab : |u| ^ 2 = u ^ 2 := sq_abs u
    nlinarith only [hsq, hab]
  have h3 : |u| ≤ Real.exp (u ^ 2 / 2) := le_trans h2 h1
  rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg]
  have hpos : 0 < Real.exp (u ^ 2 / 2) := Real.exp_pos _
  calc
    |u| * (Real.exp (u ^ 2 / 2))⁻¹ ≤ Real.exp (u ^ 2 / 2) * (Real.exp (u ^ 2 / 2))⁻¹ :=
      mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr hpos.le)
    _ = 1 := mul_inv_cancel₀ hpos.ne'

lemma abs_sq_sub_one_mul_exp_neg_sq_le_one (u : ℝ) :
    |(u ^ 2 - 1) * Real.exp (-(u ^ 2 / 2))| ≤ 1 := by
  have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ u ^ 2 / 2) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial,
    Nat.cast_one, div_one, pow_one] at hsum
  have hexp_ge : 1 + u ^ 2 / 2 + (u ^ 2 / 2) ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) := by
    norm_num at hsum ⊢
    linarith
  have hup : u ^ 2 - 1 ≤ Real.exp (u ^ 2 / 2) := by
    nlinarith only [sq_nonneg (u ^ 2 - 2), hexp_ge]
  have hlo : -(u ^ 2 - 1) ≤ Real.exp (u ^ 2 / 2) := by
    nlinarith only [sq_nonneg u, hexp_ge]
  have habs : |u ^ 2 - 1| ≤ Real.exp (u ^ 2 / 2) := abs_le.mpr ⟨by linarith, hup⟩
  rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg]
  have hpos : 0 < Real.exp (u ^ 2 / 2) := Real.exp_pos _
  calc
    |u ^ 2 - 1| * (Real.exp (u ^ 2 / 2))⁻¹ ≤
        Real.exp (u ^ 2 / 2) * (Real.exp (u ^ 2 / 2))⁻¹ :=
      mul_le_mul_of_nonneg_right habs (inv_nonneg.mpr hpos.le)
    _ = 1 := mul_inv_cancel₀ hpos.ne'

lemma mul_exp_neg_half_le_two {q : ℝ} (_hq : 0 ≤ q) : q * Real.exp (-(q / 2)) ≤ 2 := by
  have h1 : q / 2 ≤ Real.exp (q / 2) := by linarith [Real.add_one_le_exp (q / 2)]
  have hpos : 0 < Real.exp (q / 2) := Real.exp_pos _
  rw [Real.exp_neg]
  calc
    q * (Real.exp (q / 2))⁻¹ = 2 * ((q / 2) * (Real.exp (q / 2))⁻¹) := by ring
    _ ≤ 2 * (Real.exp (q / 2) * (Real.exp (q / 2))⁻¹) := by gcongr
    _ = 2 := by rw [mul_inv_cancel₀ hpos.ne', mul_one]

lemma exp_neg_le_one_sub_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (-u) ≤ 1 - u / 2 := by
  have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hpos : 0 < 1 + u := by linarith
  rw [Real.exp_neg]
  have h2 : (Real.exp u)⁻¹ ≤ (1 + u)⁻¹ := inv_anti₀ hpos h1
  have h3 : (1 + u)⁻¹ ≤ 1 - u / 2 := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith only [hu0, hu1]
  linarith

lemma exp_neg_le_div_cube {u : ℝ} (hu : 0 < u) : Real.exp (-u) ≤ 6 / u ^ 3 := by
  have hsum := Real.sum_le_exp_of_nonneg hu.le 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hsum
  have hge : u ^ 3 / 6 ≤ Real.exp u := by
    have h012 : 0 ≤ u ^ 0 / ↑1 + u ^ 1 / ↑1 + u ^ 2 / ↑2 := by positivity
    norm_num at hsum ⊢
    linarith
  rw [Real.exp_neg]
  have hpow : 0 < u ^ 3 / 6 := by positivity
  have hinv := inv_anti₀ hpow hge
  calc
    (Real.exp u)⁻¹ ≤ (u ^ 3 / 6)⁻¹ := hinv
    _ = 6 / u ^ 3 := by ring

private lemma cs_quad_2d (a b c d : ℝ) :
    (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith only [sq_nonneg (a * d - b * c)]

lemma outer_self_bounds (s : Slab2D) {σ : ℝ} (hσ1 : 1 ≤ σ)
    {x y : Pt2} (hx : x ∈ closedDisk (liftedMean s σ) (1 / 2))
    (hy : y ∈ closedDisk (liftedMean s σ) (1 / 2)) :
    let term := fun w => Real.exp (-(quadLifted s σ w))
    (∀ w, distSq w (liftedMean s σ) = (1 / 2 : ℝ) ^ 2 →
      term w ≤ term (liftedMean s σ) - 1 / (16 * σ ^ 2)) ∧
    (∃ ψ' ψ'' : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt (fun u => term ((1 - u) * x.1 + u * y.1, (1 - u) * x.2 + u * y.2)) (ψ' t) t) ∧
      (∀ t : ℝ, HasDerivAt ψ' (ψ'' t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ψ'' t ≤ -(9 / (16 * σ ^ 2)) * distSq x y)) := by
  intro term
  have hσpos : 0 < σ := by linarith
  have hσne : σ ≠ 0 := hσpos.ne'
  have hsig1 : 1 ≤ σ ^ 2 := by nlinarith only [hσ1]
  have hcenter : normProj s (liftedMean s σ) = 0 ∧ tangProj s (liftedMean s σ) - σ = 0 := by
    have hsc : (Real.sin s.angle) ^ 2 + (Real.cos s.angle) ^ 2 = 1 := Real.sin_sq_add_cos_sq s.angle
    unfold normProj tangProj liftedMean
    constructor
    · calc
        Real.cos s.angle * (s.offset * Real.cos s.angle - σ * Real.sin s.angle) +
            Real.sin s.angle * (s.offset * Real.sin s.angle + σ * Real.cos s.angle) - s.offset
            = s.offset * ((Real.sin s.angle) ^ 2 + (Real.cos s.angle) ^ 2) - s.offset := by ring
        _ = 0 := by rw [hsc, mul_one, sub_self]
    · calc
        -Real.sin s.angle * (s.offset * Real.cos s.angle - σ * Real.sin s.angle) +
            Real.cos s.angle * (s.offset * Real.sin s.angle + σ * Real.cos s.angle) - σ
            = σ * ((Real.sin s.angle) ^ 2 + (Real.cos s.angle) ^ 2) - σ := by ring
        _ = 0 := by rw [hsc, mul_one, sub_self]
  have hterm_c : term (liftedMean s σ) = 1 := by
    dsimp [term, quadLifted]
    rw [hcenter.1, hcenter.2]
    norm_num
  have huv_eq : ∀ w : Pt2,
      normProj s w = Real.cos s.angle * (w.1 - (liftedMean s σ).1) +
        Real.sin s.angle * (w.2 - (liftedMean s σ).2) ∧
      tangProj s w - σ = -Real.sin s.angle * (w.1 - (liftedMean s σ).1) +
        Real.cos s.angle * (w.2 - (liftedMean s σ).2) := by
    intro w
    have hsc : (Real.sin s.angle) ^ 2 + (Real.cos s.angle) ^ 2 = 1 := Real.sin_sq_add_cos_sq s.angle
    unfold normProj tangProj liftedMean
    constructor
    · calc
        Real.cos s.angle * w.1 + Real.sin s.angle * w.2 - s.offset
            = Real.cos s.angle * w.1 + Real.sin s.angle * w.2 -
                s.offset * ((Real.sin s.angle) ^ 2 + (Real.cos s.angle) ^ 2) := by rw [hsc, mul_one]
        _ = Real.cos s.angle * (w.1 - (s.offset * Real.cos s.angle - σ * Real.sin s.angle)) +
              Real.sin s.angle * (w.2 - (s.offset * Real.sin s.angle + σ * Real.cos s.angle)) := by ring
    · calc
        -Real.sin s.angle * w.1 + Real.cos s.angle * w.2 - σ
            = -Real.sin s.angle * w.1 + Real.cos s.angle * w.2 -
                σ * ((Real.sin s.angle) ^ 2 + (Real.cos s.angle) ^ 2) := by rw [hsc, mul_one]
        _ = -Real.sin s.angle * (w.1 - (s.offset * Real.cos s.angle - σ * Real.sin s.angle)) +
              Real.cos s.angle * (w.2 - (s.offset * Real.sin s.angle + σ * Real.cos s.angle)) := by ring
  have huv_sq : ∀ w : Pt2,
      (normProj s w) ^ 2 + (tangProj s w - σ) ^ 2 = distSq w (liftedMean s σ) := by
    intro w
    rw [(huv_eq w).1, (huv_eq w).2, norm_tang_sq]
    unfold distSq
    rfl
  constructor
  · intro w hw
    have hsum := huv_sq w
    rw [hw] at hsum
    have hq_ge : 1 / (8 * σ ^ 2) ≤ quadLifted s σ w := by
      unfold quadLifted
      have hnp : (normProj s w) ^ 2 ≤ (normProj s w) ^ 2 * σ ^ 2 := by
        nlinarith only [hsig1, sq_nonneg (normProj s w)]
      rw [div_add_div _ _ (by norm_num) (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hsum, hnp, hsig1, sq_nonneg (tangProj s w - σ)]
    have hq_le1 : 1 / (8 * σ ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith only [hsig1]
    have hexp_le : term w ≤ Real.exp (-(1 / (8 * σ ^ 2))) :=
      Real.exp_le_exp.mpr (neg_le_neg hq_ge)
    have hsub := exp_neg_le_one_sub_half (by positivity : 0 ≤ 1 / (8 * σ ^ 2)) hq_le1
    have hhalf : 1 / (8 * σ ^ 2) / 2 = 1 / (16 * σ ^ 2) := by ring
    rw [hterm_c]
    linarith
  · let u0 : ℝ := normProj s x
    let du : ℝ := Real.cos s.angle * (y.1 - x.1) + Real.sin s.angle * (y.2 - x.2)
    let v0 : ℝ := tangProj s x - σ
    let dv : ℝ := -Real.sin s.angle * (y.1 - x.1) + Real.cos s.angle * (y.2 - x.2)
    let u : ℝ → ℝ := fun t => u0 + t * du
    let v : ℝ → ℝ := fun t => v0 + t * dv
    let Q : ℝ → ℝ := fun t => (u t) ^ 2 / 2 + (v t) ^ 2 / (2 * σ ^ 2)
    let Q' : ℝ → ℝ := fun t => u t * du + v t * dv / σ ^ 2
    let Q'' : ℝ := du ^ 2 + dv ^ 2 / σ ^ 2
    let f : ℝ → ℝ := fun t => Real.exp (-(Q t))
    let ψ' : ℝ → ℝ := fun t => -(Q' t) * f t
    let ψ'' : ℝ → ℝ := fun t => (-Q'' + (Q' t) ^ 2) * f t
    have hu_deriv : ∀ t : ℝ, HasDerivAt u du t := fun t => by
      simpa [u] using ((hasDerivAt_id t).mul_const du).const_add u0
    have hv_deriv : ∀ t : ℝ, HasDerivAt v dv t := fun t => by
      simpa [v] using ((hasDerivAt_id t).mul_const dv).const_add v0
    have hQ_deriv : ∀ t : ℝ, HasDerivAt Q (Q' t) t := fun t => by
      have h1 := ((hu_deriv t).pow 2).div_const (2 : ℝ)
      have h2 := ((hv_deriv t).pow 2).div_const (2 * σ ^ 2)
      convert h1.add h2 using 1
      dsimp [Q']
      field_simp [hσne]
    have hQ'_deriv : ∀ t : ℝ, HasDerivAt Q' Q'' t := fun t => by
      have h1 := (hu_deriv t).mul_const du
      have h2 := ((hv_deriv t).mul_const dv).div_const (σ ^ 2)
      convert h1.add h2 using 1
      dsimp [Q'']; ring
    have hf_deriv : ∀ t : ℝ, HasDerivAt f (ψ' t) t := fun t => by
      convert (hQ_deriv t).neg.exp using 1
      dsimp [ψ', f]; ring
    refine ⟨ψ', ψ'', ?_, ?_, ?_⟩
    · intro t
      have heq : (fun z => term ((1 - z) * x.1 + z * y.1, (1 - z) * x.2 + z * y.2)) = f := by
        ext z
        dsimp [term, quadLifted, f, Q, u, v, u0, du, v0, dv]
        rw [normProj_seg s x y z, tangProj_seg s x y z]
        ring_nf
      rw [heq]
      exact hf_deriv t
    · intro t
      have hp := (hQ'_deriv t).neg.mul (hf_deriv t)
      convert hp using 1
      dsimp [ψ'', ψ']; ring
    · intro t ht
      let segt : Pt2 := ((1 - t) * x.1 + t * y.1, (1 - t) * x.2 + t * y.2)
      have hseg_mem : segt ∈ closedDisk (liftedMean s σ) (1 / 2) :=
        seg_mem_closedDisk hx hy ht.1 ht.2
      have hu_eq : u t = normProj s segt := by
        dsimp [u, u0, du, segt]; rw [normProj_seg]
      have hv_eq : v t = tangProj s segt - σ := by
        dsimp [v, v0, dv, segt]; rw [tangProj_seg]; ring
      have huv_disk : (u t) ^ 2 + (v t) ^ 2 ≤ 1 / 4 := by
        rw [hu_eq, hv_eq, huv_sq]
        have : distSq segt (liftedMean s σ) ≤ (1 / 2 : ℝ) ^ 2 := hseg_mem
        linarith
      have huv_sig : (u t) ^ 2 + (v t) ^ 2 / σ ^ 2 ≤ 1 / 4 := by
        have h1 : (v t) ^ 2 / σ ^ 2 ≤ (v t) ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith only [hsig1, sq_nonneg (v t)]
        linarith
      have hQ_le : Q t ≤ 1 / 4 := by
        dsimp [Q]
        have h1 : (v t) ^ 2 / (2 * σ ^ 2) ≤ (v t) ^ 2 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [hsig1, sq_nonneg (v t)]
        linarith
      have hcs : (Q' t) ^ 2 ≤ ((u t) ^ 2 + (v t) ^ 2 / σ ^ 2) * Q'' := by
        have hcs0 := cs_quad_2d (u t) (v t / σ) du (dv / σ)
        have h1 : Q' t = u t * du + (v t / σ) * (dv / σ) := by
          dsimp [Q']; ring
        have h2 : (u t) ^ 2 + (v t / σ) ^ 2 = (u t) ^ 2 + (v t) ^ 2 / σ ^ 2 := by ring
        have h3 : du ^ 2 + (dv / σ) ^ 2 = Q'' := by dsimp [Q'']; ring
        rw [h1, ← h2, ← h3]
        exact hcs0
      have hcs_quarter : (Q' t) ^ 2 ≤ (1 / 4 : ℝ) * Q'' := by
        have hQnn : 0 ≤ Q'' := by dsimp [Q'']; positivity
        exact le_trans hcs (mul_le_mul_of_nonneg_right huv_sig hQnn)
      have hid : du ^ 2 + dv ^ 2 = distSq x y := by
        dsimp [du, dv]; rw [norm_tang_sq]; unfold distSq; ring
      have hQ''_ge : distSq x y / σ ^ 2 ≤ Q'' := by
        dsimp [Q'']
        have hdu_ge : du ^ 2 / σ ^ 2 ≤ du ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith only [hsig1, sq_nonneg du]
        have heq : distSq x y / σ ^ 2 = du ^ 2 / σ ^ 2 + dv ^ 2 / σ ^ 2 := by
          rw [← hid]; ring
        linarith
      have hf_ge : 3 / 4 ≤ f t := by
        dsimp [f]
        have h1 : 1 - Q t ≤ Real.exp (-(Q t)) := by linarith [Real.add_one_le_exp (-(Q t))]
        linarith
      have hmain : -Q'' + (Q' t) ^ 2 ≤ -(3 / 4 : ℝ) * Q'' := by linarith
      have hmain2 : -Q'' + (Q' t) ^ 2 ≤ -(3 / (4 * σ ^ 2)) * distSq x y := by
        have h34 : -(3 / 4 : ℝ) * Q'' ≤ -(3 / 4 : ℝ) * (distSq x y / σ ^ 2) := by linarith
        linarith [show -(3 / 4 : ℝ) * (distSq x y / σ ^ 2) = -(3 / (4 * σ ^ 2)) * distSq x y by ring]
      have hfnneg : 0 ≤ f t := (Real.exp_pos _).le
      have hneg : -(3 / (4 * σ ^ 2)) * distSq x y ≤ 0 := by
        have : 0 ≤ (3 / (4 * σ ^ 2)) * distSq x y :=
          mul_nonneg (by positivity) (distSq_nonneg x y)
        linarith
      calc
        (-Q'' + (Q' t) ^ 2) * f t ≤ (-(3 / (4 * σ ^ 2)) * distSq x y) * f t :=
          mul_le_mul_of_nonneg_right hmain2 hfnneg
        _ ≤ (-(3 / (4 * σ ^ 2)) * distSq x y) * (3 / 4) := by
          nlinarith only [hf_ge, hneg]
        _ = -(9 / (16 * σ ^ 2)) * distSq x y := by ring

lemma outer_other_bounds (si sj : Slab2D) {σ α : ℝ} (hσ1 : 1 ≤ σ) (_hα : 0 < α)
    (hx0 : ∀ w : Pt2, distSq w (liftedMean si σ) ≤ (1 / 2 : ℝ) ^ 2 → α * σ ^ 2 ≤ quadLifted sj σ w)
    {x y : Pt2} (hx : x ∈ closedDisk (liftedMean si σ) (1 / 2))
    (hy : y ∈ closedDisk (liftedMean si σ) (1 / 2)) :
    let term := fun w => Real.exp (-(quadLifted sj σ w))
    ∃ ψ' ψ'' : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt (fun u => term ((1 - u) * x.1 + u * y.1, (1 - u) * x.2 + u * y.2)) (ψ' t) t) ∧
      (∀ t : ℝ, HasDerivAt ψ' (ψ'' t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ψ'' t ≤ 4 * Real.exp (-((α / 2) * σ ^ 2)) * distSq x y) := by
  intro term
  have hσpos : 0 < σ := by linarith
  have hσne : σ ≠ 0 := hσpos.ne'
  have hsig1 : 1 ≤ σ ^ 2 := by nlinarith only [hσ1]
  let u0 : ℝ := normProj sj x
  let du : ℝ := Real.cos sj.angle * (y.1 - x.1) + Real.sin sj.angle * (y.2 - x.2)
  let v0 : ℝ := tangProj sj x - σ
  let dv : ℝ := -Real.sin sj.angle * (y.1 - x.1) + Real.cos sj.angle * (y.2 - x.2)
  let u : ℝ → ℝ := fun t => u0 + t * du
  let v : ℝ → ℝ := fun t => v0 + t * dv
  let Q : ℝ → ℝ := fun t => (u t) ^ 2 / 2 + (v t) ^ 2 / (2 * σ ^ 2)
  let Q' : ℝ → ℝ := fun t => u t * du + v t * dv / σ ^ 2
  let Q'' : ℝ := du ^ 2 + dv ^ 2 / σ ^ 2
  let f : ℝ → ℝ := fun t => Real.exp (-(Q t))
  let ψ' : ℝ → ℝ := fun t => -(Q' t) * f t
  let ψ'' : ℝ → ℝ := fun t => (-Q'' + (Q' t) ^ 2) * f t
  have hu_deriv : ∀ t : ℝ, HasDerivAt u du t := fun t => by
    simpa [u] using ((hasDerivAt_id t).mul_const du).const_add u0
  have hv_deriv : ∀ t : ℝ, HasDerivAt v dv t := fun t => by
    simpa [v] using ((hasDerivAt_id t).mul_const dv).const_add v0
  have hQ_deriv : ∀ t : ℝ, HasDerivAt Q (Q' t) t := fun t => by
    have h1 := ((hu_deriv t).pow 2).div_const (2 : ℝ)
    have h2 := ((hv_deriv t).pow 2).div_const (2 * σ ^ 2)
    convert h1.add h2 using 1
    dsimp [Q']
    field_simp [hσne]
  have hQ'_deriv : ∀ t : ℝ, HasDerivAt Q' Q'' t := fun t => by
    have h1 := (hu_deriv t).mul_const du
    have h2 := ((hv_deriv t).mul_const dv).div_const (σ ^ 2)
    convert h1.add h2 using 1
    dsimp [Q'']; ring
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (ψ' t) t := fun t => by
    convert (hQ_deriv t).neg.exp using 1
    dsimp [ψ', f]; ring
  refine ⟨ψ', ψ'', ?_, ?_, ?_⟩
  · intro t
    have heq : (fun z => term ((1 - z) * x.1 + z * y.1, (1 - z) * x.2 + z * y.2)) = f := by
      ext z
      dsimp [term, quadLifted, f, Q, u, v, u0, du, v0, dv]
      rw [normProj_seg sj x y z, tangProj_seg sj x y z]
      ring_nf
    rw [heq]
    exact hf_deriv t
  · intro t
    have hp := (hQ'_deriv t).neg.mul (hf_deriv t)
    convert hp using 1
    dsimp [ψ'', ψ']; ring
  · intro t ht
    let segt : Pt2 := ((1 - t) * x.1 + t * y.1, (1 - t) * x.2 + t * y.2)
    have hseg_mem : segt ∈ closedDisk (liftedMean si σ) (1 / 2) :=
      seg_mem_closedDisk hx hy ht.1 ht.2
    have hQ_eq : Q t = quadLifted sj σ segt := by
      dsimp [Q, u, v, u0, du, v0, dv, quadLifted, segt]
      rw [normProj_seg sj x y t, tangProj_seg sj x y t]
      ring_nf
    have hQ_ge : α * σ ^ 2 ≤ Q t := by rw [hQ_eq]; exact hx0 segt hseg_mem
    have hQ_nn : 0 ≤ Q t := by dsimp [Q]; positivity
    have hid : du ^ 2 + dv ^ 2 = distSq x y := by
      dsimp [du, dv]; rw [norm_tang_sq]; unfold distSq; ring
    have hdv_le : dv ^ 2 / σ ^ 2 ≤ dv ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hsig1, sq_nonneg dv]
    have hQ''_le : Q'' ≤ distSq x y := by
      dsimp [Q'']; linarith
    have hcs : (Q' t) ^ 2 ≤ 2 * Q t * Q'' := by
      have hcs0 := cs_quad_2d (u t) (v t / σ) du (dv / σ)
      have h1 : Q' t = u t * du + (v t / σ) * (dv / σ) := by
        dsimp [Q']; ring
      have h2 : (u t) ^ 2 + (v t / σ) ^ 2 = 2 * Q t := by
        dsimp [Q]; ring
      have h3 : du ^ 2 + (dv / σ) ^ 2 = Q'' := by dsimp [Q'']; ring
      rw [h1, ← h2, ← h3]
      exact hcs0
    have hQ'sq_le : (Q' t) ^ 2 ≤ 2 * Q t * distSq x y :=
      le_trans hcs (mul_le_mul_of_nonneg_left hQ''_le (by positivity))
    have hf_eq : f t = Real.exp (-(Q t / 2)) * Real.exp (-(Q t / 2)) := by
      dsimp [f]; rw [← Real.exp_add]; congr 1; ring
    have h2exp : Real.exp (-(Q t / 2)) ≤ Real.exp (-((α / 2) * σ ^ 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hQ''_nn : 0 ≤ Q'' := by dsimp [Q'']; positivity
    have hstep1 : 2 * (Q t * Real.exp (-(Q t / 2))) ≤ 2 * 2 :=
      mul_le_mul_of_nonneg_left (mul_exp_neg_half_le_two hQ_nn) (by norm_num)
    have hstep2 : 2 * (Q t * Real.exp (-(Q t / 2))) * Real.exp (-(Q t / 2)) ≤
        2 * 2 * Real.exp (-((α / 2) * σ ^ 2)) :=
      mul_le_mul hstep1 h2exp (Real.exp_pos _).le (by norm_num)
    calc
      (-Q'' + (Q' t) ^ 2) * f t ≤ (Q' t) ^ 2 * f t :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ ≤ (2 * Q t * distSq x y) * f t :=
        mul_le_mul_of_nonneg_right hQ'sq_le (Real.exp_pos _).le
      _ = 2 * (Q t * Real.exp (-(Q t / 2))) * Real.exp (-(Q t / 2)) * distSq x y := by
        rw [hf_eq]; ring
      _ ≤ 2 * 2 * Real.exp (-((α / 2) * σ ^ 2)) * distSq x y :=
        mul_le_mul_of_nonneg_right hstep2 (distSq_nonneg x y)
      _ = 4 * Real.exp (-((α / 2) * σ ^ 2)) * distSq x y := by ring

lemma outer_other_quad_ge (si sj : Slab2D) {σ s_min d_max : ℝ}
    (hσpos : 0 < σ) (hs_pos : 0 < s_min)
    (hsin : s_min ≤ |Real.sin (sj.angle - si.angle)|)
    (hdi : |si.offset| ≤ d_max) (hdj : |sj.offset| ≤ d_max)
    (hCoff_le : (2 * d_max + 1) ≤ s_min * σ / 2)
    {w : Pt2} (hw : distSq w (liftedMean si σ) ≤ (1 / 2 : ℝ) ^ 2) :
    (s_min ^ 2 / 8) * σ ^ 2 ≤ quadLifted sj σ w := by
  have hproj : normProj sj w =
      normProj sj (liftedMean si σ) +
        (Real.cos sj.angle * (w.1 - (liftedMean si σ).1) +
         Real.sin sj.angle * (w.2 - (liftedMean si σ).2)) := by
    unfold normProj; ring
  have hd_diff_sq : (Real.cos sj.angle * (w.1 - (liftedMean si σ).1) +
      Real.sin sj.angle * (w.2 - (liftedMean si σ).2)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have := norm_tang_sq sj.angle (w.1 - (liftedMean si σ).1) (w.2 - (liftedMean si σ).2)
    unfold distSq at hw
    nlinarith only [this, hw, sq_nonneg (-Real.sin sj.angle * (w.1 - (liftedMean si σ).1) +
      Real.cos sj.angle * (w.2 - (liftedMean si σ).2))]
  have hd_diff : |Real.cos sj.angle * (w.1 - (liftedMean si σ).1) +
      Real.sin sj.angle * (w.2 - (liftedMean si σ).2)| ≤ 1 / 2 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]
    exact hd_diff_sq
  have hcenter_eq : normProj sj (liftedMean si σ) =
      si.offset * (Real.cos sj.angle * Real.cos si.angle +
        Real.sin sj.angle * Real.sin si.angle) - sj.offset +
      σ * Real.sin (sj.angle - si.angle) := by
    unfold normProj liftedMean
    rw [Real.sin_sub]
    ring
  have hcos_sin_bd : |Real.cos sj.angle * Real.cos si.angle +
      Real.sin sj.angle * Real.sin si.angle| ≤ 1 := by
    rw [← Real.cos_sub]
    exact Real.abs_cos_le_one _
  have hrem_bd : |si.offset * (Real.cos sj.angle * Real.cos si.angle +
      Real.sin sj.angle * Real.sin si.angle) - sj.offset +
      (Real.cos sj.angle * (w.1 - (liftedMean si σ).1) +
       Real.sin sj.angle * (w.2 - (liftedMean si σ).2))| ≤ 2 * d_max + 1 := by
    have h1 : |si.offset * (Real.cos sj.angle * Real.cos si.angle +
        Real.sin sj.angle * Real.sin si.angle)| ≤ |si.offset| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hcos_sin_bd
    have h2 : |si.offset * (Real.cos sj.angle * Real.cos si.angle +
        Real.sin sj.angle * Real.sin si.angle) - sj.offset| ≤ |si.offset| + |sj.offset| :=
      le_trans (abs_sub _ _) (add_le_add h1 le_rfl)
    have h3 := abs_add_le (si.offset * (Real.cos sj.angle * Real.cos si.angle +
      Real.sin sj.angle * Real.sin si.angle) - sj.offset)
      (Real.cos sj.angle * (w.1 - (liftedMean si σ).1) +
       Real.sin sj.angle * (w.2 - (liftedMean si σ).2))
    linarith
  have hsin_ge : s_min * σ ≤ |σ * Real.sin (sj.angle - si.angle)| := by
    rw [abs_mul, abs_of_pos hσpos]
    nlinarith only [hsin, hσpos]
  have hu_abs : s_min * σ / 2 ≤ |normProj sj w| := by
    rw [hproj, hcenter_eq]
    have hrew : si.offset * (Real.cos sj.angle * Real.cos si.angle +
        Real.sin sj.angle * Real.sin si.angle) - sj.offset +
        σ * Real.sin (sj.angle - si.angle) +
        (Real.cos sj.angle * (w.1 - (liftedMean si σ).1) +
         Real.sin sj.angle * (w.2 - (liftedMean si σ).2)) =
        σ * Real.sin (sj.angle - si.angle) +
        (si.offset * (Real.cos sj.angle * Real.cos si.angle +
        Real.sin sj.angle * Real.sin si.angle) - sj.offset +
        (Real.cos sj.angle * (w.1 - (liftedMean si σ).1) +
         Real.sin sj.angle * (w.2 - (liftedMean si σ).2))) := by ring
    rw [hrew]
    have htri := abs_sub_abs_le_abs_add (σ * Real.sin (sj.angle - si.angle))
      (si.offset * (Real.cos sj.angle * Real.cos si.angle +
      Real.sin sj.angle * Real.sin si.angle) - sj.offset +
      (Real.cos sj.angle * (w.1 - (liftedMean si σ).1) +
       Real.sin sj.angle * (w.2 - (liftedMean si σ).2)))
    linarith
  have hu_sq : (s_min * σ / 2) ^ 2 ≤ (normProj sj w) ^ 2 := by
    rw [← sq_abs (normProj sj w)]
    exact pow_le_pow_left₀ (by positivity) hu_abs 2
  unfold quadLifted
  have heq : (s_min ^ 2 / 8) * σ ^ 2 = (s_min * σ / 2) ^ 2 / 2 := by ring
  rw [heq]
  have hdn : 0 ≤ (tangProj sj w - σ) ^ 2 / (2 * σ ^ 2) := by positivity
  linarith

lemma outer_disk_strong_concave {k : ℕ} (S : Fin k → Slab2D) (i0 : Fin k)
    {σ s_min d_max : ℝ} (hσ1 : 1 ≤ σ) (hs_pos : 0 < s_min)
    (hsin : ∀ j, j ≠ i0 → s_min ≤ |Real.sin ((S j).angle - (S i0).angle)|)
    (hd_le : ∀ i, |(S i).offset| ≤ d_max)
    (hCoff_le : 2 * d_max + 1 ≤ s_min * σ / 2)
    (hB1 : 384 * (k : ℝ) / (s_min ^ 2 / 16) ^ 3 < σ) :
    IsStronglyConcaveOn (rawSum S σ) (closedDisk (liftedMean (S i0) σ) (1 / 2))
      (1 / (4 * σ ^ 2)) := by
  classical
  have hσpos : 0 < σ := by linarith
  let α : ℝ := s_min ^ 2 / 8
  have hα_pos : 0 < α := by dsimp [α]; positivity
  let selfFn : Pt2 → ℝ := fun w => Real.exp (-(quadLifted (S i0) σ w))
  let otherFn : Pt2 → ℝ := fun w =>
    ∑ j ∈ Finset.univ.erase i0, Real.exp (-(quadLifted (S j) σ w))
  have hsplit : rawSum S σ = fun w => selfFn w + otherFn w := by
    ext w
    dsimp [rawSum, selfFn, otherFn]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
  have hother_q : ∀ j : Fin k, j ≠ i0 → ∀ w : Pt2,
      distSq w (liftedMean (S i0) σ) ≤ (1 / 2 : ℝ) ^ 2 → α * σ ^ 2 ≤ quadLifted (S j) σ w :=
    fun j hji _ hw => outer_other_quad_ge (S i0) (S j) hσpos hs_pos (hsin j hji)
      (hd_le i0) (hd_le j) hCoff_le hw
  have hself_conc : IsStronglyConcaveOn selfFn (closedDisk (liftedMean (S i0) σ) (1 / 2))
      (9 / (16 * σ ^ 2)) := by
    refine ⟨by positivity, fun x hx y hy t ht0 ht1 => ?_⟩
    obtain ⟨ψ', ψ'', h1, h2, hle⟩ := (outer_self_bounds (S i0) hσ1 hx hy).2
    have hle' : ∀ u ∈ Set.Icc (0 : ℝ) 1, ψ'' u ≤ -((9 / (16 * σ ^ 2)) * distSq x y) :=
      fun u hu => by linarith [hle u hu]
    have hK := strongly_concave_of_deriv2_le (fun u _ => h1 u) (fun u _ => h2 u) hle' t ht0 ht1
    have hseg0 : ((1 - (0 : ℝ)) * x.1 + (0 : ℝ) * y.1, (1 - (0 : ℝ)) * x.2 + (0 : ℝ) * y.2) = x := by
      ext <;> ring
    have hseg1 : ((1 - (1 : ℝ)) * x.1 + (1 : ℝ) * y.1, (1 - (1 : ℝ)) * x.2 + (1 : ℝ) * y.2) = y := by
      ext <;> ring
    dsimp [selfFn] at hK ⊢
    rw [hseg0, hseg1] at hK
    linarith [hK, show (9 / (16 * σ ^ 2) * distSq x y) / 2 * t * (1 - t) =
      (9 / (16 * σ ^ 2)) / 2 * t * (1 - t) * distSq x y by ring]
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
  have hlt916 : 4 * (k : ℝ) * Real.exp (-((α / 2) * σ ^ 2)) < 9 / (16 * σ ^ 2) := by
    have h5lt9 : 5 / (16 * σ ^ 2) < 9 / (16 * σ ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [sq_pos_of_pos hσpos]
    linarith
  have hother_conc : IsStronglyConcaveOn (fun w => selfFn w + otherFn w)
      (closedDisk (liftedMean (S i0) σ) (1 / 2))
      (9 / (16 * σ ^ 2) - 4 * (k : ℝ) * Real.exp (-((α / 2) * σ ^ 2))) := by
    refine strongly_concave_add_of_deriv2_bound hself_conc hlt916 ?_
    intro x hx y hy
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
    refine ⟨fun t => ∑ j ∈ Finset.univ.erase i0, ψ'_sub j t,
      fun t => ∑ j ∈ Finset.univ.erase i0, ψ''_sub j t, ?_, ?_, ?_⟩
    · intro t _
      have hsub1 : ∀ j ∈ Finset.univ.erase i0,
          HasDerivAt (fun u => Real.exp (-(quadLifted (S j) σ
            ((1 - u) * x.1 + u * y.1, (1 - u) * x.2 + u * y.2)))) (ψ'_sub j t) t := by
        intro j hj
        have hne : j ≠ i0 := (Finset.mem_erase.mp hj).1
        dsimp [ψ'_sub]
        simp only [hne, ↓reduceDIte]
        exact (Classical.choose_spec (Classical.choose_spec (hterms j hne))).1 t
      have hs := HasDerivAt.sum hsub1
      convert hs using 1
      ext u
      simp only [Finset.sum_apply, otherFn]
    · intro t _
      have hsub2 : ∀ j ∈ Finset.univ.erase i0, HasDerivAt (ψ'_sub j) (ψ''_sub j t) t := by
        intro j hj
        have hne : j ≠ i0 := (Finset.mem_erase.mp hj).1
        dsimp [ψ'_sub, ψ''_sub]
        simp only [hne, ↓reduceDIte]
        exact (Classical.choose_spec (Classical.choose_spec (hterms j hne))).2.1 t
      have hs := HasDerivAt.sum hsub2
      convert hs using 1
      ext u
      simp only [Finset.sum_apply]
    · intro t ht
      calc
        ∑ j ∈ Finset.univ.erase i0, ψ''_sub j t
            ≤ ∑ _j ∈ Finset.univ.erase i0,
                (4 * Real.exp (-((α / 2) * σ ^ 2)) * distSq x y) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hne : j ≠ i0 := (Finset.mem_erase.mp hj).1
              dsimp [ψ''_sub]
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
  rw [hsplit]
  refine ⟨by positivity, fun x hx y hy t ht0 ht1 => ?_⟩
  have hsc := hother_conc.2 x hx y hy t ht0 ht1
  have hge_quart : 1 / (4 * σ ^ 2) ≤ 9 / (16 * σ ^ 2) - 4 * (k : ℝ) * Real.exp (-((α / 2) * σ ^ 2)) := by
    have h416 : 1 / (4 * σ ^ 2) = 4 / (16 * σ ^ 2) := by ring
    have h945 : 9 / (16 * σ ^ 2) - 5 / (16 * σ ^ 2) = 4 / (16 * σ ^ 2) := by ring
    linarith
  have hcoef : 0 ≤ (1 / 2 : ℝ) * t * (1 - t) * distSq x y :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht0) (sub_nonneg.mpr ht1)) (distSq_nonneg x y)
  have hmul_le : (1 / (4 * σ ^ 2) / 2) * t * (1 - t) * distSq x y ≤
      ((9 / (16 * σ ^ 2) - 4 * (k : ℝ) * Real.exp (-((α / 2) * σ ^ 2))) / 2) * t * (1 - t) * distSq x y := by
    nlinarith only [hge_quart, hcoef]
  linarith

lemma outer_disk_bdy_lt {k : ℕ} (hk : 0 < k) (S : Fin k → Slab2D) (i0 : Fin k)
    {σ s_min d_max : ℝ} (hσ1 : 1 ≤ σ) (hs_pos : 0 < s_min)
    (hsin : ∀ j, j ≠ i0 → s_min ≤ |Real.sin ((S j).angle - (S i0).angle)|)
    (hd_le : ∀ i, |(S i).offset| ≤ d_max)
    (hCoff_le : 2 * d_max + 1 ≤ s_min * σ / 2)
    (hB2 : 768 * (k : ℝ) / (s_min ^ 2 / 8) ^ 3 < σ)
    {y : Pt2} (hy : distSq y (liftedMean (S i0) σ) = (1 / 2 : ℝ) ^ 2) :
    rawSum S σ y < rawSum S σ (liftedMean (S i0) σ) := by
  have hσpos : 0 < σ := by linarith
  let α : ℝ := s_min ^ 2 / 8
  have hα_pos : 0 < α := by dsimp [α]; positivity
  let selfFn : Pt2 → ℝ := fun w => Real.exp (-(quadLifted (S i0) σ w))
  let otherFn : Pt2 → ℝ := fun w =>
    ∑ j ∈ Finset.univ.erase i0, Real.exp (-(quadLifted (S j) σ w))
  have hsplit : rawSum S σ = fun w => selfFn w + otherFn w := by
    ext w
    dsimp [rawSum, selfFn, otherFn]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
  have hc_mem : liftedMean (S i0) σ ∈ closedDisk (liftedMean (S i0) σ) (1 / 2) :=
    center_mem_closedDisk _ _
  have hy_mem : y ∈ closedDisk (liftedMean (S i0) σ) (1 / 2) := le_of_eq hy
  have hself_drop := (outer_self_bounds (S i0) hσ1 hc_mem hc_mem).1 y hy
  have hother_pos : 0 ≤ otherFn (liftedMean (S i0) σ) :=
    Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
  have hother_up : otherFn y ≤ (k : ℝ) * Real.exp (-(α * σ ^ 2)) := by
    calc
      otherFn y ≤ ∑ _j ∈ Finset.univ.erase i0, Real.exp (-(α * σ ^ 2)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hne := (Finset.mem_erase.mp hj).1
        exact Real.exp_le_exp.mpr (neg_le_neg
          (outer_other_quad_ge (S i0) (S j) hσpos hs_pos (hsin j hne) (hd_le i0) (hd_le j) hCoff_le hy_mem))
      _ = ((Finset.univ.erase i0).card : ℝ) * Real.exp (-(α * σ ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * Real.exp (-(α * σ ^ 2)) := by
        have hcard : ((Finset.univ.erase i0).card : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i0)).trans_eq (Fintype.card_fin k)
        gcongr
  have hother_small : (k : ℝ) * Real.exp (-(α * σ ^ 2)) < 1 / (16 * σ ^ 2) := by
    have hexp_bd : Real.exp (-(α * σ ^ 2)) ≤ 6 / (α * σ ^ 2) ^ 3 :=
      exp_neg_le_div_cube (by positivity)
    have ha_eq : α = s_min ^ 2 / 8 := rfl
    have h1 : 768 * (k : ℝ) < α ^ 3 * σ := by
      rw [ha_eq]
      have hlt := (div_lt_iff₀ (by positivity : 0 < (s_min ^ 2 / 8) ^ 3)).mp hB2
      linarith [show σ * (s_min ^ 2 / 8) ^ 3 = (s_min ^ 2 / 8) ^ 3 * σ by ring]
    have hlt : 6 * (k : ℝ) / (α ^ 3 * σ ^ 6) < 1 / (16 * σ ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hsig2 : 1 ≤ σ ^ 2 := by nlinarith only [hσ1]
      have hsig3 : 1 ≤ σ ^ 3 := by nlinarith only [hσ1, hsig2]
      have hsig36 : σ ^ 3 ≤ σ ^ 6 := by nlinarith only [hσpos, hsig3]
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have ha3 : 0 < α ^ 3 := by positivity
      have h96 : 96 * (k : ℝ) < α ^ 3 * σ := by nlinarith only [h1, hkpos, hσpos]
      have h96_3 : 96 * (k : ℝ) * σ ^ 2 < α ^ 3 * σ ^ 3 := by
        nlinarith only [h96, sq_pos_of_pos hσpos]
      have h96_6 : 96 * (k : ℝ) * σ ^ 2 < α ^ 3 * σ ^ 6 := by
        nlinarith only [h96_3, ha3, hsig36]
      linarith
    calc
      (k : ℝ) * Real.exp (-(α * σ ^ 2)) ≤ (k : ℝ) * (6 / (α * σ ^ 2) ^ 3) := by gcongr
      _ = 6 * (k : ℝ) / (α ^ 3 * σ ^ 6) := by ring
      _ < 1 / (16 * σ ^ 2) := hlt
  rw [hsplit]
  linarith

end TgAltSlab
