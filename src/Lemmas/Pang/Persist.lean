module

public import Lemmas.Defs
public import Mathlib

@[expose] public section

set_option autoImplicit false
open Set Filter
open scoped Topology

namespace GmmUniversal

lemma sum_quad_ge_single {n : ℕ} {c : Fin n → ℝ} (h : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (k : Fin n) :
    c k * (h k) ^ 2 ≤ ∑ i, c i * (h i) ^ 2 := by
  classical
  have hnonneg : ∀ i, 0 ≤ c i * (h i) ^ 2 := fun i => mul_nonneg (hc i) (sq_nonneg _)
  exact Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ k)

lemma sum_quad_pos {n : ℕ} {c v : Fin n → ℝ} (hc : ∀ i, 0 < c i) (hv : v ≠ 0) :
    0 < ∑ i, c i * (v i) ^ 2 := by
  classical
  have hv' : ∃ k, v k ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext fun k => h k)
  rcases hv' with ⟨k, hk⟩
  have hvk2 : 0 < (v k) ^ 2 := by
    have h1 : 0 < |v k| := abs_pos.mpr hk
    have h2 : (v k) ^ 2 = |v k| ^ 2 := by rw [sq_abs]
    rw [h2]
    positivity
  have hpos : 0 < c k * (v k) ^ 2 := mul_pos (hc k) hvk2
  have hle := sum_quad_ge_single v (fun i => le_of_lt (hc i)) k
  exact lt_of_lt_of_le hpos hle

lemma hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : Differentiable ℝ f) (x0 h : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x0 + s • h)) (fderiv ℝ f (x0 + t • h) h) t := by
  have hφ : HasDerivAt (fun s : ℝ => x0 + s • h) h t := by
    simpa using ((hasDerivAt_id t).smul_const h).const_add x0
  have hf' : HasFDerivAt f (fderiv ℝ f (x0 + t • h)) (x0 + t • h) :=
    (hf (x0 + t • h)).hasFDerivAt
  have hc := hf'.comp_hasDerivAt t hφ
  have hfun : (f ∘ fun s : ℝ => x0 + s • h) = (fun s : ℝ => f (x0 + s • h)) := rfl
  rw [hfun] at hc
  exact hc

lemma hasDerivAt_line_grad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf2 : Differentiable ℝ (fderiv ℝ f)) (x0 h : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ f (x0 + s • h) h)
      ((fderiv ℝ (fderiv ℝ f) (x0 + t • h) h) h) t := by
  have hφ : HasDerivAt (fun s : ℝ => x0 + s • h) h t := by
    simpa using ((hasDerivAt_id t).smul_const h).const_add x0
  let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ) h
  have hq : HasFDerivAt (fun x : E => fderiv ℝ f x h)
      (ev.comp (fderiv ℝ (fderiv ℝ f) (x0 + t • h))) (x0 + t • h) := by
    have hF : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (x0 + t • h))
        (x0 + t • h) := (hf2 (x0 + t • h)).hasFDerivAt
    have hev : HasFDerivAt ev ev (fderiv ℝ f (x0 + t • h)) :=
      ContinuousLinearMap.hasFDerivAt ev
    have hcomp := hev.comp (x0 + t • h) hF
    have hfun : ev ∘ (fderiv ℝ f) = fun x : E => fderiv ℝ f x h := by
      funext x
      simp [ev, ContinuousLinearMap.apply_apply]
    rw [hfun] at hcomp
    exact hcomp
  have hc := hq.comp_hasDerivAt t hφ
  have hval : (ev.comp (fderiv ℝ (fderiv ℝ f) (x0 + t • h))) h =
      (fderiv ℝ (fderiv ℝ f) (x0 + t • h) h) h := by
    simp [ev, ContinuousLinearMap.apply_apply]
  rw [hval] at hc
  have hfun2 : ((fun x : E => fderiv ℝ f x h) ∘ fun s : ℝ => x0 + s • h) =
      (fun s : ℝ => fderiv ℝ f (x0 + s • h) h) := rfl
  rw [hfun2] at hc
  exact hc

lemma line_second_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : Differentiable ℝ f)
    (hf2 : Differentiable ℝ (fderiv ℝ f)) (x0 h : E) (t : ℝ) :
    deriv (deriv (fun s : ℝ => f (x0 + s • h))) t =
      (fderiv ℝ (fderiv ℝ f) (x0 + t • h) h) h := by
  have hg_eq : deriv (fun s : ℝ => f (x0 + s • h)) =
      fun s : ℝ => fderiv ℝ f (x0 + s • h) h := by
    funext s
    exact (hasDerivAt_line f hf x0 h s).deriv
  rw [hg_eq]
  exact (hasDerivAt_line_grad f hf2 x0 h t).deriv

lemma one_dim_drop {g : ℝ → ℝ} {c C : ℝ}
    (hgd : Differentiable ℝ g) (hg2d : Differentiable ℝ (deriv g))
    (hC : |deriv g 0| ≤ C)
    (hg2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv (deriv g) t ≤ -c) :
    g 1 ≤ g 0 + C - c / 2 := by
  let k : ℝ → ℝ := fun t => g t - g 0 - deriv g 0 * t + (c / 2) * t ^ 2
  have hk_has : ∀ t, HasDerivAt k (deriv g t - deriv g 0 + c * t) t := by
    intro t
    have h1 : HasDerivAt g (deriv g t) t := (hgd t).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => g 0) 0 t := hasDerivAt_const _ _
    have h3 : HasDerivAt (fun s : ℝ => deriv g 0 * s) (deriv g 0) t := by
      simpa using (hasDerivAt_id t).const_mul (deriv g 0)
    have h4 : HasDerivAt (fun s : ℝ => (c / 2) * s ^ 2) (c * t) t := by
      have := (hasDerivAt_pow 2 t).const_mul (c / 2)
      convert this using 1
      ring
    have h := ((h1.sub h2).sub h3).add h4
    have hfun : (((g - fun s : ℝ => g 0) - fun s : ℝ => deriv g 0 * s) +
        fun s : ℝ => (c / 2) * s ^ 2) = k := by
      funext s; simp [k]
    rw [hfun] at h
    have hval : deriv g t - 0 - deriv g 0 + c * t = deriv g t - deriv g 0 + c * t := by ring
    rwa [hval] at h
  have hk_deriv : ∀ t, deriv k t = deriv g t - deriv g 0 + c * t := by
    intro t; exact (hk_has t).deriv
  have hdk_fun : deriv k = fun t => deriv g t - deriv g 0 + c * t := by
    funext t; exact hk_deriv t
  have hdk_differentiable : Differentiable ℝ (deriv k) := by
    rw [hdk_fun]
    exact (hg2d.sub_const _).add (differentiable_id.const_mul c)
  have hdk_has : ∀ t, HasDerivAt (deriv k) (deriv (deriv g) t + c) t := by
    intro t
    rw [hdk_fun]
    have h1 : HasDerivAt (deriv g) (deriv (deriv g) t) t := (hg2d t).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => deriv g 0) 0 t := hasDerivAt_const _ _
    have h3 : HasDerivAt (fun s : ℝ => c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have h := (h1.sub h2).add h3
    have hfun : ((deriv g - fun s : ℝ => deriv g 0) + fun s : ℝ => c * s) =
        (fun s : ℝ => deriv g s - deriv g 0 + c * s) := by
      funext s; simp
    rw [hfun] at h
    have hval : deriv (deriv g) t - 0 + c = deriv (deriv g) t + c := by ring
    rwa [hval] at h
  have hk2_deriv : ∀ t, deriv (deriv k) t = deriv (deriv g) t + c := by
    intro t
    exact (hdk_has t).deriv
  have hanti1 : AntitoneOn (deriv k) (Set.Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact hdk_differentiable.continuous.continuousOn
    · exact hdk_differentiable.differentiableOn
    · intro t ht
      rw [hk2_deriv t]
      have htI : t ∈ Set.Icc (0 : ℝ) 1 := by
        rw [interior_Icc] at ht
        exact Set.Ioo_subset_Icc_self ht
      have := hg2 t htI
      linarith
  have hdk0 : deriv k 0 = 0 := by
    rw [hk_deriv 0]
    ring
  have hk_deriv_nonpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, deriv k t ≤ 0 := by
    intro t ht
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
    have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    have hle : deriv k t ≤ deriv k 0 := hanti1 h0I htI htI.1
    rw [hdk0] at hle
    exact hle
  have hk_diff : Differentiable ℝ k := fun t => (hk_has t).differentiableAt
  have hanti2 : AntitoneOn k (Set.Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact hk_diff.continuous.continuousOn
    · intro t ht
      exact (hk_has t).differentiableAt.differentiableWithinAt
    · intro t ht
      have htI : t ∈ Set.Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at ht
      exact hk_deriv_nonpos t htI
  have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h1I : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hk10 : k 1 ≤ k 0 := hanti2 h0I h1I (by norm_num)
  have hk0 : k 0 = 0 := by simp [k]
  have hk1 : k 1 = g 1 - g 0 - deriv g 0 + c / 2 := by simp [k]
  rw [hk1, hk0] at hk10
  have hC2 : deriv g 0 ≤ C := le_trans (le_abs_self _) hC
  linarith

lemma box_crit_persist {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x0 b c : Fin n → ℝ)
    (hf : Differentiable ℝ f) (hf2 : Differentiable ℝ (fderiv ℝ f))
    (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    (hhess : ∀ x : Fin n → ℝ, x ∈ Set.univ.pi (fun i => Set.Icc (x0 i - b i) (x0 i + b i)) →
      ∀ v : Fin n → ℝ, (fderiv ℝ (fderiv ℝ f) x v) v ≤ -∑ i, c i * (v i) ^ 2)
    (G : ℝ)
    (hgrad : ∀ h : Fin n → ℝ, (∀ i, |h i| ≤ b i) → |fderiv ℝ f x0 h| ≤ G)
    (hsmall : ∀ k, 2 * G < c k * (b k) ^ 2) :
    ∃ p : Fin n → ℝ, (∀ i, |p i - x0 i| < b i) ∧ IsNondegMode f p := by
  classical
  let box : Set (Fin n → ℝ) := Set.univ.pi (fun i => Set.Icc (x0 i - b i) (x0 i + b i))
  have hbox_compact : IsCompact box := by
    dsimp [box]
    exact isCompact_univ_pi (fun i => isCompact_Icc)
  have hx0box : x0 ∈ box := by
    intro i hi
    constructor <;> linarith [hb i]
  have hbox_nonempty : box.Nonempty := ⟨x0, hx0box⟩
  have hcont : Continuous f := hf.continuous
  obtain ⟨p, hpbox, hpmax⟩ := hbox_compact.exists_isMaxOn hbox_nonempty hcont.continuousOn
  have hcoord : ∀ i, |p i - x0 i| ≤ b i := by
    intro i
    have hi := hpbox (i := i) (by simp)
    exact abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hpint : ∀ i, |p i - x0 i| < b i := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨k, hkge⟩
    have hkeq : |p k - x0 k| = b k := le_antisymm (hcoord k) hkge
    let h : Fin n → ℝ := fun i => p i - x0 i
    have hhcoord : ∀ i, |h i| ≤ b i := fun i => hcoord i
    have hhkeq : |h k| = b k := hkeq
    have hgdiff : Differentiable ℝ (fun t : ℝ => f (x0 + t • h)) := by
      intro t
      exact (hasDerivAt_line f hf x0 h t).differentiableAt
    have hg_eq : deriv (fun t : ℝ => f (x0 + t • h)) =
        fun t : ℝ => fderiv ℝ f (x0 + t • h) h := by
      funext t
      exact (hasDerivAt_line f hf x0 h t).deriv
    have hg2diff : Differentiable ℝ (deriv (fun t : ℝ => f (x0 + t • h))) := by
      rw [hg_eq]
      intro t
      exact (hasDerivAt_line_grad f hf2 x0 h t).differentiableAt
    have htbox : ∀ t ∈ Set.Icc (0 : ℝ) 1, x0 + t • h ∈ box := by
      intro t ht
      intro i hi
      have hti : |t| ≤ 1 := by
        rw [abs_of_nonneg ht.1]
        exact ht.2
      have hmul : |t * h i| ≤ b i := by
        rw [abs_mul]
        calc |t| * |h i| ≤ 1 * b i := by
              exact mul_le_mul hti (hhcoord i) (abs_nonneg _) zero_le_one
          _ = b i := one_mul _
      have hle := abs_le.mp hmul
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      constructor <;> linarith [hle.1, hle.2]
    have hC : |deriv (fun t : ℝ => f (x0 + t • h)) 0| ≤ G := by
      rw [hg_eq]
      have h0 : x0 + (0 : ℝ) • h = x0 := by simp
      simpa [h0] using hgrad h hhcoord
    have hvne : h ≠ 0 := by
      intro hzero
      have := hhkeq
      rw [hzero] at this
      simp at this
      linarith [hb k]
    have hcval : 0 < ∑ i, c i * (h i) ^ 2 := sum_quad_pos hc hvne
    have hg2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        deriv (deriv (fun s : ℝ => f (x0 + s • h))) t ≤ -(∑ i, c i * (h i) ^ 2) := by
      intro t ht
      rw [line_second_deriv f hf hf2 x0 h t]
      have := hhess (x0 + t • h) (htbox t ht) h
      linarith
    have hdrop := one_dim_drop hgdiff hg2diff hC hg2
    have hsumge : c k * (b k) ^ 2 ≤ ∑ i, c i * (h i) ^ 2 := by
      have h1 := sum_quad_ge_single h (fun i => le_of_lt (hc i)) k
      have hsq : (h k) ^ 2 = (b k) ^ 2 := by
        have := congr_arg (fun x : ℝ => x ^ 2) hhkeq
        simpa [sq_abs] using this
      rw [← hsq]
      exact h1
    have hstrict : G < (∑ i, c i * (h i) ^ 2) / 2 := by
      have hk := hsmall k
      nlinarith [hsumge, hk]
    have hx1 : x0 + h = p := by
      funext i; simp [h]
    have hp_lt : f p < f x0 := by
      have hdrop' : f p ≤ f x0 + G - (∑ i, c i * (h i) ^ 2) / 2 := by
        simpa [hx1] using hdrop
      linarith
    have hle : f x0 ≤ f p := hpmax hx0box
    linarith
  let S : Set (Fin n → ℝ) := Set.univ.pi (fun i => Set.Ioo (x0 i - b i) (x0 i + b i))
  have hSopen : IsOpen S := by
    dsimp [S]
    exact isOpen_set_pi Set.finite_univ (fun i _ => isOpen_Ioo)
  have hpS : p ∈ S := by
    intro i hi
    have h := abs_lt.mp (hpint i)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hSsub : S ⊆ box := by
    intro y hy i hi
    have h := hy (i := i) (by simp)
    exact ⟨le_of_lt h.1, le_of_lt h.2⟩
  have hbox_nhds : box ∈ 𝓝 p := mem_of_superset (hSopen.mem_nhds hpS) hSsub
  have hlocal : IsLocalMax f p := by
    rw [IsLocalMax]
    filter_upwards [hbox_nhds] with y hy
    exact hpmax hy
  refine ⟨p, hpint, ?_⟩
  refine ⟨hf p, hlocal.fderiv_eq_zero, hf2 p, ?_⟩
  intro v hv
  have hpbox' : p ∈ box := by
    intro i hi
    have h := abs_lt.mp (hpint i)
    constructor <;> linarith [h.1, h.2]
  have := hhess p hpbox' v
  have hpos := sum_quad_pos hc hv
  linarith

end GmmUniversal
