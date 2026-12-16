module

public import Lemmas.Planar.TgAltBad
public import Lemmas.Analysis.ModePersist
public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000
open Filter
open scoped Topology

namespace GmmUniversal

lemma fan_uniform_zero_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℝ → Vec 2 → E) (hG : Continuous (fun z : ℝ × Vec 2 => G z.1 z.2))
    (δ0 : ℝ) (x0 : Vec 2) (R : ℝ)
    (h0 : ∀ x : Vec 2, dist x x0 ≤ R → G δ0 x = 0) :
    ∀ η > 0, ∀ᶠ δ in nhds δ0, ∀ x : Vec 2, dist x x0 ≤ R → ‖G δ x‖ ≤ η := by
  intro η hη
  let Kset : Set (ℝ × Vec 2) := Metric.closedBall δ0 1 ×ˢ Metric.closedBall x0 R
  have hKcompact : IsCompact Kset :=
    (isCompact_closedBall δ0 1).prod (isCompact_closedBall x0 R)
  have huc : UniformContinuousOn (fun z : ℝ × Vec 2 => G z.1 z.2) Kset :=
    hKcompact.uniformContinuousOn_of_continuous hG.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨ε, hεpos, hε⟩ := huc η hη
  let δ' : ℝ := min ε 1
  have hδ'pos : 0 < δ' := lt_min hεpos one_pos
  have hball : Metric.ball δ0 δ' ∈ nhds δ0 := Metric.ball_mem_nhds δ0 hδ'pos
  filter_upwards [hball] with δ hδmem
  intro x hx
  have hδdist : dist δ δ0 < δ' := hδmem
  have hδ1 : dist δ δ0 ≤ 1 := le_of_lt (lt_of_lt_of_le hδdist (min_le_right ε 1))
  have hδε : dist δ δ0 < ε := lt_of_lt_of_le hδdist (min_le_left ε 1)
  have hxball : x ∈ Metric.closedBall x0 R := hx
  have hz1 : (δ, x) ∈ Kset := ⟨hδ1, hxball⟩
  have hz0 : (δ0, x) ∈ Kset := ⟨by simp, hxball⟩
  have hpair : dist (δ, x) (δ0, x) < ε := by
    have : dist (δ, x) (δ0, x) = dist δ δ0 := by simp [Prod.dist_eq]
    rwa [this]
  have hclose : dist (G δ x) (G δ0 x) < η := by
    simpa using hε (δ, x) hz1 (δ0, x) hz0 hpair
  rw [dist_eq_norm, h0 x hx, sub_zero] at hclose
  exact le_of_lt hclose

lemma fanSum_uniform_fderiv_at (K k : ℕ) (δ0 : ℝ) (x0 : Vec 2) (R : ℝ) :
    ∀ η > 0, ∀ᶠ δ in nhds δ0, ∀ x : Vec 2, dist x x0 ≤ R →
      ‖fderiv ℝ (fanSum K δ k) x - fderiv ℝ (fanSum K δ0 k) x‖ ≤ η := by
  intro η hη
  let G1 : (Fin 3 × ℤ) → ℝ → Vec 2 → (Vec 2 →L[ℝ] ℝ) :=
    fun p δ x => fderiv ℝ (fanExp K δ p.1 p.2) x - fderiv ℝ (fanExp K δ0 p.1 p.2) x
  have hG1 : ∀ p : Fin 3 × ℤ, Continuous (fun z : ℝ × Vec 2 => G1 p z.1 z.2) := by
    intro p
    have h1 : Continuous (fun z : ℝ × Vec 2 => fderiv ℝ (fanExp K z.1 p.1 p.2) z.2) :=
      continuous_fderiv_fanExp K p.1 p.2
    have hg : Continuous (fun z : ℝ × Vec 2 => (δ0, z.2)) :=
      Continuous.prodMk (continuous_const) continuous_snd
    have h2 : Continuous (fun z : ℝ × Vec 2 => fderiv ℝ (fanExp K δ0 p.1 p.2) z.2) := by
      have h := h1.comp hg
      simpa [Function.comp_def] using h
    exact h1.sub h2
  have hG10 : ∀ p x, dist x x0 ≤ R → G1 p δ0 x = 0 := by
    intro p x hx
    simp [G1]
  have hper : ∀ (p : Fin 3 × ℤ), ∀ ε : ℝ, 0 < ε → ∀ᶠ δ in nhds δ0,
      ∀ x : Vec 2, dist x x0 ≤ R → ‖G1 p δ x‖ ≤ ε := by
    intro p ε hε
    exact fan_uniform_zero_at (fun δ x => G1 p δ x) (hG1 p) δ0 x0 R (hG10 p) ε hε
  let ε : ℝ := η / ((pref k).card + 1)
  have hεpos : 0 < ε := by
    apply div_pos hη
    have : (0 : ℝ) ≤ (pref k).card := Nat.cast_nonneg _
    linarith
  have hev : ∀ᶠ δ in nhds δ0, ∀ p ∈ pref k, ∀ x : Vec 2, dist x x0 ≤ R →
      ‖G1 p δ x‖ ≤ ε := by
    rw [eventually_all_finset]
    intro p hp
    exact hper p ε hεpos
  filter_upwards [hev] with δ hδ
  intro x hx
  have hdiff : fderiv ℝ (fanSum K δ k) x - fderiv ℝ (fanSum K δ0 k) x =
      ∑ p ∈ pref k, G1 p δ x := by
    rw [fanSum_fderiv K δ k x, fanSum_fderiv K δ0 k x, Finset.sum_sub_distrib]
  rw [hdiff]
  calc ‖∑ p ∈ pref k, G1 p δ x‖
      ≤ ∑ p ∈ pref k, ‖G1 p δ x‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ pref k, ε := Finset.sum_le_sum (fun p hp => hδ p hp x hx)
    _ = ((pref k).card : ℝ) * ε := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ η := by
        have hcard : (0 : ℝ) ≤ (pref k).card := Nat.cast_nonneg _
        have hpos : (0 : ℝ) < (pref k).card + 1 := by linarith
        calc ((pref k).card : ℝ) * ε
            = η * (((pref k).card : ℝ) / ((pref k).card + 1)) := by
              dsimp [ε]
              field_simp
          _ ≤ η * 1 := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hη)
              rw [div_le_one hpos]
              linarith
          _ = η := by ring

lemma fanSum_uniform_hessian_at (K k : ℕ) (δ0 : ℝ) (x0 : Vec 2) (R : ℝ) :
    ∀ η > 0, ∀ᶠ δ in nhds δ0, ∀ x : Vec 2, dist x x0 ≤ R →
      ‖fderiv ℝ (fderiv ℝ (fanSum K δ k)) x -
        fderiv ℝ (fderiv ℝ (fanSum K δ0 k)) x‖ ≤ η := by
  intro η hη
  let G2 : (Fin 3 × ℤ) → Fin 2 → ℝ → Vec 2 → (Vec 2 →L[ℝ] ℝ) :=
    fun p a δ x => (fderiv ℝ (fderiv ℝ (fanExp K δ p.1 p.2)) x) (Pi.single a (1 : ℝ)) -
      (fderiv ℝ (fderiv ℝ (fanExp K δ0 p.1 p.2)) x) (Pi.single a (1 : ℝ))
  have hG2 : ∀ p a, Continuous (fun z : ℝ × Vec 2 => G2 p a z.1 z.2) := by
    intro p a
    have h1 : Continuous (fun z : ℝ × Vec 2 =>
        (fderiv ℝ (fderiv ℝ (fanExp K z.1 p.1 p.2)) z.2) (Pi.single a (1 : ℝ))) :=
      continuous_hessian_fanExp_apply K p.1 p.2 a
    have hg : Continuous (fun z : ℝ × Vec 2 => (δ0, z.2)) :=
      Continuous.prodMk continuous_const continuous_snd
    have h2 : Continuous (fun z : ℝ × Vec 2 =>
        (fderiv ℝ (fderiv ℝ (fanExp K δ0 p.1 p.2)) z.2) (Pi.single a (1 : ℝ))) := by
      have h := h1.comp hg
      simpa [Function.comp_def] using h
    exact h1.sub h2
  have hG20 : ∀ p a x, dist x x0 ≤ R → G2 p a δ0 x = 0 := by
    intro p a x hx
    simp [G2]
  have hper : ∀ (p : Fin 3 × ℤ) (a : Fin 2), ∀ ε : ℝ, 0 < ε → ∀ᶠ δ in nhds δ0,
      ∀ x : Vec 2, dist x x0 ≤ R → ‖G2 p a δ x‖ ≤ ε := by
    intro p a ε hε
    exact fan_uniform_zero_at (fun δ x => G2 p a δ x) (hG2 p a) δ0 x0 R (hG20 p a) ε hε
  let ε : ℝ := η / (2 * ((pref k).card + 1))
  have hεpos : 0 < ε := by
    apply div_pos hη
    have hcard : (0 : ℝ) ≤ (pref k).card := Nat.cast_nonneg _
    linarith
  have hev : ∀ᶠ δ in nhds δ0, ∀ p ∈ pref k, ∀ a : Fin 2,
      ∀ x : Vec 2, dist x x0 ≤ R → ‖G2 p a δ x‖ ≤ ε := by
    rw [eventually_all_finset]
    intro p hp
    have he0 : ∀ᶠ δ in nhds δ0, ∀ x : Vec 2, dist x x0 ≤ R →
        ‖G2 p (0 : Fin 2) δ x‖ ≤ ε := hper p (0 : Fin 2) ε hεpos
    have he1 : ∀ᶠ δ in nhds δ0, ∀ x : Vec 2, dist x x0 ≤ R →
        ‖G2 p (1 : Fin 2) δ x‖ ≤ ε := hper p (1 : Fin 2) ε hεpos
    filter_upwards [he0, he1] with δ hδ0 hδ1
    intro a x hx
    fin_cases a
    · exact hδ0 x hx
    · exact hδ1 x hx
  filter_upwards [hev] with δ hδ
  intro x hx
  have hdiff : fderiv ℝ (fderiv ℝ (fanSum K δ k)) x -
        fderiv ℝ (fderiv ℝ (fanSum K δ0 k)) x =
      ∑ p ∈ pref k, (fderiv ℝ (fderiv ℝ (fanExp K δ p.1 p.2)) x -
        fderiv ℝ (fderiv ℝ (fanExp K δ0 p.1 p.2)) x) := by
    rw [fanSum_hessian K δ k x, fanSum_hessian K δ0 k x]
    exact (Finset.sum_sub_distrib (s := pref k)
      (f := fun p : Fin 3 × ℤ => fderiv ℝ (fderiv ℝ (fanExp K δ p.1 p.2)) x)
      (g := fun p : Fin 3 × ℤ => fderiv ℝ (fderiv ℝ (fanExp K δ0 p.1 p.2)) x)).symm
  rw [hdiff]
  calc ‖∑ p ∈ pref k, (fderiv ℝ (fderiv ℝ (fanExp K δ p.1 p.2)) x -
        fderiv ℝ (fderiv ℝ (fanExp K δ0 p.1 p.2)) x)‖
      ≤ ∑ p ∈ pref k, ‖fderiv ℝ (fderiv ℝ (fanExp K δ p.1 p.2)) x -
          fderiv ℝ (fderiv ℝ (fanExp K δ0 p.1 p.2)) x‖ :=
        norm_sum_le (pref k) (fun p : Fin 3 × ℤ =>
          fderiv ℝ (fderiv ℝ (fanExp K δ p.1 p.2)) x -
            fderiv ℝ (fderiv ℝ (fanExp K δ0 p.1 p.2)) x)
    _ ≤ ∑ p ∈ pref k, (2 * ε) := by
        apply Finset.sum_le_sum
        intro p hp
        let Hp : Vec 2 →L[ℝ] (Vec 2 →L[ℝ] ℝ) :=
          fderiv ℝ (fderiv ℝ (fanExp K δ p.1 p.2)) x -
            fderiv ℝ (fderiv ℝ (fanExp K δ0 p.1 p.2)) x
        have hb := hessian_norm_le_basis Hp
        have h0 : ‖Hp (Pi.single (0 : Fin 2) (1 : ℝ))‖ ≤ ε := by
          have h := hδ p hp (0 : Fin 2) x hx
          have heq : G2 p (0 : Fin 2) δ x = Hp (Pi.single (0 : Fin 2) (1 : ℝ)) := by
            simp [G2, Hp]
          rwa [← heq]
        have h1 : ‖Hp (Pi.single (1 : Fin 2) (1 : ℝ))‖ ≤ ε := by
          have h := hδ p hp (1 : Fin 2) x hx
          have heq : G2 p (1 : Fin 2) δ x = Hp (Pi.single (1 : Fin 2) (1 : ℝ)) := by
            simp [G2, Hp]
          rwa [← heq]
        linarith
    _ = ((pref k).card : ℝ) * (2 * ε) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ η := by
        have hcard : (0 : ℝ) ≤ (pref k).card := Nat.cast_nonneg _
        have hpos : (0 : ℝ) < (pref k).card + 1 := by linarith
        calc ((pref k).card : ℝ) * (2 * ε)
            = η * (((pref k).card : ℝ) / ((pref k).card + 1)) := by
              dsimp [ε]
              field_simp
          _ ≤ η * 1 := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hη)
              rw [div_le_one hpos]
              linarith
          _ = η := by ring

lemma fanSum_param_persist (K k : ℕ) (δ : ℝ) (x0 : Vec 2) (R : ℝ) (hR : 0 < R)
    (h0 : IsNondegMode (fanSum K δ k) x0) :
    ∀ r > 0, ∀ᶠ δ' in nhds δ, ∃ p : Vec 2,
      IsNondegMode (fanSum K δ' k) p ∧ dist p x0 < r := by
  apply mode_persists_of_c2_uniform (l := nhds δ) (f := fun δ' => fanSum K δ' k)
    (f0 := fanSum K δ k) (x0 := x0) (R := R) hR
  · exact fanSum_contDiff K δ k
  · intro δ'
    exact fanSum_contDiff K δ' k
  · exact h0
  · exact fanSum_uniform_fderiv_at K k δ x0 R
  · exact fanSum_uniform_hessian_at K k δ x0 R

end GmmUniversal
