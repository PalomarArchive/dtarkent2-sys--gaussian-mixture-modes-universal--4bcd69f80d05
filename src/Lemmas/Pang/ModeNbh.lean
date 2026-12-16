module

public import Lemmas.Defs
public import Mathlib

@[expose] public section

set_option autoImplicit false
open Set Filter
open scoped Topology

namespace GmmUniversal

lemma neg_def_bound {n : ℕ} (hn : 0 < n)
    (B : (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ))
    (hB : ∀ v : Fin n → ℝ, v ≠ 0 → (B v) v < 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Fin n → ℝ, (B v) v ≤ -c * ∑ i, (v i) ^ 2 := by
  classical
  haveI : ProperSpace (Fin n → ℝ) := FiniteDimensional.proper ℝ (Fin n → ℝ)
  let i0 : Fin n := ⟨0, hn⟩
  let v0 : Fin n → ℝ := Pi.single i0 1
  have hv0norm : ‖v0‖ = 1 := by
    simp [v0, Pi.norm_single]
  have hS_nonempty : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty := by
    refine ⟨v0, ?_⟩
    simp [hv0norm]
  have hS_compact : IsCompact (Metric.sphere (0 : Fin n → ℝ) 1) :=
    isCompact_sphere 0 1
  have hq_cont : Continuous (fun v : Fin n → ℝ => (B v) v) := by
    have h1 : Continuous (fun v : Fin n → ℝ => B v) := B.continuous
    exact h1.clm_apply continuous_id
  obtain ⟨vmax, hvmaxS, hvmax⟩ := hS_compact.exists_isMaxOn hS_nonempty hq_cont.continuousOn
  have hvmax_ne : vmax ≠ 0 := by
    intro hzero
    have hnorm : ‖vmax‖ = 1 := by
      simpa [Metric.mem_sphere] using hvmaxS
    rw [hzero] at hnorm
    simp at hnorm
  have hqmax_neg : (B vmax) vmax < 0 := hB vmax hvmax_ne
  let lam : ℝ := -((B vmax) vmax)
  have hlam : 0 < lam := by dsimp [lam]; linarith
  let c : ℝ := lam / (n : ℝ)
  have hc : 0 < c := by positivity
  refine ⟨c, hc, ?_⟩
  intro v
  by_cases hv : v = 0
  · rw [hv]
    simp
  · have hnormpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let w : Fin n → ℝ := (‖v‖)⁻¹ • v
    have hwS : w ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
      simp [w, norm_smul, hnormpos.ne']
    have hwle : (B w) w ≤ (B vmax) vmax := hvmax hwS
    have hscale : (B v) v = (‖v‖ ^ 2) * ((B w) w) := by
      simp only [w, map_smul, smul_apply, smul_eq_mul]
      field_simp [hnormpos.ne']
    have hqle : (B v) v ≤ (‖v‖ ^ 2) * (-lam) := by
      rw [hscale]
      have hw' : (B w) w ≤ -lam := by dsimp [lam]; linarith
      have hsq_nonneg : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hw' hsq_nonneg]
    have hcoord : ∀ i : Fin n, (v i) ^ 2 ≤ ‖v‖ ^ 2 := by
      intro i
      have hi : ‖v i‖ ≤ ‖v‖ := norm_le_pi_norm v i
      have hiabs : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using hi
      have hsq : |v i| ^ 2 ≤ ‖v‖ ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hiabs 2
      simpa [sq_abs] using hsq
    have hsumle : (∑ i, (v i) ^ 2) ≤ (n : ℝ) * ‖v‖ ^ 2 := by
      calc (∑ i, (v i) ^ 2) ≤ ∑ _i : Fin n, ‖v‖ ^ 2 := by
            exact Finset.sum_le_sum (fun i _ => hcoord i)
        _ = (n : ℝ) * ‖v‖ ^ 2 := by simp
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hstep : (‖v‖ ^ 2) * (-lam) ≤ -c * ∑ i, (v i) ^ 2 := by
      have hcsum : c * ∑ i, (v i) ^ 2 ≤ lam * ‖v‖ ^ 2 := by
        dsimp [c]
        have h1 : (lam / (n : ℝ)) * ∑ i, (v i) ^ 2 ≤
            (lam / (n : ℝ)) * ((n : ℝ) * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsumle (by positivity)
        have h2 : (lam / (n : ℝ)) * ((n : ℝ) * ‖v‖ ^ 2) = lam * ‖v‖ ^ 2 := by
          field_simp [hnpos.ne']
        linarith
      nlinarith [hcsum]
    linarith

lemma pi_single_sum {n : ℕ} (v : Fin n → ℝ) :
    v = ∑ i, v i • (Pi.single i (1 : ℝ)) := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

lemma clm_expand {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (C : (Fin n → ℝ) →L[ℝ] F) (v : Fin n → ℝ) :
    C v = ∑ i, v i • C (Pi.single i (1 : ℝ)) := by
  conv_lhs => rw [pi_single_sum v]
  simp [map_sum, map_smul]

lemma clm_expand_real {n : ℕ} (B : (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ) :
    B v = ∑ i, v i * B (Pi.single i (1 : ℝ)) := by
  rw [clm_expand B v]
  simp [smul_eq_mul]

lemma bilinear_expand {n : ℕ}
    (B : (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ)) (v : Fin n → ℝ) :
    (B v) v = ∑ i, ∑ j, v i * v j * ((B (Pi.single i 1)) (Pi.single j 1)) := by
  classical
  have h1 : B v = ∑ i, v i • B (Pi.single i 1) := clm_expand B v
  calc (B v) v = (∑ i, v i • B (Pi.single i 1)) v := by rw [h1]
    _ = ∑ i, v i * ((B (Pi.single i 1)) v) := by
        simp [smul_apply, smul_eq_mul]
    _ = ∑ i, v i * (∑ j, v j * ((B (Pi.single i 1)) (Pi.single j 1))) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [clm_expand_real]
    _ = ∑ i, ∑ j, v i * v j * ((B (Pi.single i 1)) (Pi.single j 1)) := by
        simp [Finset.mul_sum, mul_assoc]

lemma sum_abs_mul_le {n : ℕ} (v : Fin n → ℝ) :
    (∑ i, ∑ j, |v i| * |v j|) ≤ (n : ℝ) * ∑ i, (v i) ^ 2 := by
  have hpoint : ∀ i j : Fin n, |v i| * |v j| ≤ ((v i) ^ 2 + (v j) ^ 2) / 2 := by
    intro i j
    have hsq : 0 ≤ (|v i| - |v j|) ^ 2 := sq_nonneg _
    have hi : |v i| ^ 2 = (v i) ^ 2 := sq_abs _
    have hj : |v j| ^ 2 = (v j) ^ 2 := sq_abs _
    nlinarith [hsq]
  have hinner : ∀ i : Fin n,
      (∑ j : Fin n, ((v i) ^ 2 + (v j) ^ 2) / 2) =
        (n : ℝ) * ((v i) ^ 2 / 2) + (∑ j : Fin n, (v j) ^ 2) / 2 := by
    intro i
    calc (∑ j : Fin n, ((v i) ^ 2 + (v j) ^ 2) / 2)
        = ∑ j : Fin n, ((v i) ^ 2 / 2 + (v j) ^ 2 / 2) := by
          refine Finset.sum_congr rfl ?_
          intro j hj; ring
      _ = ∑ j : Fin n, (v i) ^ 2 / 2 + ∑ j : Fin n, (v j) ^ 2 / 2 := by
          rw [Finset.sum_add_distrib]
      _ = (n : ℝ) * ((v i) ^ 2 / 2) + (∑ j : Fin n, (v j) ^ 2) / 2 := by
          congr 1
          · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          · rw [Finset.sum_div]
  have hsum_pair :
      (∑ i : Fin n, ∑ j : Fin n, ((v i) ^ 2 + (v j) ^ 2) / 2) =
        (n : ℝ) * ∑ i : Fin n, (v i) ^ 2 := by
    calc (∑ i : Fin n, ∑ j : Fin n, ((v i) ^ 2 + (v j) ^ 2) / 2)
        = ∑ i : Fin n, ((n : ℝ) * ((v i) ^ 2 / 2) +
            (∑ j : Fin n, (v j) ^ 2) / 2) := by
          exact Finset.sum_congr rfl (fun i _ => hinner i)
      _ = (∑ i : Fin n, (n : ℝ) * ((v i) ^ 2 / 2)) +
          (∑ i : Fin n, (∑ j : Fin n, (v j) ^ 2) / 2) := by
          rw [Finset.sum_add_distrib]
      _ = (n : ℝ) * (∑ i : Fin n, (v i) ^ 2 / 2) +
          (n : ℝ) * ((∑ j : Fin n, (v j) ^ 2) / 2) := by
          congr 1
          · rw [Finset.mul_sum]
          · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (n : ℝ) * ∑ i : Fin n, (v i) ^ 2 := by
          have hh : (∑ i : Fin n, (v i) ^ 2 / 2) = (∑ i, (v i) ^ 2) / 2 := by
            rw [Finset.sum_div]
          rw [hh]
          ring
  calc (∑ i : Fin n, ∑ j : Fin n, |v i| * |v j|)
      ≤ ∑ i : Fin n, ∑ j : Fin n, ((v i) ^ 2 + (v j) ^ 2) / 2 := by
        refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpoint i j))
    _ = (n : ℝ) * ∑ i : Fin n, (v i) ^ 2 := hsum_pair

lemma bilinear_diff_bound {n : ℕ}
    (B1 B0 : (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ))
    (v : Fin n → ℝ) {eta : ℝ} (heta : 0 ≤ eta)
    (hη : ∀ i j : Fin n,
      |(B1 (Pi.single i 1)) (Pi.single j 1) -
        (B0 (Pi.single i 1)) (Pi.single j 1)| ≤ eta) :
    |(B1 v) v - (B0 v) v| ≤ eta * ((n : ℝ) * ∑ i, (v i) ^ 2) := by
  classical
  have hex1 := bilinear_expand B1 v
  have hex0 := bilinear_expand B0 v
  have hdiff_eq :
      (B1 v) v - (B0 v) v =
      ∑ i, ∑ j, v i * v j * (
        (B1 (Pi.single i 1)) (Pi.single j 1) -
        (B0 (Pi.single i 1)) (Pi.single j 1)) := by
    rw [hex1, hex0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro j hj
    ring
  rw [hdiff_eq]
  calc |∑ i, ∑ j, v i * v j * (
          (B1 (Pi.single i 1)) (Pi.single j 1) -
          (B0 (Pi.single i 1)) (Pi.single j 1))|
      ≤ ∑ i, |∑ j, v i * v j * (
          (B1 (Pi.single i 1)) (Pi.single j 1) -
          (B0 (Pi.single i 1)) (Pi.single j 1))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |v i * v j * (
          (B1 (Pi.single i 1)) (Pi.single j 1) -
          (B0 (Pi.single i 1)) (Pi.single j 1))| :=
        Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, |v i| * |v j| * eta := by
        refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hη i j)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = eta * ∑ i, ∑ j, |v i| * |v j| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j hj
        ring
    _ ≤ eta * ((n : ℝ) * ∑ i, (v i) ^ 2) := by
        exact mul_le_mul_of_nonneg_left (sum_abs_mul_le v) heta

lemma norm_sq_le_sum_sq {n : ℕ} (v : Fin n → ℝ) :
    ‖v‖ ^ 2 ≤ ∑ i, (v i) ^ 2 := by
  classical
  by_cases hn : n = 0
  · subst hn
    have : v = 0 := by funext i; exact i.elim0
    simp [this]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hnpos⟩, Finset.mem_univ _⟩
    obtain ⟨i0, hi0mem, hi0max⟩ :=
      Finset.exists_max_image Finset.univ (fun i => |v i|) hne
    have hmax_le_norm : |v i0| ≤ ‖v‖ := by
      have hi : ‖v i0‖ ≤ ‖v‖ := norm_le_pi_norm v i0
      simpa [Real.norm_eq_abs] using hi
    have hnorm_le : ‖v‖ ≤ |v i0| := by
      have h1 := (pi_norm_le_iff_of_nonneg (G := fun _ : Fin n => ℝ) (x := v)
        (r := |v i0|) (abs_nonneg _)).2
      apply h1
      intro i
      have hle : |v i| ≤ |v i0| := hi0max i (Finset.mem_univ i)
      simpa [Real.norm_eq_abs] using hle
    have heq : ‖v‖ = |v i0| := le_antisymm hnorm_le hmax_le_norm
    have hterm : |v i0| ^ 2 ≤ ∑ i, (v i) ^ 2 := by
      have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (v i) ^ 2 :=
        fun i _ => sq_nonneg _
      have := Finset.single_le_sum hnonneg (Finset.mem_univ i0)
      simpa [sq_abs] using this
    simpa [heq] using hterm

lemma nondeg_hessian_nbh {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x0 : Fin n → ℝ}
    (h : IsNondegMode f x0)
    (hcont : Continuous (fun x : Fin n → ℝ => fderiv ℝ (fderiv ℝ f) x)) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ x : Fin n → ℝ, (∀ i, |x i - x0 i| < δ) →
        ∀ v : Fin n → ℝ,
          (fderiv ℝ (fderiv ℝ f) x v) v ≤ -c * ∑ i, (v i) ^ 2 := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨1, by norm_num, 1, by norm_num, ?_⟩
    intro x hx v
    have hv : v = 0 := by
      funext i
      exact i.elim0
    have hL0 : (fderiv ℝ (fderiv ℝ f) x) v = 0 := by
      rw [hv]
      exact map_zero _
    have hL00 : ((fderiv ℝ (fderiv ℝ f) x) v) v = 0 := by
      rw [hL0]
      simp
    rw [hL00]
    norm_num
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    rcases h with ⟨hd, hzero, hd2, hneg⟩
    let B0 : (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ) :=
      fderiv ℝ (fderiv ℝ f) x0
    have hB0 : ∀ v : Fin n → ℝ, v ≠ 0 → (B0 v) v < 0 := by
      intro v hv
      exact hneg v hv
    obtain ⟨c0, hc0, hbound0⟩ := neg_def_bound hn B0 hB0
    let H : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ) :=
      fun x => fderiv ℝ (fderiv ℝ f) x
    let eta : ℝ := c0 / (4 * (n : ℝ))
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have heta : 0 < eta := by
      dsimp [eta]
      positivity
    have hq_cont : ∀ i j : Fin n,
        Continuous (fun x : Fin n → ℝ => (H x (Pi.single i 1)) (Pi.single j 1)) := by
      intro i j
      have h1 : Continuous H := hcont
      have h2 : Continuous (fun x : Fin n → ℝ => H x (Pi.single i 1)) :=
        h1.clm_apply continuous_const
      have h3 : Continuous (fun x : Fin n → ℝ => (H x (Pi.single i 1)) (Pi.single j 1)) :=
        h2.clm_apply continuous_const
      exact h3
    have hev_each : ∀ p : Fin n × Fin n,
        ∀ᶠ x in 𝓝 x0, |(H x (Pi.single p.1 1)) (Pi.single p.2 1) -
          (H x0 (Pi.single p.1 1)) (Pi.single p.2 1)| ≤ eta := by
      intro p
      have hc : ContinuousAt (fun x : Fin n → ℝ =>
          (H x (Pi.single p.1 1)) (Pi.single p.2 1)) x0 :=
        (hq_cont p.1 p.2).continuousAt
      have hsub : ContinuousAt (fun x : Fin n → ℝ =>
          (H x (Pi.single p.1 1)) (Pi.single p.2 1) -
            (H x0 (Pi.single p.1 1)) (Pi.single p.2 1)) x0 := by
        have hsub0 := hc.sub (continuousAt_const (x := x0)
          (y := (H x0 (Pi.single p.1 1)) (Pi.single p.2 1)))
        convert hsub0 using 1
      have hnorm_ct : ContinuousAt (fun x : Fin n → ℝ =>
          |(H x (Pi.single p.1 1)) (Pi.single p.2 1) -
            (H x0 (Pi.single p.1 1)) (Pi.single p.2 1)|) x0 := hsub.abs
      rw [Metric.continuousAt_iff] at hnorm_ct
      obtain ⟨del, hdelpos, hdel⟩ := hnorm_ct eta heta
      filter_upwards [Metric.ball_mem_nhds x0 hdelpos] with x hx
      have hdist : dist x x0 < del := by simpa [Metric.mem_ball] using hx
      have hval := hdel hdist
      have hzero : |(H x0 (Pi.single p.1 1)) (Pi.single p.2 1) -
            (H x0 (Pi.single p.1 1)) (Pi.single p.2 1)| = 0 := by simp
      have hval' : |(H x (Pi.single p.1 1)) (Pi.single p.2 1) -
            (H x0 (Pi.single p.1 1)) (Pi.single p.2 1)| < eta := by
        simpa [Real.dist_eq, hzero, abs_abs, sub_zero] using hval
      exact le_of_lt hval'
    have hev_all : ∀ᶠ x in 𝓝 x0, ∀ p : Fin n × Fin n,
        |(H x (Pi.single p.1 1)) (Pi.single p.2 1) -
          (H x0 (Pi.single p.1 1)) (Pi.single p.2 1)| ≤ eta := by
      rw [Filter.eventually_all]
      exact hev_each
    have hset_mem : {x : Fin n → ℝ | ∀ p : Fin n × Fin n,
        |(H x (Pi.single p.1 1)) (Pi.single p.2 1) -
          (H x0 (Pi.single p.1 1)) (Pi.single p.2 1)| ≤ eta} ∈ 𝓝 x0 :=
      Filter.eventually_iff.mp hev_all
    rw [Metric.mem_nhds_iff] at hset_mem
    obtain ⟨rho, hrho_pos, hrho⟩ := hset_mem
    refine ⟨c0 / 2, by linarith, rho / 2, by linarith, ?_⟩
    intro x hx v
    have hnorm_le : ‖x - x0‖ ≤ rho / 2 := by
      have h1 := (pi_norm_le_iff_of_nonneg (G := fun _ : Fin n => ℝ)
        (x := x - x0) (r := rho / 2) (by linarith)).2
      apply h1
      intro i
      have hi := hx i
      have hle : |x i - x0 i| ≤ rho / 2 := le_of_lt hi
      simpa [Real.norm_eq_abs, Pi.sub_apply] using hle
    have hdist_lt : dist x x0 < rho := by
      have h1 : dist x x0 ≤ rho / 2 := by
        rw [dist_eq_norm]
        exact hnorm_le
      linarith
    have hxball : x ∈ Metric.ball x0 rho := by
      simpa [Metric.mem_ball] using hdist_lt
    have hcomp := hrho hxball
    have hdiff_bound :
        |((fderiv ℝ (fderiv ℝ f) x) v) v -
          ((fderiv ℝ (fderiv ℝ f) x0) v) v| ≤
          eta * ((n : ℝ) * ∑ i, (v i) ^ 2) :=
      bilinear_diff_bound (fderiv ℝ (fderiv ℝ f) x) B0 v (le_of_lt heta)
        (fun i j => by simpa [H, B0] using hcomp (i, j))
    have heta_n : eta * (n : ℝ) = c0 / 4 := by
      dsimp [eta]
      field_simp [hnpos.ne']
    have hdiff_le :
        ((fderiv ℝ (fderiv ℝ f) x) v) v -
          ((fderiv ℝ (fderiv ℝ f) x0) v) v ≤
          (c0 / 2) * ∑ i, (v i) ^ 2 := by
      have h1 : eta * ((n : ℝ) * ∑ i, (v i) ^ 2) =
          (eta * (n : ℝ)) * ∑ i, (v i) ^ 2 := by ring
      have h2 : eta * ((n : ℝ) * ∑ i, (v i) ^ 2) =
          (c0 / 4) * ∑ i, (v i) ^ 2 := by rw [h1, heta_n]
      have h3 := (abs_le.mp hdiff_bound).2
      have hsum_nonneg : 0 ≤ ∑ i, (v i) ^ 2 :=
        Finset.sum_nonneg (fun i _ => sq_nonneg _)
      nlinarith
    have hbase := hbound0 v
    have hsum_nonneg : 0 ≤ ∑ i, (v i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have : ((fderiv ℝ (fderiv ℝ f) x) v) v =
        ((fderiv ℝ (fderiv ℝ f) x0) v) v +
          (((fderiv ℝ (fderiv ℝ f) x) v) v -
            ((fderiv ℝ (fderiv ℝ f) x0) v) v) := by ring
    rw [this]
    linarith

end GmmUniversal
