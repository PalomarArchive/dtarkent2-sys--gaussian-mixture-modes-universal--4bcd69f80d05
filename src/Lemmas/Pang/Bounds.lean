module

public import Lemmas.Pang.Mode
public import Lemmas.Pang.Perturb
public import Mathlib

@[expose] public section

set_option autoImplicit false
open Set Filter
open scoped Topology

namespace GmmUniversal

lemma exists_box_bound_scalar {s : ℕ} (z0 : Vec s) (f : Vec s → ℝ)
    (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Vec s, (∀ j : Fin s, |z j - z0 j| ≤ 1) → |f z| ≤ C := by
  classical
  let K : Set (Vec s) := Set.univ.pi (fun j => Set.Icc (z0 j - 1) (z0 j + 1))
  have hK : IsCompact K := isCompact_univ_pi (fun j => isCompact_Icc)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro z hz
  have hzK : z ∈ K := by
    intro j hj
    constructor <;> linarith [abs_le.mp (hz j)]
  have hb := hC z hzK
  have hle : C ≤ max 0 C := le_max_right _ _
  have hb' : |f z| ≤ max 0 C := by
    simpa [Real.norm_eq_abs] using le_trans hb hle
  exact hb'

lemma sum_sq_le_norm_sq_mul {s : ℕ} (v : Vec s) :
    (∑ i : Fin s, (v i) ^ 2) ≤ (s : ℝ) * ‖v‖ ^ 2 := by
  classical
  have hcoord : ∀ i : Fin s, (v i) ^ 2 ≤ ‖v‖ ^ 2 := by
    intro i
    have hi : ‖v i‖ ≤ ‖v‖ := norm_le_pi_norm v i
    have hiabs : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using hi
    have hsq : |v i| ^ 2 ≤ ‖v‖ ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hiabs 2
    simpa [sq_abs] using hsq
  calc (∑ i : Fin s, (v i) ^ 2) ≤ ∑ _i : Fin s, ‖v‖ ^ 2 :=
        Finset.sum_le_sum (fun i hi => hcoord i)
    _ = (s : ℝ) * ‖v‖ ^ 2 := by simp

lemma abs_clm_apply_bound {s : ℕ} (B : Vec s →L[ℝ] ℝ) (v : Vec s)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ j : Fin s, |B (Pi.single j (1 : ℝ))| ≤ C) :
    |B v| ≤ C * ((s : ℝ) + 1) * ‖v‖ := by
  classical
  rw [clm_expand_real B v]
  have h1 : |∑ j : Fin s, v j * B (Pi.single j (1 : ℝ))| ≤
      ∑ j : Fin s, |v j| * C := by
    calc |∑ j : Fin s, v j * B (Pi.single j (1 : ℝ))|
        ≤ ∑ j : Fin s, |v j * B (Pi.single j (1 : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin s, |v j| * C := by
          refine Finset.sum_le_sum ?_
          intro j hj
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hC j) (abs_nonneg _)
  have h2 : (∑ j : Fin s, |v j| * C) = C * (∑ j : Fin s, |v j|) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro j hj; ring
  have h3 : (∑ j : Fin s, |v j|) ≤ (s : ℝ) * ‖v‖ := by
    have hcoord : ∀ j : Fin s, |v j| ≤ ‖v‖ := by
      intro j
      have := norm_le_pi_norm v j
      simpa [Real.norm_eq_abs] using this
    calc (∑ j : Fin s, |v j|) ≤ ∑ _j : Fin s, ‖v‖ :=
          Finset.sum_le_sum (fun j hj => hcoord j)
      _ = (s : ℝ) * ‖v‖ := by simp
  have h4 : C * (∑ j : Fin s, |v j|) ≤ C * ((s : ℝ) * ‖v‖) :=
    mul_le_mul_of_nonneg_left h3 hC0
  have h5 : C * ((s : ℝ) * ‖v‖) ≤ C * ((s : ℝ) + 1) * ‖v‖ := by
    have hspos : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
    have hnorm : 0 ≤ ‖v‖ := norm_nonneg _
    nlinarith [mul_nonneg hC0 hnorm]
  calc |∑ j : Fin s, v j * B (Pi.single j (1 : ℝ))| ≤ ∑ j : Fin s, |v j| * C := h1
    _ = C * (∑ j : Fin s, |v j|) := h2
    _ ≤ C * ((s : ℝ) * ‖v‖) := h4
    _ ≤ C * ((s : ℝ) + 1) * ‖v‖ := h5

lemma abs_bilinear_form_bound {s : ℕ}
    (B : Vec s →L[ℝ] (Vec s →L[ℝ] ℝ)) (v : Vec s)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i j : Fin s,
      |(B (Pi.single i (1 : ℝ))) (Pi.single j (1 : ℝ))| ≤ C) :
    |(B v) v| ≤ C * ((s : ℝ) + 1) ^ 2 * ‖v‖ ^ 2 := by
  classical
  let zeroB : Vec s →L[ℝ] (Vec s →L[ℝ] ℝ) := 0
  have hdiff := bilinear_diff_bound B zeroB v hC0 (fun i j => by
    have := hC i j
    simpa [zeroB] using this)
  have hbound := hdiff
  rw [show (zeroB v) v = 0 by simp [zeroB]] at hbound
  have hlin : |(B v) v - 0| = |(B v) v| := by rw [sub_zero]
  rw [hlin] at hbound
  have hsum : (∑ i : Fin s, (v i) ^ 2) ≤ (s : ℝ) * ‖v‖ ^ 2 := sum_sq_le_norm_sq_mul v
  have hstep : C * ((s : ℝ) * ∑ i : Fin s, (v i) ^ 2) ≤
      C * ((s : ℝ) * ((s : ℝ) * ‖v‖ ^ 2)) := by
    apply mul_le_mul_of_nonneg_left _ hC0
    exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
  have hcalc : C * ((s : ℝ) * ((s : ℝ) * ‖v‖ ^ 2)) ≤
      C * ((s : ℝ) + 1) ^ 2 * ‖v‖ ^ 2 := by
    have hs0 : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
    have hnorm2 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
    have hsq : (s : ℝ) ^ 2 ≤ ((s : ℝ) + 1) ^ 2 := by nlinarith
    have h1 : C * ((s : ℝ) * ((s : ℝ) * ‖v‖ ^ 2)) =
        C * ((s : ℝ) ^ 2) * ‖v‖ ^ 2 := by ring
    have h2 : C * ((s : ℝ) + 1) ^ 2 * ‖v‖ ^ 2 =
        C * (((s : ℝ) + 1) ^ 2) * ‖v‖ ^ 2 := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq hC0) hnorm2
  linarith

lemma exists_gaussian_box_bound {s : ℕ} (g : ℕ → GaussianTerm s) (k : ℕ)
    (z0 : Vec s) :
    ∃ B : ℝ, 0 < B ∧ ∀ i < k, ∀ z : Vec s,
      (∀ j : Fin s, |z j - z0 j| ≤ 1) →
      |(g i).eval z| ≤ B ∧
      (∀ v : Vec s,
        |fderiv ℝ (fun w : Vec s => (g i).eval w) z v| ≤ B * ‖v‖) ∧
      (∀ v : Vec s,
        |(fderiv ℝ (fderiv ℝ (fun w : Vec s => (g i).eval w)) z v) v| ≤ B * ‖v‖ ^ 2) := by
  classical
  let b : ℕ → Vec s → ℝ := fun i w => (g i).eval w
  have hbox_bound_i : ∀ i : ℕ, ∃ Bi : ℝ, 0 < Bi ∧ ∀ z : Vec s,
      (∀ j : Fin s, |z j - z0 j| ≤ 1) →
      |b i z| ≤ Bi ∧
      (∀ v : Vec s, |fderiv ℝ (b i) z v| ≤ Bi * ‖v‖) ∧
      (∀ v : Vec s, |(fderiv ℝ (fderiv ℝ (b i)) z v) v| ≤ Bi * ‖v‖ ^ 2) := by
    intro i
    have hb3 : ContDiff ℝ 3 (b i) := g_eval_contDiff3 (g i)
    have hb_cont : Continuous (b i) := hb3.continuous
    obtain ⟨C0, hC0nonneg, hC0⟩ := exists_box_bound_scalar z0 (b i) hb_cont
    have hcont1 : ∀ j : Fin s,
        Continuous (fun z : Vec s => (fderiv ℝ (b i) z) (Pi.single j (1 : ℝ))) := by
      intro j
      have hfd : ContDiff ℝ 2 (fderiv ℝ (b i)) := hb3.fderiv_right (m := 2) (by norm_num)
      have hc : ContDiff ℝ 2 (fun z : Vec s =>
          (fderiv ℝ (b i) z) (Pi.single j (1 : ℝ))) :=
        ContDiff.clm_apply hfd contDiff_const
      exact hc.continuous
    let C1 : Fin s → ℝ :=
      fun j => Classical.choose (exists_box_bound_scalar z0
        (fun z : Vec s => (fderiv ℝ (b i) z) (Pi.single j (1 : ℝ))) (hcont1 j))
    have hC1spec : ∀ j : Fin s, 0 ≤ C1 j ∧ ∀ z : Vec s,
        (∀ l : Fin s, |z l - z0 l| ≤ 1) →
        |(fderiv ℝ (b i) z) (Pi.single j (1 : ℝ))| ≤ C1 j :=
      fun j => Classical.choose_spec (exists_box_bound_scalar z0
        (fun z : Vec s => (fderiv ℝ (b i) z) (Pi.single j (1 : ℝ))) (hcont1 j))
    have hcont2 : ∀ k' j : Fin s,
        Continuous (fun z : Vec s =>
          ((fderiv ℝ (fderiv ℝ (b i)) z) (Pi.single k' (1 : ℝ)))
            (Pi.single j (1 : ℝ))) := by
      intro k' j
      have hfd : ContDiff ℝ 2 (fderiv ℝ (b i)) := hb3.fderiv_right (m := 2) (by norm_num)
      have hfd2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (b i))) :=
        hfd.fderiv_right (m := 1) (by norm_num)
      have hc1 : ContDiff ℝ 1 (fun z : Vec s =>
          (fderiv ℝ (fderiv ℝ (b i)) z) (Pi.single k' (1 : ℝ))) :=
        ContDiff.clm_apply hfd2 contDiff_const
      have hc2 : ContDiff ℝ 1 (fun z : Vec s =>
          ((fderiv ℝ (fderiv ℝ (b i)) z) (Pi.single k' (1 : ℝ)))
            (Pi.single j (1 : ℝ))) :=
        ContDiff.clm_apply hc1 contDiff_const
      exact hc2.continuous
    let C2 : Fin s → Fin s → ℝ :=
      fun k' j => Classical.choose (exists_box_bound_scalar z0
        (fun z : Vec s => ((fderiv ℝ (fderiv ℝ (b i)) z) (Pi.single k' (1 : ℝ)))
          (Pi.single j (1 : ℝ))) (hcont2 k' j))
    have hC2spec : ∀ k' j : Fin s, 0 ≤ C2 k' j ∧ ∀ z : Vec s,
        (∀ l : Fin s, |z l - z0 l| ≤ 1) →
        |((fderiv ℝ (fderiv ℝ (b i)) z) (Pi.single k' (1 : ℝ)))
          (Pi.single j (1 : ℝ))| ≤ C2 k' j :=
      fun k' j => Classical.choose_spec (exists_box_bound_scalar z0
        (fun z : Vec s => ((fderiv ℝ (fderiv ℝ (b i)) z) (Pi.single k' (1 : ℝ)))
          (Pi.single j (1 : ℝ))) (hcont2 k' j))
    let C1sum : ℝ := ∑ j : Fin s, C1 j
    let C2sum : ℝ := ∑ k' : Fin s, ∑ j : Fin s, C2 k' j
    have hC1sum_nonneg : 0 ≤ C1sum := by
      dsimp [C1sum]
      exact Finset.sum_nonneg (fun j hj => (hC1spec j).1)
    have hC2sum_nonneg : 0 ≤ C2sum := by
      dsimp [C2sum]
      apply Finset.sum_nonneg
      intro k' hk'
      exact Finset.sum_nonneg (fun j hj => (hC2spec k' j).1)
    let Bi : ℝ := max 1 (C0 + C1sum * ((s : ℝ) + 1) + C2sum * ((s : ℝ) + 1) ^ 2)
    refine ⟨Bi, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
    intro z hz
    have hb0 := hC0 z hz
    have hC1z : ∀ j : Fin s, |(fderiv ℝ (b i) z) (Pi.single j (1 : ℝ))| ≤ C1sum := by
      intro j
      have hsingle : C1 j ≤ C1sum := by
        dsimp [C1sum]
        exact Finset.single_le_sum (fun l hl => (hC1spec l).1) (Finset.mem_univ j)
      exact le_trans ((hC1spec j).2 z hz) hsingle
    have hC2z : ∀ k' j : Fin s,
        |((fderiv ℝ (fderiv ℝ (b i)) z) (Pi.single k' (1 : ℝ)))
          (Pi.single j (1 : ℝ))| ≤ C2sum := by
      intro k' j
      have hinner : (∑ j' : Fin s, C2 k' j') ≤ C2sum := by
        dsimp [C2sum]
        exact Finset.single_le_sum (fun l hl =>
          Finset.sum_nonneg (fun j' hj' => (hC2spec l j').1)) (Finset.mem_univ k')
      have hsingle : C2 k' j ≤ ∑ j' : Fin s, C2 k' j' := by
        exact Finset.single_le_sum (fun l hl => (hC2spec k' l).1) (Finset.mem_univ j)
      exact le_trans ((hC2spec k' j).2 z hz) (le_trans hsingle hinner)
    have hBi_le : C0 + C1sum * ((s : ℝ) + 1) + C2sum * ((s : ℝ) + 1) ^ 2 ≤ Bi :=
      le_max_right _ _
    have hC0_le_Bi : C0 ≤ Bi := by
      have hspos : 0 ≤ (s : ℝ) + 1 := by positivity
      have hsq : 0 ≤ ((s : ℝ) + 1) ^ 2 := sq_nonneg _
      nlinarith [hC1sum_nonneg, hC2sum_nonneg, mul_nonneg hC1sum_nonneg hspos,
        mul_nonneg hC2sum_nonneg hsq]
    have hC1_le_Bi : C1sum * ((s : ℝ) + 1) ≤ Bi := by
      have hsq : 0 ≤ ((s : ℝ) + 1) ^ 2 := sq_nonneg _
      have h1 : 0 ≤ C0 := hC0nonneg
      have h2 : 0 ≤ C2sum * ((s : ℝ) + 1) ^ 2 := mul_nonneg hC2sum_nonneg hsq
      linarith
    have hC2_le_Bi : C2sum * ((s : ℝ) + 1) ^ 2 ≤ Bi := by
      have h1 : 0 ≤ C0 := hC0nonneg
      have hspos : 0 ≤ (s : ℝ) + 1 := by positivity
      have h2 : 0 ≤ C1sum * ((s : ℝ) + 1) := mul_nonneg hC1sum_nonneg hspos
      linarith
    have hb0Bi : |b i z| ≤ Bi := le_trans hb0 hC0_le_Bi
    have hlin : ∀ v : Vec s, |fderiv ℝ (b i) z v| ≤ Bi * ‖v‖ := by
      intro v
      have h := abs_clm_apply_bound (fderiv ℝ (b i) z) v hC1sum_nonneg hC1z
      have h2 : C1sum * ((s : ℝ) + 1) * ‖v‖ ≤ Bi * ‖v‖ :=
        mul_le_mul_of_nonneg_right hC1_le_Bi (norm_nonneg v)
      exact le_trans h h2
    have hbil : ∀ v : Vec s,
        |(fderiv ℝ (fderiv ℝ (b i)) z v) v| ≤ Bi * ‖v‖ ^ 2 := by
      intro v
      have h := abs_bilinear_form_bound (fderiv ℝ (fderiv ℝ (b i)) z) v
        hC2sum_nonneg hC2z
      have h2 : C2sum * ((s : ℝ) + 1) ^ 2 * ‖v‖ ^ 2 ≤ Bi * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hC2_le_Bi (sq_nonneg _)
      exact le_trans h h2
    exact ⟨hb0Bi, hlin, hbil⟩
  let Bi : ℕ → ℝ := fun i => Classical.choose (hbox_bound_i i)
  have hBi : ∀ i, 0 < Bi i ∧ ∀ z : Vec s,
      (∀ j : Fin s, |z j - z0 j| ≤ 1) →
      |b i z| ≤ Bi i ∧
      (∀ v : Vec s, |fderiv ℝ (b i) z v| ≤ Bi i * ‖v‖) ∧
      (∀ v : Vec s, |(fderiv ℝ (fderiv ℝ (b i)) z v) v| ≤ Bi i * ‖v‖ ^ 2) :=
    fun i => Classical.choose_spec (hbox_bound_i i)
  let B : ℝ := max 1 (∑ i ∈ Finset.range k, Bi i)
  refine ⟨B, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro i hi z hz
  have hBi_le_sum : Bi i ≤ ∑ j ∈ Finset.range k, Bi j := by
    have hnonneg : ∀ j ∈ Finset.range k, 0 ≤ Bi j := fun j hj => le_of_lt (hBi j).1
    exact Finset.single_le_sum hnonneg (Finset.mem_range.mpr hi)
  have hBi_le_B : Bi i ≤ B := le_trans hBi_le_sum (le_max_right _ _)
  have hspec := (hBi i).2 z hz
  refine ⟨le_trans hspec.1 hBi_le_B, ?_, ?_⟩
  · intro v
    have h := hspec.2.1 v
    have h2 : Bi i * ‖v‖ ≤ B * ‖v‖ := mul_le_mul_of_nonneg_right hBi_le_B (norm_nonneg v)
    exact le_trans h h2
  · intro v
    have h := hspec.2.2 v
    have h2 : Bi i * ‖v‖ ^ 2 ≤ B * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hBi_le_B (sq_nonneg _)
    exact le_trans h h2

end GmmUniversal
