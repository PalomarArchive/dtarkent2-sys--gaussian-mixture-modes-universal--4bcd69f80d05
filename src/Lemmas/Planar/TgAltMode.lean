module

public import Lemmas.Planar.TgAltMax
public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set Filter
open scoped Topology

namespace GmmUniversal

noncomputable def ptOfCLM : Vec 2 →L[ℝ] TgAltSlab.Pt2 :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)).prod
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2))

lemma ptOfCLM_apply (x : Vec 2) : ptOfCLM x = ptOf x := rfl

def vecOf (z : TgAltSlab.Pt2) : Vec 2 :=
  fun j => if j = 0 then z.1 else z.2

lemma ptOf_vecOf (z : TgAltSlab.Pt2) : ptOf (vecOf z) = z := by
  ext <;> simp [ptOf, vecOf]

lemma vecOf_ptOf (x : Vec 2) : vecOf (ptOf x) = x := by
  funext j
  fin_cases j <;> simp [ptOf, vecOf]

lemma outer_rawSum_nondegmode {k : ℕ} (S : Fin k → TgAltSlab.Slab2D)
    (i0 : Fin k) {σ s_min d_max : ℝ}
    (hσ1 : 1 ≤ σ) (hs_pos : 0 < s_min)
    (hsin : ∀ j, j ≠ i0 → s_min ≤ |Real.sin ((S j).angle - (S i0).angle)|)
    (hd_le : ∀ i, |(S i).offset| ≤ d_max)
    (hCoff_le : 2 * d_max + 1 ≤ s_min * σ / 2)
    (hB1 : 384 * (k : ℝ) / (s_min ^ 2 / 16) ^ 3 < σ)
    (hB2 : 768 * (k : ℝ) / (s_min ^ 2 / 8) ^ 3 < σ) :
    ∃ p : Vec 2,
      IsNondegMode (fun x : Vec 2 => TgAltSlab.rawSum S σ (ptOf x)) p ∧
      TgAltSlab.distSq (ptOf p) (TgAltSlab.liftedMean (S i0) σ) < (1 / 2 : ℝ) ^ 2 := by
  classical
  let F : Vec 2 → ℝ := fun x => TgAltSlab.rawSum S σ (ptOf x)
  have hk : 0 < k := by have := i0.isLt; omega
  have hcontRaw : Continuous (TgAltSlab.rawSum S σ) :=
    (TgAltSlab.rawSum_contDiff S σ).continuous
  have hconc := TgAltSlab.outer_disk_strong_concave S i0 hσ1 hs_pos hsin hd_le hCoff_le hB1
  have hbdy : ∀ y : TgAltSlab.Pt2,
      TgAltSlab.distSq y (TgAltSlab.liftedMean (S i0) σ) = (1 / 2 : ℝ) ^ 2 →
      TgAltSlab.rawSum S σ y < TgAltSlab.rawSum S σ (TgAltSlab.liftedMean (S i0) σ) :=
    fun y hy => TgAltSlab.outer_disk_bdy_lt (k := k) hk S i0 hσ1 hs_pos hsin hd_le hCoff_le hB2 hy
  obtain ⟨z, hz_lt, hzloc⟩ := TgAltSlab.strict_local_max_of_strongly_concave_disk
    (by norm_num : (0 : ℝ) < 1 / 2) hcontRaw.continuousOn hconc hbdy
  let p : Vec 2 := vecOf z
  have hptp : ptOf p = z := ptOf_vecOf z
  have hF_contDiff : ContDiff ℝ 2 F := by
    have hcomp := (TgAltSlab.rawSum_contDiff S σ).comp ptOfCLM.contDiff
    convert hcomp using 1
    ext x
    rfl
  have hFdiff : Differentiable ℝ F := hF_contDiff.differentiable (by norm_num)
  have hFdiff2 : Differentiable ℝ (fderiv ℝ F) := by
    have hh : ContDiff ℝ (1 : WithTop ℕ∞) (fderiv ℝ F) :=
      hF_contDiff.fderiv_right (m := 1) (by norm_num)
    exact hh.differentiable (by norm_num)
  obtain ⟨r, hr, hstrict⟩ := hzloc
  have hlocF : IsLocalMax F p := by
    rw [IsLocalMax]
    have hcontPre : Continuous (fun x : Vec 2 => TgAltSlab.distSq (ptOf x) z) := by
      unfold TgAltSlab.distSq
      fun_prop
    have hopen : IsOpen {x : Vec 2 | TgAltSlab.distSq (ptOf x) z < r ^ 2} :=
      isOpen_lt hcontPre continuous_const
    have hmem : p ∈ {x : Vec 2 | TgAltSlab.distSq (ptOf x) z < r ^ 2} := by
      show TgAltSlab.distSq (ptOf p) z < r ^ 2
      rw [hptp]
      have h0 : TgAltSlab.distSq z z = 0 := by unfold TgAltSlab.distSq; ring
      rw [h0]
      exact pow_pos hr 2
    filter_upwards [hopen.mem_nhds hmem] with x hx
    change TgAltSlab.rawSum S σ (ptOf x) ≤ TgAltSlab.rawSum S σ (ptOf p)
    by_cases hxp : x = p
    · rw [hxp]
    · have hyne : ptOf x ≠ z := by
        intro heq
        apply hxp
        calc x = vecOf (ptOf x) := (vecOf_ptOf x).symm
          _ = vecOf z := by rw [heq]
          _ = p := rfl
      have hlt := hstrict (ptOf x) hyne hx
      simpa [hptp] using le_of_lt hlt
  have hzero : fderiv ℝ F p = 0 := hlocF.fderiv_eq_zero
  refine ⟨p, ⟨hFdiff p, hzero, hFdiff2 p, ?_⟩, ?_⟩
  · intro v hv
    have hdisk_line : {ε : ℝ |
        TgAltSlab.distSq (z.1 + ε * v 0, z.2 + ε * v 1)
          (TgAltSlab.liftedMean (S i0) σ) < (1 / 2 : ℝ) ^ 2} ∈ nhds (0 : ℝ) := by
      have hcontLine : Continuous (fun ε : ℝ =>
          TgAltSlab.distSq (z.1 + ε * v 0, z.2 + ε * v 1)
            (TgAltSlab.liftedMean (S i0) σ)) := by
        unfold TgAltSlab.distSq
        fun_prop
      have hat0 : TgAltSlab.distSq (z.1 + (0 : ℝ) * v 0, z.2 + (0 : ℝ) * v 1)
          (TgAltSlab.liftedMean (S i0) σ) < (1 / 2 : ℝ) ^ 2 := by
        simpa using hz_lt
      exact hcontLine.continuousAt.preimage_mem_nhds (Iio_mem_nhds hat0)
    rw [Metric.mem_nhds_iff] at hdisk_line
    obtain ⟨δ, hδpos, hδball⟩ := hdisk_line
    let ε : ℝ := δ / 2
    have hεpos : 0 < ε := by dsimp [ε]; linarith
    have hε_lt : ε < δ := by dsimp [ε]; linarith
    have hεmem : ε ∈ Metric.ball (0 : ℝ) δ := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hεpos] using hε_lt
    have hy_disk_mem : TgAltSlab.distSq (z.1 + ε * v 0, z.2 + ε * v 1)
        (TgAltSlab.liftedMean (S i0) σ) < (1 / 2 : ℝ) ^ 2 := hδball hεmem
    let yP : TgAltSlab.Pt2 := (z.1 + ε * v 0, z.2 + ε * v 1)
    have hyP_mem : yP ∈ TgAltSlab.closedDisk (TgAltSlab.liftedMean (S i0) σ) (1 / 2) :=
      le_of_lt hy_disk_mem
    have hz_mem : z ∈ TgAltSlab.closedDisk (TgAltSlab.liftedMean (S i0) σ) (1 / 2) :=
      le_of_lt hz_lt
    obtain ⟨ψ', ψ'', hψ1, hψ2, hψle⟩ :=
      TgAltSlab.outer_disk_line_bound S i0 hσ1 hs_pos hsin hd_le hCoff_le hB1
        (x := z) (y := yP) hz_mem hyP_mem
    have hψ2_0 : ψ'' 0 ≤ -(1 / (4 * σ ^ 2)) * TgAltSlab.distSq z yP :=
      hψle 0 (by norm_num)
    let hvec : Vec 2 := ε • v
    have hline_eq : (fun s : ℝ => F (p + s • hvec)) =
        fun u => TgAltSlab.rawSum S σ
          ((1 - u) * z.1 + u * yP.1, (1 - u) * z.2 + u * yP.2) := by
      funext s
      have hp1 : p 0 = z.1 := by simp [p, vecOf]
      have hp2 : p 1 = z.2 := by simp [p, vecOf]
      change TgAltSlab.rawSum S σ (ptOf (p + s • hvec)) =
        TgAltSlab.rawSum S σ ((1 - s) * z.1 + s * yP.1, (1 - s) * z.2 + s * yP.2)
      congr 1
      ext <;> simp [ptOf, hp1, hp2, hvec, yP]
      all_goals ring
    have hderiv_g : deriv (fun s : ℝ => F (p + s • hvec)) = ψ' := by
      funext s
      have h := (hψ1 s)
      rw [hline_eq]
      exact h.deriv
    have hderiv2_g : deriv (deriv (fun s : ℝ => F (p + s • hvec))) 0 = ψ'' 0 := by
      rw [hderiv_g]
      exact (hψ2 0).deriv
    have hline_second := line_second_deriv F hFdiff hFdiff2 p hvec 0
    have hline_second' : deriv (deriv (fun s : ℝ => F (p + s • hvec))) 0 =
        (fderiv ℝ (fderiv ℝ F) p hvec) hvec := by
      simpa using hline_second
    have hHval : (fderiv ℝ (fderiv ℝ F) p hvec) hvec = ψ'' 0 := by
      rw [← hline_second', hderiv2_g]
    have hdistEval : TgAltSlab.distSq z yP = ε ^ 2 * ((v 0) ^ 2 + (v 1) ^ 2) := by
      unfold TgAltSlab.distSq yP
      ring
    have hHbound : (fderiv ℝ (fderiv ℝ F) p hvec) hvec ≤
        -(1 / (4 * σ ^ 2)) * (ε ^ 2 * ((v 0) ^ 2 + (v 1) ^ 2)) := by
      rw [hHval, ← hdistEval]
      exact hψ2_0
    have hscale : (fderiv ℝ (fderiv ℝ F) p hvec) hvec =
        ε ^ 2 * ((fderiv ℝ (fderiv ℝ F) p v) v) := by
      simp only [hvec, map_smul, smul_apply, smul_eq_mul]
      ring
    rw [hscale] at hHbound
    have hε2pos : 0 < ε ^ 2 := sq_pos_of_pos hεpos
    have hdiv : (fderiv ℝ (fderiv ℝ F) p v) v ≤
        -(1 / (4 * σ ^ 2)) * ((v 0) ^ 2 + (v 1) ^ 2) := by
      have hrew : -(1 / (4 * σ ^ 2)) * (ε ^ 2 * ((v 0) ^ 2 + (v 1) ^ 2)) =
          ε ^ 2 * (-(1 / (4 * σ ^ 2)) * ((v 0) ^ 2 + (v 1) ^ 2)) := by ring
      rw [hrew] at hHbound
      exact le_of_mul_le_mul_left hHbound hε2pos
    have hsqpos : 0 < (v 0) ^ 2 + (v 1) ^ 2 := by
      by_contra hnot
      have hle : (v 0) ^ 2 + (v 1) ^ 2 ≤ 0 := le_of_not_gt hnot
      have h0 : (v 0) ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have h1 : (v 1) ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have hv0 : v 0 = 0 := sq_eq_zero_iff.mp h0
      have hv1 : v 1 = 0 := sq_eq_zero_iff.mp h1
      apply hv
      funext j
      fin_cases j <;> simp [hv0, hv1]
    have hposc : 0 < (1 / (4 * σ ^ 2)) * ((v 0) ^ 2 + (v 1) ^ 2) :=
      mul_pos (by positivity) hsqpos
    linarith
  · show TgAltSlab.distSq (ptOf p) (TgAltSlab.liftedMean (S i0) σ) < (1 / 2 : ℝ) ^ 2
    rw [hptp]
    exact hz_lt

end GmmUniversal
