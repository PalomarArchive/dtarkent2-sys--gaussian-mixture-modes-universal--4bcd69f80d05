module

public import Lemmas.Defs
public import Lemmas.Pang.ModeNbh
public import Lemmas.Pang.Persist
public import Mathlib

@[expose] public section

set_option autoImplicit false
open Filter
open scoped Topology

namespace GmmUniversal

theorem mode_persists_of_c2_uniform {n : ℕ} {ι : Type*} {l : Filter ι}
    (f : ι → Vec n → ℝ) (f0 : Vec n → ℝ) (x0 : Vec n) (R : ℝ) (hR : 0 < R)
    (hf0 : ContDiff ℝ 2 f0) (hf : ∀ i, ContDiff ℝ 2 (f i))
    (h0 : IsNondegMode f0 x0)
    (h1 : ∀ η > 0, ∀ᶠ i in l, ∀ x : Vec n, dist x x0 ≤ R →
       ‖fderiv ℝ (f i) x - fderiv ℝ f0 x‖ ≤ η)
    (h2 : ∀ η > 0, ∀ᶠ i in l, ∀ x : Vec n, dist x x0 ≤ R →
       ‖fderiv ℝ (fderiv ℝ (f i)) x - fderiv ℝ (fderiv ℝ f0) x‖ ≤ η) :
    ∀ r > 0, ∀ᶠ i in l, ∃ p : Vec n, IsNondegMode (f i) p ∧ dist p x0 < r := by
  intro r hr
  by_cases hn : n = 0
  · subst hn
    refine Filter.Eventually.of_forall ?_
    intro i
    refine ⟨x0, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · exact ((hf i).differentiable (by norm_num)).differentiableAt
      · ext v
        have hv : v = 0 := by funext j; exact j.elim0
        rw [hv]
        exact map_zero _
      · exact (((hf i).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).differentiableAt
      · intro v hv
        have hv0 : v = 0 := by funext j; exact j.elim0
        exact absurd hv0 hv
    · simpa [dist_self] using hr
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hcd1f0 : ContDiff ℝ (1 : WithTop ℕ∞) (fderiv ℝ f0) :=
      hf0.fderiv_right (m := 1) (by norm_num)
    have hHcont : Continuous (fun x : Vec n => fderiv ℝ (fderiv ℝ f0) x) :=
      hcd1f0.continuous_fderiv (by norm_num)
    obtain ⟨c0, hc0pos, δ0, hδ0pos, hbound0⟩ := nondeg_hessian_nbh h0 hHcont
    let b : ℝ := (min (min δ0 R) r) / 2
    have hbpos : 0 < b := by
      have hmin : 0 < min (min δ0 R) r := lt_min (lt_min hδ0pos hR) hr
      dsimp [b]
      linarith
    have hbδ : b < δ0 := by
      have hmin : min (min δ0 R) r ≤ δ0 :=
        le_trans (min_le_left _ _) (min_le_left _ _)
      dsimp [b]
      linarith
    have hbR : b < R := by
      have hmin : min (min δ0 R) r ≤ R :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      dsimp [b]
      linarith
    have hbr : b < r := by
      have hmin : min (min δ0 R) r ≤ r := min_le_right _ _
      dsimp [b]
      linarith
    let c : ℝ := c0 / 2
    have hcpos : 0 < c := by dsimp [c]; linarith
    let eta1 : ℝ := c0 * b / 8
    have heta1pos : 0 < eta1 := by
      have hcb : 0 < c0 * b := mul_pos hc0pos hbpos
      dsimp [eta1]
      linarith
    let eta2 : ℝ := c0 / (2 * (n : ℝ))
    have heta2pos : 0 < eta2 := by
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnpos
      dsimp [eta2]
      positivity
    let bF : Fin n → ℝ := fun _ => b
    let cF : Fin n → ℝ := fun _ => c
    let G : ℝ := eta1 * b
    have hev : ∀ᶠ i in l,
        (∀ x : Vec n, dist x x0 ≤ R →
          ‖fderiv ℝ (f i) x - fderiv ℝ f0 x‖ ≤ eta1) ∧
        (∀ x : Vec n, dist x x0 ≤ R →
          ‖fderiv ℝ (fderiv ℝ (f i)) x - fderiv ℝ (fderiv ℝ f0) x‖ ≤ eta2) :=
      (h1 eta1 heta1pos).and (h2 eta2 heta2pos)
    filter_upwards [hev] with i hEi
    rcases hEi with ⟨h1i, h2i⟩
    have hdiffi : Differentiable ℝ (f i) := (hf i).differentiable (by norm_num)
    have hdiffi2 : Differentiable ℝ (fderiv ℝ (f i)) := by
      have hh : ContDiff ℝ (1 : WithTop ℕ∞) (fderiv ℝ (f i)) :=
        (hf i).fderiv_right (m := 1) (by norm_num)
      exact hh.differentiable (by norm_num)
    have hhess : ∀ x : Vec n,
        x ∈ Set.univ.pi (fun k => Set.Icc (x0 k - bF k) (x0 k + bF k)) →
        ∀ v : Vec n,
          (fderiv ℝ (fderiv ℝ (f i)) x v) v ≤ -∑ k, cF k * (v k) ^ 2 := by
      intro x hx v
      have hxcoord : ∀ k : Fin n, |x k - x0 k| < δ0 := by
        intro k
        have hmem := hx k (Set.mem_univ k)
        dsimp [bF] at hmem
        have hle : |x k - x0 k| ≤ b := by
          exact abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        linarith [hbδ]
      have hxdist : dist x x0 ≤ R := by
        have hnorm : ‖x - x0‖ ≤ b := by
          have hpi := (pi_norm_le_iff_of_nonneg (G := fun _ : Fin n => ℝ)
            (x := x - x0) (r := b) (le_of_lt hbpos)).2
          apply hpi
          intro k
          have hmem := hx k (Set.mem_univ k)
          dsimp [bF] at hmem
          have hle : |x k - x0 k| ≤ b :=
            abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
          simpa [Real.norm_eq_abs, Pi.sub_apply] using hle
        rw [dist_eq_norm]
        linarith [hbR]
      let B1x : Vec n →L[ℝ] (Vec n →L[ℝ] ℝ) := fderiv ℝ (fderiv ℝ (f i)) x
      let B0x : Vec n →L[ℝ] (Vec n →L[ℝ] ℝ) := fderiv ℝ (fderiv ℝ f0) x
      have hcomp : ∀ a b' : Fin n,
          |(B1x (Pi.single a (1 : ℝ))) (Pi.single b' (1 : ℝ)) -
            (B0x (Pi.single a (1 : ℝ))) (Pi.single b' (1 : ℝ))| ≤ eta2 := by
        intro a b'
        have hnorm := h2i x hxdist
        have hdelta : ((B1x - B0x) (Pi.single a (1 : ℝ))) (Pi.single b' (1 : ℝ)) =
            (B1x (Pi.single a (1 : ℝ))) (Pi.single b' (1 : ℝ)) -
              (B0x (Pi.single a (1 : ℝ))) (Pi.single b' (1 : ℝ)) := by
          simp [B1x, B0x]
        rw [← hdelta]
        have hei : ‖(Pi.single a (1 : ℝ) : Vec n)‖ = 1 := by simp [Pi.norm_single]
        have hej : ‖(Pi.single b' (1 : ℝ) : Vec n)‖ = 1 := by simp [Pi.norm_single]
        have hL : ‖((B1x - B0x) (Pi.single a (1 : ℝ)))‖ ≤ eta2 := by
          have hop := ContinuousLinearMap.le_opNorm (B1x - B0x) (Pi.single a (1 : ℝ))
          rw [hei, mul_one] at hop
          exact le_trans hop hnorm
        have hop2 := ContinuousLinearMap.le_opNorm
          ((B1x - B0x) (Pi.single a (1 : ℝ))) (Pi.single b' (1 : ℝ))
        have hle : ‖((B1x - B0x) (Pi.single a (1 : ℝ))) (Pi.single b' (1 : ℝ))‖ ≤ eta2 := by
          rw [hej, mul_one] at hop2
          exact le_trans hop2 hL
        simpa [Real.norm_eq_abs] using hle
      have hbd := bilinear_diff_bound B1x B0x v (le_of_lt heta2pos) hcomp
      have hbase := hbound0 x hxcoord v
      have hS_nonneg : 0 ≤ ∑ k : Fin n, (v k) ^ 2 :=
        Finset.sum_nonneg (fun k _ => sq_nonneg _)
      have heta2n : eta2 * (n : ℝ) = c0 / 2 := by
        have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        dsimp [eta2]
        field_simp [hnR]
      have hbd' : |(B1x v) v - (B0x v) v| ≤ c * ∑ k : Fin n, (v k) ^ 2 := by
        have hrew : eta2 * ((n : ℝ) * ∑ k : Fin n, (v k) ^ 2) =
            (eta2 * (n : ℝ)) * ∑ k : Fin n, (v k) ^ 2 := by ring
        rw [hrew, heta2n] at hbd
        simpa [c] using hbd
      have hdiff_le : (B1x v) v - (B0x v) v ≤ c * ∑ k : Fin n, (v k) ^ 2 :=
        (abs_le.mp hbd').2
      have hgoal : (B1x v) v ≤ -c * ∑ k : Fin n, (v k) ^ 2 := by
        have hc0eq : c0 = 2 * c := by dsimp [c]; ring
        have hstep : (B1x v) v ≤ -c0 * ∑ k : Fin n, (v k) ^ 2 +
            c * ∑ k : Fin n, (v k) ^ 2 := by linarith [hbase, hdiff_le]
        have hval : -c0 * ∑ k : Fin n, (v k) ^ 2 +
            c * ∑ k : Fin n, (v k) ^ 2 = -c * ∑ k : Fin n, (v k) ^ 2 := by
          rw [hc0eq]
          ring
        linarith [hstep, hval]
      have hrhs : ∑ k : Fin n, cF k * (v k) ^ 2 = c * ∑ k : Fin n, (v k) ^ 2 := by
        dsimp [cF]
        rw [Finset.mul_sum]
      rw [hrhs]
      simpa [B1x] using hgoal
    have hg0x0 : fderiv ℝ f0 x0 = 0 := h0.2.1
    have hgix0 : ‖fderiv ℝ (f i) x0‖ ≤ eta1 := by
      have hx0d : dist x0 x0 ≤ R := by
        rw [dist_self]
        exact hR.le
      have h := h1i x0 hx0d
      simpa [hg0x0] using h
    have hgrad : ∀ h : Vec n, (∀ k : Fin n, |h k| ≤ bF k) →
        |fderiv ℝ (f i) x0 h| ≤ G := by
      intro h hh
      have hnormh : ‖h‖ ≤ b := by
        have hpi := (pi_norm_le_iff_of_nonneg (G := fun _ : Fin n => ℝ)
          (x := h) (r := b) (le_of_lt hbpos)).2
        apply hpi
        intro k
        have hk : |h k| ≤ b := by simpa [bF] using hh k
        simpa [Real.norm_eq_abs] using hk
      have hop := ContinuousLinearMap.le_opNorm (fderiv ℝ (f i) x0) h
      have hle : ‖fderiv ℝ (f i) x0 h‖ ≤ eta1 * b := by
        calc ‖fderiv ℝ (f i) x0 h‖ ≤ ‖fderiv ℝ (f i) x0‖ * ‖h‖ := hop
          _ ≤ eta1 * b := by
              exact mul_le_mul hgix0 hnormh (norm_nonneg h) (le_of_lt heta1pos)
      simpa [G, Real.norm_eq_abs] using hle
    have hsmall : ∀ k : Fin n, 2 * G < cF k * (bF k) ^ 2 := by
      intro k
      have hb2 : 0 < b ^ 2 := sq_pos_of_pos hbpos
      have hpos : 0 < c0 * b ^ 2 := mul_pos hc0pos hb2
      have heqG : G = c0 * b ^ 2 / 8 := by dsimp [G, eta1]; ring
      have heqc : cF k * (bF k) ^ 2 = c0 * b ^ 2 / 2 := by
        dsimp [cF, bF, c]; ring
      rw [heqG, heqc]
      linarith
    obtain ⟨p, hpcoord, hpmode⟩ := box_crit_persist (f i) x0 bF cF hdiffi hdiffi2
      (fun k => by dsimp [bF]; exact hbpos)
      (fun k => by dsimp [cF]; exact hcpos)
      hhess G hgrad hsmall
    refine ⟨p, hpmode, ?_⟩
    have hnorm_le : ‖p - x0‖ ≤ b := by
      have hpi := (pi_norm_le_iff_of_nonneg (G := fun _ : Fin n => ℝ)
        (x := p - x0) (r := b) (le_of_lt hbpos)).2
      apply hpi
      intro k
      have hk : |p k - x0 k| < b := by simpa [bF] using hpcoord k
      have hkle : |p k - x0 k| ≤ b := le_of_lt hk
      simpa [Real.norm_eq_abs, Pi.sub_apply] using hkle
    rw [dist_eq_norm]
    linarith [hbr]

end GmmUniversal
