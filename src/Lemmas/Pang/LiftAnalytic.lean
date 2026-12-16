module

public import Lemmas.Pang.HessEvent
public import Lemmas.Pang.Mode
public import Lemmas.Pang.Grad2
public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set Filter
open scoped Topology

namespace GmmUniversal

lemma Mmodel_fderiv2_continuous {s : ℕ} (g : ℕ → GaussianTerm s) (r : ℕ) :
    Continuous (fun x : Vec (s + 1) => fderiv ℝ (fderiv ℝ (Mmodel g r)) x) := by
  have h2 : ContDiff ℝ 2 (fderiv ℝ (Mmodel g r)) :=
    (Mmodel_contDiff3 g r).fderiv_right (m := 2) (by norm_num)
  have h1 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (Mmodel g r))) :=
    h2.fderiv_right (m := 1) (by norm_num)
  exact h1.continuous

lemma lift_mode_eventually {s : ℕ} (g : ℕ → GaussianTerm s) (r k : ℕ) (hrk : r < k)
    (z0 : Vec s) (hz : IsNondegMode (Pfun g (r + 1)) z0)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ∃ p : Vec (s + 1), IsNondegMode (Sfun g eps r k) p ∧
        |p 0| < 1 / 4 ∧ (∀ j : Fin s, |p j.succ - z0 j| < ρ) := by
  classical
  have hkpos : 0 < k := lt_of_le_of_lt (Nat.zero_le r) hrk
  have hkRpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
  have hmodeM : IsNondegMode (Mmodel g r) (Fin.cons (0 : ℝ) z0) :=
    Mmodel_isNondegMode g r z0 hz
  have hcontH := Mmodel_fderiv2_continuous g r
  obtain ⟨c0, hc0, δ, hδ, hhessM⟩ := nondeg_hessian_nbh hmodeM hcontH
  obtain ⟨B, hBpos, hBprop1⟩ := exists_gaussian_box_bound g k z0
  let bu : ℝ := min (1 / 4) (δ / 2)
  have hbu_pos : 0 < bu := by
    apply lt_min; norm_num; linarith
  have hbu4 : bu ≤ 1 / 4 := min_le_left _ _
  have hbu_delta : bu ≤ δ / 2 := min_le_right _ _
  let bz : ℝ := min (min (ρ / 2) (δ / 2))
    (min (1 / 2) (c0 * bu ^ 2 / (64 * (k : ℝ) * B)))
  have hbz_pos : 0 < bz := by
    apply lt_min
    · apply lt_min <;> positivity
    · apply lt_min
      · norm_num
      · positivity
  have hbz_rho : bz ≤ ρ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hbz_delta : bz ≤ δ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hbz_half : bz ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hbz_grad : bz ≤ c0 * bu ^ 2 / (64 * (k : ℝ) * B) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hbz_nonneg : 0 ≤ bz := le_of_lt hbz_pos
  have hbz_le1 : bz ≤ 1 := by linarith
  have hBprop : ∀ i < k, ∀ z : Vec s,
      (∀ j : Fin s, |z j - z0 j| ≤ bz) →
      |(g i).eval z| ≤ B ∧
      (∀ v : Vec s,
        |fderiv ℝ (fun w : Vec s => (g i).eval w) z v| ≤ B * ‖v‖) ∧
      (∀ v : Vec s,
        |(fderiv ℝ (fderiv ℝ (fun w : Vec s => (g i).eval w)) z v) v| ≤ B * ‖v‖ ^ 2) := by
    intro i hik z hz
    apply hBprop1 i hik z
    intro j
    exact le_trans (hz j) hbz_le1
  have hMbound : ∀ eps : ℝ, 0 < eps → eps ≤ 1 →
      ∀ (u : ℝ) (z : Vec s) (v0 : ℝ) (vz : Vec s),
      |u| ≤ bu → (∀ j : Fin s, |z j - z0 j| ≤ bz) →
      (fderiv ℝ (fderiv ℝ (Mmodel g r))
          (Fin.cons (eps * u) z) (Fin.cons (eps * v0) vz))
        (Fin.cons (eps * v0) vz) ≤
        -c0 * ((eps * v0) ^ 2 + ∑ j : Fin s, (vz j) ^ 2) := by
    intro eps heps heps1 u z v0 vz hu hzbox
    let W : Vec (s + 1) := Fin.cons (eps * u) z
    let wv : Vec (s + 1) := Fin.cons (eps * v0) vz
    have hxbox : ∀ i : Fin (s + 1),
        |W i - ((Fin.cons (0 : ℝ) z0 : Vec (s + 1)) i)| < δ := by
      intro i
      induction i using Fin.cases with
      | zero =>
          have hW0 : W 0 = eps * u := by simp [W]
          have h0 : ((Fin.cons (0 : ℝ) z0 : Vec (s + 1)) 0) = 0 := by simp
          rw [hW0, h0, sub_zero, abs_mul, abs_of_pos heps]
          have hu' : |u| ≤ δ / 2 := le_trans hu hbu_delta
          have heps_le1 : eps ≤ 1 := heps1
          nlinarith [abs_nonneg u, hδ]
      | succ j =>
          have hWs : W j.succ = z j := by simp [W]
          have h0s : ((Fin.cons (0 : ℝ) z0 : Vec (s + 1)) j.succ) = z0 j := by simp
          rw [hWs, h0s]
          have hzj := hzbox j
          have hzδ : |z j - z0 j| ≤ δ / 2 := le_trans hzj hbz_delta
          linarith
    have hsumw : (∑ i : Fin (s + 1), (wv i) ^ 2) =
        (eps * v0) ^ 2 + ∑ j : Fin s, (vz j) ^ 2 := by
      rw [Fin.sum_univ_succ]
      simp [wv]
    have hthis := hhessM W hxbox wv
    rw [hsumw] at hthis
    exact hthis
  have hHessEv := S_hess_eventually_bound g r k hrk z0 B c0 bu bz hBpos hc0
    hbu_pos hbz_pos hbu4 hBprop hMbound
  let Ctail : ℝ := (k : ℝ) * B * (3 * bu + bz)
  have hCtail_pos : 0 < Ctail := by positivity
  let δB : ℝ := min (1 / 2)
    (min (c0 * bu / (64 * (k : ℝ) * B))
      (min (c0 * bz / (64 * (k : ℝ) * B))
        (c0 * bz ^ 2 / (64 * (k : ℝ) * B * bu))))
  have hδBpos : 0 < δB := by
    apply lt_min
    · norm_num
    · apply lt_min <;> positivity
  let δTail : ℝ := min ((c0 / 16) * bu ^ 2) ((c0 / 16) * bz ^ 2) / Ctail
  have hδTailpos : 0 < δTail := by positivity
  have hEmax2_ev : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      (eps ^ (4 * (3 * k + 2)))⁻¹ * Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) < δTail :=
    eventually_poly_inv_exp_lt (k := 3 * k + 2) (c := (1 / 8 : ℝ)) (δ := δTail)
      (by norm_num) hδTailpos
  have hEpsB_ev : ∀ᶠ eps in 𝓝[>] (0 : ℝ), eps < δB :=
    nhdsWithin_le_nhds (Iio_mem_nhds hδBpos)
  filter_upwards [hHessEv, hEmax2_ev, hEpsB_ev, self_mem_nhdsWithin]
    with eps hHess hEmax2 hEpsB hmem
  have heps_pos : 0 < eps := hmem
  have hHess_half : eps ≤ 1 / 2 := hHess.1
  have hHess_bound := hHess.2
  have heps_le1 : eps ≤ 1 := by linarith
  have hEps_half_lt : eps < 1 / 2 := lt_of_lt_of_le hEpsB (min_le_left _ _)
  have hEps_b1 : eps < c0 * bu / (64 * (k : ℝ) * B) :=
    lt_of_lt_of_le hEpsB (le_trans (min_le_right _ _) (min_le_left _ _))
  have hEps_b2 : eps < c0 * bz / (64 * (k : ℝ) * B) :=
    lt_of_lt_of_le hEpsB (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hEps_b3 : eps < c0 * bz ^ 2 / (64 * (k : ℝ) * B * bu) :=
    lt_of_lt_of_le hEpsB (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hkBpos : 0 < (k : ℝ) * B := mul_pos hkRpos hBpos
  have hEval : ∀ i < k, |(g i).eval z0| ≤ B := by
    intro i hik
    have hzbox0 : ∀ j : Fin s, |z0 j - z0 j| ≤ bz := fun j => by
      rw [sub_self, abs_zero]; exact hbz_nonneg
    exact (hBprop i hik z0 hzbox0).1
  have hLin : ∀ i < k, ∀ v : Vec s,
      |fderiv ℝ (fun w : Vec s => (g i).eval w) z0 v| ≤ B * ‖v‖ := by
    intro i hik v
    have hzbox0 : ∀ j : Fin s, |z0 j - z0 j| ≤ bz := fun j => by
      rw [sub_self, abs_zero]; exact hbz_nonneg
    exact (hBprop i hik z0 hzbox0).2.1 v
  let E : ℝ := Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹)
  have hEpos : 0 < E := Real.exp_pos _
  let G : ℝ := (2 * eps ^ 5 * (k : ℝ) * B +
      3 * (k : ℝ) * B * (eps ^ (8 * k))⁻¹ * E) * bu +
    (2 * eps ^ 2 * (k : ℝ) * B + (k : ℝ) * B * E) * bz
  have hGrad_prop : ∀ h : Vec (s + 1), |h 0| ≤ bu →
      (∀ j : Fin s, |h j.succ| ≤ bz) →
      |fderiv ℝ (Sfun g eps r k) (Fin.cons (0 : ℝ) z0) h| ≤ G :=
    S_gradient_bound g r k hrk z0 hz eps B heps_pos hHess_half hBpos
      hEval hLin bu bz (le_of_lt hbu_pos) hbz_nonneg
  have hG_lt_y : 2 * eps ^ 5 * (k : ℝ) * B * bu ≤ (c0 / 32) * eps ^ 2 * bu ^ 2 := by
    have hbound : 2 * (k : ℝ) * B * eps ^ 3 ≤ c0 * bu / 32 := by
      have h1 := mul_lt_mul_of_pos_left hEps_b1 (by positivity : 0 < 64 * (k : ℝ) * B)
      have hval : (64 * (k : ℝ) * B) * (c0 * bu / (64 * (k : ℝ) * B)) = c0 * bu := by
        have hne : (k : ℝ) * B ≠ 0 := hkBpos.ne'
        field_simp [hne]
      have h1' : 64 * (k : ℝ) * B * eps < c0 * bu := by simpa [hval] using h1
      have heps_sq : eps ^ 2 ≤ 1 := by nlinarith [hEps_half_lt, heps_pos]
      have heps_3 : eps ^ 3 ≤ eps := by
        have h := mul_le_mul_of_nonneg_left heps_sq (le_of_lt heps_pos)
        nlinarith [h]
      nlinarith [h1', heps_pos]
    have hrew : 2 * eps ^ 5 * (k : ℝ) * B * bu =
        eps ^ 2 * ((2 * (k : ℝ) * B * eps ^ 3) * bu) := by ring
    rw [hrew]
    have hsm := mul_le_mul_of_nonneg_left hbound (sq_nonneg eps)
    nlinarith
  have hG_lt_z_y : 2 * eps ^ 2 * (k : ℝ) * B * bz ≤ (c0 / 32) * eps ^ 2 * bu ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hbz_grad (by positivity : 0 ≤ 2 * eps ^ 2 * (k : ℝ) * B)
    have hrew : (2 * eps ^ 2 * (k : ℝ) * B) * (c0 * bu ^ 2 / (64 * (k : ℝ) * B)) =
        (c0 / 32) * eps ^ 2 * bu ^ 2 := by
      have hne : (k : ℝ) * B ≠ 0 := hkBpos.ne'
      field_simp [hne]; ring
    nlinarith [hm]
  have hG_lt_z : 2 * eps ^ 2 * (k : ℝ) * B * bz ≤ (c0 / 16) * bz ^ 2 := by
    have hbound : 2 * (k : ℝ) * B * eps ^ 2 < c0 * bz / 16 := by
      have h1 := mul_lt_mul_of_pos_left hEps_b2 (by positivity : 0 < 64 * (k : ℝ) * B)
      have hval : (64 * (k : ℝ) * B) * (c0 * bz / (64 * (k : ℝ) * B)) = c0 * bz := by
        have hne : (k : ℝ) * B ≠ 0 := hkBpos.ne'
        field_simp [hne]
      have h1' : 64 * (k : ℝ) * B * eps < c0 * bz := by simpa [hval] using h1
      have heps_sq_lt : eps ^ 2 < eps := by
        have h := mul_lt_mul_of_pos_left hEps_half_lt heps_pos
        nlinarith [h]
      nlinarith [h1', heps_pos]
    have hm := mul_le_mul_of_nonneg_right (le_of_lt hbound) hbz_nonneg
    nlinarith [hm]
  have hG_lt_y_z : 2 * eps ^ 5 * (k : ℝ) * B * bu ≤ (c0 / 16) * bz ^ 2 := by
    have hbound : 2 * eps ^ 5 * (k : ℝ) * B * bu < c0 * bz ^ 2 / 16 := by
      have h1 := mul_lt_mul_of_pos_left hEps_b3 (by positivity : 0 < 64 * (k : ℝ) * B * bu)
      have hval : (64 * (k : ℝ) * B * bu) * (c0 * bz ^ 2 / (64 * (k : ℝ) * B * bu)) =
          c0 * bz ^ 2 := by
        have hne : (k : ℝ) * B * bu ≠ 0 := by positivity
        field_simp [hne]
      have h1' : 64 * (k : ℝ) * B * bu * eps < c0 * bz ^ 2 := by simpa [hval] using h1
      have heps_pow : eps ^ 5 ≤ eps := by
        have hsq : eps ^ 2 ≤ 1 := by nlinarith [hEps_half_lt, heps_pos]
        have h4 : eps ^ 4 ≤ 1 := by
          have := pow_le_pow_left₀ (le_of_lt heps_pos) (show eps ≤ 1 by linarith) 4
          nlinarith
        have := mul_le_mul_of_nonneg_left h4 (le_of_lt heps_pos)
        nlinarith [this]
      nlinarith [h1', heps_pos, heps_pow]
    linarith
  let Emax2 : ℝ := (eps ^ (4 * (3 * k + 2)))⁻¹ * E
  have hEmax2_small : Ctail * Emax2 < min ((c0 / 16) * bu ^ 2) ((c0 / 16) * bz ^ 2) := by
    have hmul := mul_lt_mul_of_pos_left hEmax2 hCtail_pos
    have hcancel : Ctail * δTail = min ((c0 / 16) * bu ^ 2) ((c0 / 16) * bz ^ 2) := by
      dsimp [δTail]
      have hne : Ctail ≠ 0 := hCtail_pos.ne'
      field_simp [hne]
    have hmul' : Ctail * ((eps ^ (4 * (3 * k + 2)))⁻¹ * E) <
        min ((c0 / 16) * bu ^ 2) ((c0 / 16) * bz ^ 2) := by
      simpa [hcancel, E] using hmul
    exact hmul'
  have hmulEbig2 : eps ^ 2 * (eps ^ (12 * k + 8))⁻¹ = (eps ^ (12 * k + 6))⁻¹ := by
    have hpow : eps ^ (12 * k + 8) = eps ^ 2 * eps ^ (12 * k + 6) := by
      rw [← pow_add]; congr 1; ring
    rw [hpow, mul_inv]
    have h2 : (eps ^ 2)⁻¹ * eps ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 heps_pos.ne')
    calc eps ^ 2 * ((eps ^ 2)⁻¹ * (eps ^ (12 * k + 6))⁻¹)
        = ((eps ^ 2)⁻¹ * eps ^ 2) * (eps ^ (12 * k + 6))⁻¹ := by ring
      _ = (eps ^ (12 * k + 6))⁻¹ := by rw [h2, one_mul]
  have hE8_tail_le : E * (eps ^ (8 * k))⁻¹ ≤ eps ^ 2 * Emax2 := by
    have hpow : eps ^ (12 * k + 6) ≤ eps ^ (8 * k) := by
      apply pow_le_pow_of_le_one (le_of_lt heps_pos) heps_le1; omega
    have hinv : (eps ^ (8 * k))⁻¹ ≤ (eps ^ (12 * k + 6))⁻¹ :=
      (inv_le_inv₀ (pow_pos heps_pos _) (pow_pos heps_pos _)).2 hpow
    have h2 := mul_le_mul_of_nonneg_left hinv (le_of_lt hEpos)
    have hrew : E * (eps ^ (12 * k + 6))⁻¹ = eps ^ 2 * Emax2 := by
      dsimp [Emax2]
      have hpow_eq : 4 * (3 * k + 2) = 12 * k + 8 := by ring
      rw [hpow_eq, ← hmulEbig2]
      ring
    rw [hrew] at h2
    exact h2
  have hE_tail_le : E ≤ eps ^ 2 * Emax2 := by
    have hone : 1 ≤ (eps ^ (12 * k + 6))⁻¹ :=
      (one_le_inv₀ (pow_pos heps_pos _)).2
        (pow_le_one₀ (le_of_lt heps_pos) heps_le1)
    have hmul := mul_le_mul_of_nonneg_left hone (le_of_lt hEpos)
    have hrew : E * (eps ^ (12 * k + 6))⁻¹ = eps ^ 2 * Emax2 := by
      dsimp [Emax2]
      have hpow_eq : 4 * (3 * k + 2) = 12 * k + 8 := by ring
      rw [hpow_eq, ← hmulEbig2]
      ring
    have hEeq : E * 1 = E := mul_one E
    rw [hrew] at hmul
    simpa using hmul
  have hG_tail_le : 3 * (k : ℝ) * B * (eps ^ (8 * k))⁻¹ * E * bu +
      (k : ℝ) * B * E * bz ≤ eps ^ 2 * Ctail * Emax2 := by
    have hmul1 := mul_le_mul_of_nonneg_left hE8_tail_le (by positivity : 0 ≤ 3 * (k : ℝ) * B * bu)
    have hmul2 := mul_le_mul_of_nonneg_left hE_tail_le (by positivity : 0 ≤ (k : ℝ) * B * bz)
    have hrew : 3 * (k : ℝ) * B * (eps ^ 2 * Emax2) * bu +
        (k : ℝ) * B * (eps ^ 2 * Emax2) * bz = eps ^ 2 * Ctail * Emax2 := by
      dsimp [Ctail]; ring
    linarith
  have hG_small_y : G ≤ (c0 / 8) * eps ^ 2 * bu ^ 2 := by
    have hmin := le_of_lt hEmax2_small
    have htail_y : 3 * (k : ℝ) * B * (eps ^ (8 * k))⁻¹ * E * bu +
        (k : ℝ) * B * E * bz ≤ eps ^ 2 * ((c0 / 16) * bu ^ 2) := by
      have hminy : Ctail * Emax2 ≤ (c0 / 16) * bu ^ 2 :=
        le_trans hmin (min_le_left _ _)
      have hmul := mul_le_mul_of_nonneg_left hminy (sq_nonneg eps)
      have hrew : eps ^ 2 * (Ctail * Emax2) = eps ^ 2 * Ctail * Emax2 := by ring
      rw [hrew] at hmul
      exact le_trans hG_tail_le hmul
    have hG_def : G = (2 * eps ^ 5 * (k : ℝ) * B +
        3 * (k : ℝ) * B * (eps ^ (8 * k))⁻¹ * E) * bu +
        (2 * eps ^ 2 * (k : ℝ) * B + (k : ℝ) * B * E) * bz := rfl
    rw [hG_def]
    nlinarith [hG_lt_y, hG_lt_z_y, htail_y]
  have hG_small_z : G < (c0 / 4) * bz ^ 2 := by
    have hmin := le_of_lt hEmax2_small
    have htail_z : 3 * (k : ℝ) * B * (eps ^ (8 * k))⁻¹ * E * bu +
        (k : ℝ) * B * E * bz ≤ (c0 / 16) * bz ^ 2 := by
      have hminz : Ctail * Emax2 ≤ (c0 / 16) * bz ^ 2 :=
        le_trans hmin (min_le_right _ _)
      have hle : eps ^ 2 * Ctail * Emax2 ≤ Ctail * Emax2 := by
        have h0 : 0 ≤ Ctail * Emax2 := by positivity
        have hsq1 : eps ^ 2 ≤ 1 := by nlinarith [hEps_half_lt, heps_pos]
        nlinarith
      exact le_trans hG_tail_le (le_trans hle hminz)
    have hG_def : G = (2 * eps ^ 5 * (k : ℝ) * B +
        3 * (k : ℝ) * B * (eps ^ (8 * k))⁻¹ * E) * bu +
        (2 * eps ^ 2 * (k : ℝ) * B + (k : ℝ) * B * E) * bz := rfl
    have hsum : G ≤ (c0 / 16) * bz ^ 2 + (c0 / 16) * bz ^ 2 + (c0 / 16) * bz ^ 2 := by
      rw [hG_def]
      nlinarith [hG_lt_z, hG_lt_y_z, htail_z]
    have hpos : 0 < c0 * bz ^ 2 := by positivity
    nlinarith [hsum, hpos]
  let bvec : Fin (s + 1) → ℝ := fun i => Fin.cases bu (fun _ => bz) i
  let cvec : Fin (s + 1) → ℝ := fun i =>
    Fin.cases ((c0 / 2) * eps ^ 2) (fun _ => c0 / 2) i
  have hbvec_pos : ∀ i, 0 < bvec i := by
    intro i
    induction i using Fin.cases with
    | zero => simpa [bvec] using hbu_pos
    | succ j => simpa [bvec] using hbz_pos
  have hcvec_pos : ∀ i, 0 < cvec i := by
    intro i
    induction i using Fin.cases with
    | zero => simp only [cvec, Fin.cases_zero]; positivity
    | succ j => simp only [cvec, Fin.cases_succ]; linarith
  have hhess_box : ∀ x : Vec (s + 1),
      x ∈ Set.univ.pi (fun i => Set.Icc ((Fin.cons (0 : ℝ) z0 : Vec (s + 1)) i - bvec i)
        ((Fin.cons (0 : ℝ) z0 : Vec (s + 1)) i + bvec i)) →
      ∀ v : Vec (s + 1),
        (fderiv ℝ (fderiv ℝ (Sfun g eps r k)) x v) v ≤
          -∑ i : Fin (s + 1), cvec i * (v i) ^ 2 := by
    intro x hx v
    have hx0 : |x 0| ≤ bu := by
      have hmem := hx (i := (0 : Fin (s + 1))) (by simp)
      simp only [Set.mem_Icc] at hmem
      have hx00 : ((Fin.cons (0 : ℝ) z0 : Vec (s + 1)) 0) = 0 := by simp
      have hb0 : bvec 0 = bu := by simp [bvec]
      rw [hx00, hb0] at hmem
      rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2]
    have hxtail : ∀ j : Fin s, |x j.succ - z0 j| ≤ bz := by
      intro j
      have hmem := hx (i := j.succ) (by simp)
      simp only [Set.mem_Icc] at hmem
      have hxjs : ((Fin.cons (0 : ℝ) z0 : Vec (s + 1)) j.succ) = z0 j := by simp
      have hbjs : bvec j.succ = bz := by simp [bvec]
      rw [hxjs, hbjs] at hmem
      rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2]
    have hb := hHess_bound x hx0 hxtail v
    have hsum_eq : (∑ i : Fin (s + 1), cvec i * (v i) ^ 2) =
        (c0 / 2) * eps ^ 2 * (v 0) ^ 2 +
          (c0 / 2) * ∑ j : Fin s, (v j.succ) ^ 2 := by
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp [cvec]
    rw [hsum_eq]
    exact hb
  have hgrad_box : ∀ h : Vec (s + 1),
      (∀ i, |h i| ≤ bvec i) →
      |fderiv ℝ (Sfun g eps r k) (Fin.cons (0 : ℝ) z0) h| ≤ G := by
    intro h hh
    have hh0 : |h 0| ≤ bu := by
      have := hh 0; simpa [bvec] using this
    have hhtail : ∀ j : Fin s, |h j.succ| ≤ bz := by
      intro j
      have := hh j.succ; simpa [bvec] using this
    exact hGrad_prop h hh0 hhtail
  have hsmall_box : ∀ i : Fin (s + 1), 2 * G < cvec i * (bvec i) ^ 2 := by
    intro i
    induction i using Fin.cases with
    | zero =>
        simp only [cvec, bvec, Fin.cases_zero]
        have hpos : 0 < c0 * eps ^ 2 * bu ^ 2 := by positivity
        have hGl : G < (c0 / 4) * eps ^ 2 * bu ^ 2 := by nlinarith [hG_small_y, hpos]
        nlinarith [hGl]
    | succ j =>
        simp only [cvec, bvec, Fin.cases_succ]
        have hpos : 0 < c0 * bz ^ 2 := by positivity
        nlinarith [hG_small_z, hpos]
  obtain ⟨p, hpbox, hpmode⟩ :=
    box_crit_persist (Sfun g eps r k) (Fin.cons (0 : ℝ) z0) bvec cvec
      (S_differentiable g eps r k) (S_fderiv_differentiable g eps r k)
      hbvec_pos hcvec_pos hhess_box G hgrad_box hsmall_box
  refine ⟨p, hpmode, ?_, ?_⟩
  · have hp0 := hpbox 0
    have hx00 : ((Fin.cons (0 : ℝ) z0 : Vec (s + 1)) 0) = 0 := by simp
    have hb0 : bvec 0 = bu := by simp [bvec]
    have hp0' : |p 0| < bu := by simpa [hx00, hb0] using hp0
    exact lt_of_lt_of_le hp0' hbu4
  · intro j
    have hpj := hpbox j.succ
    have hxjs : ((Fin.cons (0 : ℝ) z0 : Vec (s + 1)) j.succ) = z0 j := by simp
    have hbjs : bvec j.succ = bz := by simp [bvec]
    have hpj' : |p j.succ - z0 j| < bz := by simpa [hxjs, hbjs] using hpj
    have hbzρ : bz < ρ := by linarith [hbz_rho, hρ]
    exact lt_of_lt_of_le hpj' (le_of_lt hbzρ)

end GmmUniversal
