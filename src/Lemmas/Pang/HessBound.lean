module

public import Lemmas.Pang.Delta
public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Filter
open scoped Topology

namespace GmmUniversal

lemma tailVec_cons_any {s : ℕ} (a : ℝ) (z : Vec s) :
    tailVec (Fin.cons a z) = z := by
  funext j; simp [tailVec]

lemma S_hess_bound_const {s : ℕ} (g : ℕ → GaussianTerm s) (r k : ℕ) (hrk : r < k)
    (z0 : Vec s) (B c0 bu bz : ℝ) (hB : 0 < B) (hc0 : 0 < c0)
    (hbu : 0 < bu) (hbz : 0 < bz) (hbu4 : bu ≤ 1 / 4)
    (hBprop : ∀ i < k, ∀ z : Vec s,
      (∀ j : Fin s, |z j - z0 j| ≤ bz) →
      |(g i).eval z| ≤ B ∧
      (∀ v : Vec s,
        |fderiv ℝ (fun w : Vec s => (g i).eval w) z v| ≤ B * ‖v‖) ∧
      (∀ v : Vec s,
        |(fderiv ℝ (fderiv ℝ (fun w : Vec s => (g i).eval w)) z v) v| ≤ B * ‖v‖ ^ 2))
    (hMbound : ∀ eps : ℝ, 0 < eps → eps ≤ 1 → ∀ (u : ℝ) (z : Vec s) (v0 : ℝ) (vz : Vec s),
      |u| ≤ bu → (∀ j : Fin s, |z j - z0 j| ≤ bz) →
      (fderiv ℝ (fderiv ℝ (Mmodel g r))
          (Fin.cons (eps * u) z) (Fin.cons (eps * v0) vz))
        (Fin.cons (eps * v0) vz) ≤
        -c0 * ((eps * v0) ^ 2 + ∑ j : Fin s, (vz j) ^ 2))
    (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1 / 2)
    (hsmall1 : 4 * (k : ℝ) * B * eps ^ 3 < c0 / 4)
    (hsmall2 : 4 * (k : ℝ) * B * eps ^ 2 < c0 / 4)
    (htailC : (13 * (k : ℝ) * B) *
      (Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) *
        (eps ^ (4 * (3 * k + 1)))⁻¹) < c0 / 4) :
    ∀ x : Vec (s + 1), |x 0| ≤ bu → (∀ j : Fin s, |x j.succ - z0 j| ≤ bz) →
      ∀ v : Vec (s + 1),
        (fderiv ℝ (fderiv ℝ (Sfun g eps r k)) x v) v ≤
          -((c0 / 2) * eps ^ 2 * (v 0) ^ 2 +
            (c0 / 2) * ∑ j : Fin s, (v j.succ) ^ 2) := by
  classical
  have hkpos : 0 < k := lt_of_le_of_lt (Nat.zero_le r) hrk
  have hkRpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
  let E : ℝ := Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹)
  have hEpos : 0 < E := Real.exp_pos _
  let Ebig : ℝ := (eps ^ (12 * k + 4))⁻¹
  let E8 : ℝ := (eps ^ (8 * k))⁻¹
  let E12 : ℝ := (eps ^ (12 * k))⁻¹
  have heps_le1 : eps ≤ 1 := by linarith
  have hmulEbig : eps ^ 2 * Ebig = (eps ^ (12 * k + 2))⁻¹ := by
    dsimp [Ebig]
    have hpow : eps ^ (12 * k + 4) = eps ^ 2 * eps ^ (12 * k + 2) := by
      rw [← pow_add]; congr 1; ring
    rw [hpow, mul_inv]
    have h2 : (eps ^ 2)⁻¹ * eps ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 heps.ne')
    calc eps ^ 2 * ((eps ^ 2)⁻¹ * (eps ^ (12 * k + 2))⁻¹)
        = ((eps ^ 2)⁻¹ * eps ^ 2) * (eps ^ (12 * k + 2))⁻¹ := by ring
      _ = (eps ^ (12 * k + 2))⁻¹ := by rw [h2, one_mul]
  have hE8_le : E8 ≤ eps ^ 2 * Ebig := by
    rw [hmulEbig]
    have hpow : eps ^ (12 * k + 2) ≤ eps ^ (8 * k) := by
      apply pow_le_pow_of_le_one (le_of_lt heps) heps_le1; omega
    exact (inv_le_inv₀ (pow_pos heps _) (pow_pos heps _)).2 hpow
  have hE12_le : E12 ≤ eps ^ 2 * Ebig := by
    rw [hmulEbig]
    have hpow : eps ^ (12 * k + 2) ≤ eps ^ (12 * k) := by
      apply pow_le_pow_of_le_one (le_of_lt heps) heps_le1; omega
    exact (inv_le_inv₀ (pow_pos heps _) (pow_pos heps _)).2 hpow
  have hone_le_big : 1 ≤ eps ^ 2 * Ebig := by
    rw [hmulEbig]
    exact (one_le_inv₀ (pow_pos heps _)).2
      (pow_le_one₀ (le_of_lt heps) heps_le1)
  have hE : 0 ≤ E := le_of_lt hEpos
  have hB0 : 0 ≤ B := le_of_lt hB
  have hk0 : 0 ≤ (k : ℝ) := le_of_lt hkRpos
  have hlt_y_coeff : (k : ℝ) * (2 * eps ^ 8 * B + 2 * eps ^ 5 * B) ≤ (c0 / 4) * eps ^ 2 := by
    have hpow8 : eps ^ 8 ≤ eps ^ 5 := by
      apply pow_le_pow_of_le_one (le_of_lt heps) heps_le1; norm_num
    have hBdiff : 2 * eps ^ 8 * B + 2 * eps ^ 5 * B ≤ 4 * eps ^ 5 * B := by
      have := mul_le_mul_of_nonneg_right hpow8 hB0; nlinarith
    have hkdiff := mul_le_mul_of_nonneg_left hBdiff hk0
    have hrew : (k : ℝ) * (4 * eps ^ 5 * B) = eps ^ 2 * (4 * (k : ℝ) * B * eps ^ 3) := by ring
    rw [hrew] at hkdiff
    have hsm := le_of_lt hsmall1
    have hmul := mul_le_mul_of_nonneg_left hsm (sq_nonneg eps)
    have hcomm : eps ^ 2 * (c0 / 4) = (c0 / 4) * eps ^ 2 := by ring
    linarith
  have hlt_z_coeff : (k : ℝ) * (2 * eps ^ 5 * B + 2 * eps ^ 2 * B) ≤ c0 / 4 := by
    have hpow5 : eps ^ 5 ≤ eps ^ 2 := by
      apply pow_le_pow_of_le_one (le_of_lt heps) heps_le1; norm_num
    have hBdiff : 2 * eps ^ 5 * B + 2 * eps ^ 2 * B ≤ 4 * eps ^ 2 * B := by
      have := mul_le_mul_of_nonneg_right hpow5 hB0; nlinarith
    have hkdiff := mul_le_mul_of_nonneg_left hBdiff hk0
    have hrew : (k : ℝ) * (4 * eps ^ 2 * B) = 4 * (k : ℝ) * B * eps ^ 2 := by ring
    rw [hrew] at hkdiff
    linarith
  have hC : (13 * (k : ℝ) * B) * (E * Ebig) < c0 / 4 := by
    dsimp [E, Ebig]
    have hpow_eq : 12 * k + 4 = 4 * (3 * k + 1) := by ring
    rw [hpow_eq]
    simpa [mul_assoc, mul_comm, mul_left_comm] using htailC
  have htail_y_coeff : (k : ℝ) * (E * ((10 * E12 + 3 * E8) * B)) ≤ (c0 / 4) * eps ^ 2 := by
    have hinner : 10 * E12 + 3 * E8 ≤ 13 * (eps ^ 2 * Ebig) := by
      nlinarith [hE12_le, hE8_le]
    have hEB0 : 0 ≤ E * B := by positivity
    have hmul := mul_le_mul_of_nonneg_left hinner hEB0
    have hk := mul_le_mul_of_nonneg_left hmul hk0
    have hrew : (k : ℝ) * (E * B * (13 * (eps ^ 2 * Ebig))) =
        eps ^ 2 * ((13 * (k : ℝ) * B) * (E * Ebig)) := by ring
    have hk' : (k : ℝ) * (E * ((10 * E12 + 3 * E8) * B)) ≤
        (k : ℝ) * (E * B * (13 * (eps ^ 2 * Ebig))) := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hk
    rw [hrew] at hk'
    have hmul2 := mul_le_mul_of_nonneg_left (le_of_lt hC) (sq_nonneg eps)
    have hcomm2 : eps ^ 2 * (c0 / 4) = (c0 / 4) * eps ^ 2 := by ring
    linarith
  have htail_z_coeff : (k : ℝ) * (E * ((3 * E8 + 1) * B)) ≤ c0 / 4 := by
    have hinner : 3 * E8 + 1 ≤ 4 * Ebig := by
      have hsq : eps ^ 2 ≤ 1 := by nlinarith [heps1, heps]
      have hbigle : eps ^ 2 * Ebig ≤ Ebig := by
        have hb0 : 0 ≤ Ebig := by positivity
        nlinarith
      nlinarith [hE8_le, hone_le_big, hbigle]
    have hEB0 : 0 ≤ E * B := by positivity
    have hmul := mul_le_mul_of_nonneg_left hinner hEB0
    have hk := mul_le_mul_of_nonneg_left hmul hk0
    have hrew : (k : ℝ) * (E * B * (4 * Ebig)) = 4 * (k : ℝ) * B * (E * Ebig) := by ring
    have hk' : (k : ℝ) * (E * ((3 * E8 + 1) * B)) ≤
        (k : ℝ) * (E * B * (4 * Ebig)) := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hk
    rw [hrew] at hk'
    have hle : 4 * (k : ℝ) * B * (E * Ebig) ≤ 13 * (k : ℝ) * B * (E * Ebig) := by
      have h0 : 0 ≤ (k : ℝ) * B * (E * Ebig) := by positivity
      nlinarith
    linarith
  intro x hx0 hxtail v
  let z : Vec s := tailVec x
  let vz : Vec s := tailVec v
  let S2z : ℝ := ∑ j : Fin s, (v j.succ) ^ 2
  have hxtailz : ∀ j : Fin s, |z j - z0 j| ≤ bz := by
    intro j; simpa [z, tailVec] using hxtail j
  have hu : |x 0| ≤ 1 / 4 := le_trans hx0 hbu4
  let Hsum : ℝ := (∑ i ∈ Finset.range r,
      (fderiv ℝ (fderiv ℝ (fun w : Vec s => (g i).eval w)) z vz) vz) +
    termL2 (uFac eps r r) (fun w : Vec s => (g r).eval w) (x 0) (v 0) z vz
  have hDelta := S_hess_delta_bound g r k hrk z0 eps B bz heps heps1 hB hBprop x v hu hxtail
  have hDelta' : |(fderiv ℝ (fderiv ℝ (Sfun g eps r k)) x v) v - Hsum| ≤
      (k : ℝ) * ((2 * eps ^ 8 * B + 2 * eps ^ 5 * B) * (v 0) ^ 2 +
        (2 * eps ^ 5 * B + 2 * eps ^ 2 * B) * S2z) +
      (k : ℝ) * ((E * ((10 * E12 + 3 * E8) * B)) * (v 0) ^ 2 +
        (E * ((3 * E8 + 1) * B)) * S2z) := by
    simpa [Hsum, E, E8, E12, S2z, z, vz] using hDelta
  let W : Vec (s + 1) := Fin.cons (eps * x 0) (tailVec x)
  let wvec : Vec (s + 1) := Fin.cons (eps * v 0) (tailVec v)
  have hM_ineq := hMbound eps heps (by linarith) (x 0) (tailVec x) (v 0) (tailVec v)
    hx0 hxtailz
  have hMline := Mmodel_hess_line g r W wvec
  have hM_eq : (fderiv ℝ (fderiv ℝ (Mmodel g r)) W wvec) wvec = Hsum := by
    have hline : (fderiv ℝ (fderiv ℝ (Mmodel g r)) W wvec) wvec =
        (∑ i ∈ Finset.range r,
          (fderiv ℝ (fderiv ℝ (fun w : Vec s => (g i).eval w)) z vz) vz) +
          termL2 modelA (fun w : Vec s => (g r).eval w)
            (eps * (x 0)) (eps * (v 0)) z vz := by
      simpa [W, wvec, z, vz, tailVec, tailVec_cons_any] using hMline
    rw [hline]
    have ht := termL2_uFac_r_eq eps heps r (fun w : Vec s => (g r).eval w) (x 0) (v 0) z vz
    dsimp [Hsum]
    rw [← ht]
  have hM_le : Hsum ≤ -c0 * (eps ^ 2 * (v 0) ^ 2 + S2z) := by
    rw [← hM_eq]
    have htmp := hM_ineq
    have hsumvz : (∑ j : Fin s, ((tailVec v) j) ^ 2) = S2z := by simp [S2z, tailVec]
    rw [hsumvz] at htmp
    have hsq : (eps * v 0) ^ 2 = eps ^ 2 * (v 0) ^ 2 := by ring
    rw [hsq] at htmp
    exact htmp
  have hS2z_nonneg : 0 ≤ S2z := Finset.sum_nonneg (fun j hj => sq_nonneg _)
  have hv0sq : 0 ≤ (v 0) ^ 2 := sq_nonneg _
  have hDlt : (k : ℝ) * ((2 * eps ^ 8 * B + 2 * eps ^ 5 * B) * (v 0) ^ 2 +
        (2 * eps ^ 5 * B + 2 * eps ^ 2 * B) * S2z) ≤
      (c0 / 4) * eps ^ 2 * (v 0) ^ 2 + (c0 / 4) * S2z := by
    have h1 := mul_le_mul_of_nonneg_right hlt_y_coeff hv0sq
    have h2 := mul_le_mul_of_nonneg_right hlt_z_coeff hS2z_nonneg
    have hrew : (k : ℝ) * ((2 * eps ^ 8 * B + 2 * eps ^ 5 * B) * (v 0) ^ 2 +
        (2 * eps ^ 5 * B + 2 * eps ^ 2 * B) * S2z) =
        ((k : ℝ) * (2 * eps ^ 8 * B + 2 * eps ^ 5 * B)) * (v 0) ^ 2 +
        ((k : ℝ) * (2 * eps ^ 5 * B + 2 * eps ^ 2 * B)) * S2z := by ring
    rw [hrew]; nlinarith [h1, h2]
  have hDtail : (k : ℝ) * ((E * ((10 * E12 + 3 * E8) * B)) * (v 0) ^ 2 +
        (E * ((3 * E8 + 1) * B)) * S2z) ≤
      (c0 / 4) * eps ^ 2 * (v 0) ^ 2 + (c0 / 4) * S2z := by
    have h1 := mul_le_mul_of_nonneg_right htail_y_coeff hv0sq
    have h2 := mul_le_mul_of_nonneg_right htail_z_coeff hS2z_nonneg
    have hrew : (k : ℝ) * ((E * ((10 * E12 + 3 * E8) * B)) * (v 0) ^ 2 +
        (E * ((3 * E8 + 1) * B)) * S2z) =
        ((k : ℝ) * (E * ((10 * E12 + 3 * E8) * B))) * (v 0) ^ 2 +
        ((k : ℝ) * (E * ((3 * E8 + 1) * B))) * S2z := by ring
    rw [hrew]; nlinarith [h1, h2]
  have hsub : (fderiv ℝ (fderiv ℝ (Sfun g eps r k)) x v) v - Hsum ≤
      (k : ℝ) * ((2 * eps ^ 8 * B + 2 * eps ^ 5 * B) * (v 0) ^ 2 +
        (2 * eps ^ 5 * B + 2 * eps ^ 2 * B) * S2z) +
      (k : ℝ) * ((E * ((10 * E12 + 3 * E8) * B)) * (v 0) ^ 2 +
        (E * ((3 * E8 + 1) * B)) * S2z) :=
    le_trans (le_abs_self _) hDelta'
  have hDtotal :
      (k : ℝ) * ((2 * eps ^ 8 * B + 2 * eps ^ 5 * B) * (v 0) ^ 2 +
        (2 * eps ^ 5 * B + 2 * eps ^ 2 * B) * S2z) +
      (k : ℝ) * ((E * ((10 * E12 + 3 * E8) * B)) * (v 0) ^ 2 +
        (E * ((3 * E8 + 1) * B)) * S2z) ≤
      (c0 / 2) * eps ^ 2 * (v 0) ^ 2 + (c0 / 2) * S2z := by linarith
  calc (fderiv ℝ (fderiv ℝ (Sfun g eps r k)) x v) v
      ≤ Hsum + ((k : ℝ) * ((2 * eps ^ 8 * B + 2 * eps ^ 5 * B) * (v 0) ^ 2 +
        (2 * eps ^ 5 * B + 2 * eps ^ 2 * B) * S2z) +
        (k : ℝ) * ((E * ((10 * E12 + 3 * E8) * B)) * (v 0) ^ 2 +
          (E * ((3 * E8 + 1) * B)) * S2z)) := by linarith
    _ ≤ -c0 * (eps ^ 2 * (v 0) ^ 2 + S2z) +
        ((c0 / 2) * eps ^ 2 * (v 0) ^ 2 + (c0 / 2) * S2z) := by
        exact add_le_add hM_le hDtotal
    _ = -((c0 / 2) * eps ^ 2 * (v 0) ^ 2 + (c0 / 2) * S2z) := by ring

end GmmUniversal
