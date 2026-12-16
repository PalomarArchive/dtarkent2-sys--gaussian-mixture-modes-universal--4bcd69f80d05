module

public import Lemmas.Pang.HessBound
public import Lemmas.Pang.Grad2
public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Filter
open scoped Topology

namespace GmmUniversal

lemma S_hess_eventually_bound {s : ℕ} (g : ℕ → GaussianTerm s) (r k : ℕ) (hrk : r < k)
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
        -c0 * ((eps * v0) ^ 2 + ∑ j : Fin s, (vz j) ^ 2)) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      eps ≤ 1 / 2 ∧ ∀ x : Vec (s + 1),
        |x 0| ≤ bu → (∀ j : Fin s, |x j.succ - z0 j| ≤ bz) →
        ∀ v : Vec (s + 1),
          (fderiv ℝ (fderiv ℝ (Sfun g eps r k)) x v) v ≤
            -((c0 / 2) * eps ^ 2 * (v 0) ^ 2 +
              (c0 / 2) * ∑ j : Fin s, (v j.succ) ^ 2) := by
  classical
  have hkpos : 0 < k := lt_of_le_of_lt (Nat.zero_le r) hrk
  have hkRpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
  have hkBpos : 0 < (k : ℝ) * B := mul_pos hkRpos hB
  let δ : ℝ := min (1 / 2) (c0 / (16 * (k : ℝ) * B))
  have hδpos : 0 < δ := by
    apply lt_min; norm_num; positivity
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_coeff : δ ≤ c0 / (16 * (k : ℝ) * B) := min_le_right _ _
  let Ctail : ℝ := 13 * (k : ℝ) * B
  have hCtail_pos : 0 < Ctail := by positivity
  let δE : ℝ := (c0 / 4) / Ctail
  have hδEpos : 0 < δE := by positivity
  have hEmax_ev : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      (eps ^ (4 * (3 * k + 1)))⁻¹ * Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) < δE :=
    eventually_poly_inv_exp_lt (k := 3 * k + 1) (c := (1 / 8 : ℝ)) (δ := δE)
      (by norm_num) hδEpos
  have hEps_ev : ∀ᶠ eps in 𝓝[>] (0 : ℝ), eps < δ :=
    nhdsWithin_le_nhds (Iio_mem_nhds hδpos)
  filter_upwards [self_mem_nhdsWithin, hEmax_ev, hEps_ev] with eps hmem hEmax hEpslt
  have heps_pos : 0 < eps := hmem
  have heps_half_lt : eps < 1 / 2 := lt_of_lt_of_le hEpslt hδ_le_half
  have heps_half : eps ≤ 1 / 2 := le_of_lt heps_half_lt
  have heps_lt_coeff : eps < c0 / (16 * (k : ℝ) * B) :=
    lt_of_lt_of_le hEpslt hδ_le_coeff
  have htailC : (13 * (k : ℝ) * B) *
      (Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) *
        (eps ^ (4 * (3 * k + 1)))⁻¹) < c0 / 4 := by
    have hmul := mul_lt_mul_of_pos_left hEmax hCtail_pos
    have hcancel : Ctail * δE = c0 / 4 := by
      dsimp [δE]
      have hne : Ctail ≠ 0 := hCtail_pos.ne'
      field_simp [hne]
    have hmul' : Ctail * ((eps ^ (4 * (3 * k + 1)))⁻¹ *
        Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹)) < c0 / 4 := by
      simpa [hcancel] using hmul
    dsimp [Ctail] at hmul' ⊢
    simpa [mul_assoc, mul_comm, mul_left_comm] using hmul'
  have hstep : 4 * (k : ℝ) * B * eps < c0 / 4 := by
    have h16 := mul_lt_mul_of_pos_left heps_lt_coeff (by positivity : 0 < 16 * (k : ℝ) * B)
    have hval : (16 * (k : ℝ) * B) * (c0 / (16 * (k : ℝ) * B)) = c0 := by
      have hne : (k : ℝ) * B ≠ 0 := hkBpos.ne'
      field_simp [hne]
    have h16' : 16 * (k : ℝ) * B * eps < c0 := by
      simpa [hval] using h16
    nlinarith
  have hsmall2 : 4 * (k : ℝ) * B * eps ^ 2 < c0 / 4 := by
    have hm := mul_lt_mul_of_pos_right hstep heps_pos
    have hfrac : (c0 / 4) * eps < c0 / 4 := by nlinarith [heps_half_lt, hc0]
    nlinarith [hm]
  have hsmall1 : 4 * (k : ℝ) * B * eps ^ 3 < c0 / 4 := by
    have hm := mul_lt_mul_of_pos_right hstep (sq_pos_of_pos heps_pos)
    have hsqle : eps ^ 2 ≤ 1 := by nlinarith [heps_half_lt, heps_pos]
    have hfrac : (c0 / 4) * eps ^ 2 ≤ c0 / 4 := by nlinarith [hc0, hsqle]
    have hml : (4 * (k : ℝ) * B * eps) * eps ^ 2 =
        4 * (k : ℝ) * B * eps ^ 3 := by ring
    rw [hml] at hm
    linarith
  exact ⟨heps_half,
    S_hess_bound_const g r k hrk z0 B c0 bu bz hB hc0 hbu hbz hbu4
      hBprop hMbound eps heps_pos heps_half hsmall1 hsmall2 htailC⟩

end GmmUniversal
