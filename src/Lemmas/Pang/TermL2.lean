module

public import Lemmas.Pang.Grad2
public import Mathlib

@[expose] public section

set_option autoImplicit false
open Set Filter
open scoped Topology

namespace GmmUniversal

lemma uFac_r_eq_modelA_comp (eps : ℝ) (heps : 0 < eps) (r : ℕ) :
    uFac eps r r = fun u => modelA (eps * u) := by
  funext u
  rw [uFac_eq_r eps heps r u]
  simp [modelA]

lemma uFac_r_deriv_eq (eps : ℝ) (heps : 0 < eps) (r : ℕ) (u : ℝ) :
    deriv (uFac eps r r) u = eps * deriv modelA (eps * u) := by
  rw [modelA_deriv]
  have hcomp := congr_fun (uFac_r_eq_modelA_comp eps heps r) u
  rw [uFac_eq_r eps heps r u] at *
  have h := congr_fun (uFac_deriv_eq eps heps r r) u
  rw [h, uFac_eq_r eps heps r u]
  have hpos : eps ^ (3 * r) ≠ 0 := (pow_pos heps _).ne'
  have hcoef : -(eps ^ (3 * r + 1)) *
      ((eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * r + 1)) / (eps ^ (3 * r)) ^ 2) =
      -eps ^ 2 * u := by
    rw [show 3 * r + 1 = 3 * r + 1 by rfl, pow_add]
    field_simp [hpos]
    ring
  rw [hcoef]
  simp [modelA]
  ring

lemma uFac_r_second_deriv_eq (eps : ℝ) (heps : 0 < eps) (r : ℕ) (u : ℝ) :
    deriv (deriv (uFac eps r r)) u = eps ^ 2 * deriv (deriv modelA) (eps * u) := by
  have hmodel := (modelA_hasDerivAt_deriv (eps * u)).deriv
  have h := congr_fun (uFac_second_deriv_eq eps heps r r) u
  rw [h]
  rw [hmodel]
  rw [show uFac eps r r u = modelA (eps * u) from congr_fun (uFac_r_eq_modelA_comp eps heps r) u]
  have hpos : eps ^ (3 * r) ≠ 0 := (pow_pos heps _).ne'
  have hcoef : (eps ^ (3 * r + 1) / eps ^ (3 * r)) ^ 2 *
      ((((eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * r + 1)) / eps ^ (3 * r)) ^ 2) - 1) =
      eps ^ 2 * ((eps * u) ^ 2 - 1) := by
    rw [show 3 * r + 1 = 3 * r + 1 by rfl, pow_add]
    field_simp [hpos]
    ring_nf
  rw [hcoef]
  ring

lemma termL2_uFac_r_eq (eps : ℝ) (heps : 0 < eps) (r : ℕ) {s : ℕ}
    (b : Vec s → ℝ) (u vy : ℝ) (z vz : Vec s) :
    termL2 (uFac eps r r) b u vy z vz =
      termL2 modelA b (eps * u) (eps * vy) z vz := by
  simp only [termL2]
  rw [uFac_r_second_deriv_eq eps heps r u, uFac_r_deriv_eq eps heps r u,
    show uFac eps r r u = modelA (eps * u) from congr_fun (uFac_r_eq_modelA_comp eps heps r) u]
  ring

end GmmUniversal
