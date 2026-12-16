module

public import Lemmas.Defs
public import Mathlib

@[expose] public section

set_option autoImplicit false
open Set Filter

namespace GmmUniversal

noncomputable def hfac (eps : ℝ) (i : ℕ) (y : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * ((y - eps ^ (3 * i + 1)) / (eps ^ (3 * i))) ^ 2)

lemma hfac_pos (eps : ℝ) (i : ℕ) (y : ℝ) : 0 < hfac eps i y :=
  Real.exp_pos _

lemma hfac_hasDerivAt (eps : ℝ) (heps : 0 < eps) (i : ℕ) (y : ℝ) :
    HasDerivAt (hfac eps i)
      (-((y - eps ^ (3 * i + 1)) / (eps ^ (3 * i)) ^ 2) * hfac eps i y) y := by
  let s : ℝ := eps ^ (3 * i)
  let a : ℝ := eps ^ (3 * i + 1)
  have hs : 0 < s := pow_pos heps _
  have hlin : HasDerivAt (fun y : ℝ => (y - a) / s) (1 / s) y := by
    have h1 : HasDerivAt (fun y : ℝ => y - a) 1 y := (hasDerivAt_id y).sub_const a
    have h2 := h1.div_const s
    simpa [one_div] using h2
  have hsq : HasDerivAt (fun y : ℝ => ((y - a) / s) ^ 2)
      (2 * ((y - a) / s) * (1 / s)) y := by
    have h := hlin.pow 2
    convert h using 1
    ring
  have hinner : HasDerivAt (fun y : ℝ => -(1 / 2 : ℝ) * ((y - a) / s) ^ 2)
      (-((y - a) / s ^ 2)) y := by
    have h := hsq.const_mul (-(1 / 2 : ℝ))
    have hval : -(1 / 2 : ℝ) * (2 * ((y - a) / s) * (1 / s)) = -((y - a) / s ^ 2) := by
      field_simp [hs.ne']
    rw [hval] at h
    exact h
  have hres : HasDerivAt (fun z : ℝ => Real.exp (-(1 / 2 : ℝ) * ((z - a) / s) ^ 2))
      (Real.exp (-(1 / 2 : ℝ) * ((y - a) / s) ^ 2) * (-((y - a) / s ^ 2))) y :=
    hinner.exp
  have hfun : (fun z : ℝ => Real.exp (-(1 / 2 : ℝ) * ((z - a) / s) ^ 2)) = hfac eps i := by
    funext z
    simp [hfac, s, a]
  have hval : Real.exp (-(1 / 2 : ℝ) * ((y - a) / s) ^ 2) * (-((y - a) / s ^ 2)) =
      -((y - eps ^ (3 * i + 1)) / (eps ^ (3 * i)) ^ 2) * hfac eps i y := by
    simp [hfac, s, a]
    ring
  rw [hfun, hval] at hres
  exact hres

lemma hfac_deriv (eps : ℝ) (heps : 0 < eps) (i : ℕ) :
    deriv (hfac eps i) = fun y =>
      -((y - eps ^ (3 * i + 1)) / (eps ^ (3 * i)) ^ 2) * hfac eps i y := by
  funext y
  exact (hfac_hasDerivAt eps heps i y).deriv

lemma hfac_hasDerivAt_deriv (eps : ℝ) (heps : 0 < eps) (i : ℕ) (y : ℝ) :
    HasDerivAt (deriv (hfac eps i))
      (((y - eps ^ (3 * i + 1)) ^ 2 / (eps ^ (3 * i)) ^ 4 -
          1 / (eps ^ (3 * i)) ^ 2) * hfac eps i y) y := by
  let s : ℝ := eps ^ (3 * i)
  let a : ℝ := eps ^ (3 * i + 1)
  have hs : 0 < s := pow_pos heps _
  have hlin : HasDerivAt (fun y : ℝ => -((y - a) / s ^ 2)) (-(1 / s ^ 2)) y := by
    have h1 : HasDerivAt (fun y : ℝ => y - a) 1 y := (hasDerivAt_id y).sub_const a
    have h2 := h1.const_mul (-(1 / s ^ 2))
    have hval : -(1 / s ^ 2) * 1 = -(1 / s ^ 2) := by ring
    have hfun : (fun z : ℝ => -(1 / s ^ 2) * (z - a)) =
        (fun z : ℝ => -((z - a) / s ^ 2)) := by
      funext z
      field_simp [hs.ne']
    rw [hfun, hval] at h2
    exact h2
  have hprod : HasDerivAt (fun y : ℝ => -((y - a) / s ^ 2) * hfac eps i y)
      (-(1 / s ^ 2) * hfac eps i y + -((y - a) / s ^ 2) *
        (-((y - a) / s ^ 2) * hfac eps i y)) y := by
    exact hlin.mul (hfac_hasDerivAt eps heps i y)
  have hval : (-(1 / s ^ 2) * hfac eps i y + -((y - a) / s ^ 2) *
        (-((y - a) / s ^ 2) * hfac eps i y)) =
      (((y - a) ^ 2 / s ^ 4 - 1 / s ^ 2) * hfac eps i y) := by
    field_simp [hs.ne']
    ring
  have hfun : (fun z : ℝ => -((z - a) / s ^ 2) * hfac eps i z) =
      deriv (hfac eps i) := by
    funext z
    rw [hfac_deriv eps heps i]
  have h := hprod
  rw [hfun, hval] at h
  simpa [s, a] using h

end GmmUniversal
