module

public import Lemmas.Defs
public import Lemmas.Planar.Defs
public import Lemmas.Planar.RidgeDefs
public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace GmmUniversal

theorem ridge_gaussian_term_limit_exp (c : Fin 3) (i : ℤ) (x : Vec 2) :
    Filter.Tendsto
      (fun S : ℝ => Real.exp (-(1 / 2 : ℝ) *
        ((dot2 (dirn c) x - ridgeOff c i) ^ 2 + (dot2 (dirt c) x - S) ^ 2 / S ^ 2)))
      Filter.atTop (nhds (Real.exp (-(1 / 2 : ℝ)) * gf (ridgeRes c i x))) := by
  have key : ∀ (a b : ℝ), Filter.Tendsto
      (fun S : ℝ => Real.exp (-(1 / 2 : ℝ) * (a ^ 2 + (b - S) ^ 2 / S ^ 2)))
      Filter.atTop (nhds (Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2) / 2))) := by
    intro a b
    have hdiv : Filter.Tendsto (fun S : ℝ => (b - S) ^ 2 / S ^ 2) Filter.atTop (nhds 1) := by
      have hb : Filter.Tendsto (fun S : ℝ => b / S - 1) Filter.atTop (nhds (0 - 1)) := by
        have hid : Filter.Tendsto (fun S : ℝ => S) Filter.atTop Filter.atTop :=
          Filter.tendsto_id'.2 le_rfl
        have h1 : Filter.Tendsto (fun S : ℝ => b / S) Filter.atTop (nhds 0) :=
          Filter.Tendsto.div_atTop (f := fun _ : ℝ => b) (g := fun S : ℝ => S)
            (l := Filter.atTop) tendsto_const_nhds hid
        exact h1.sub tendsto_const_nhds
      have hsq : Filter.Tendsto (fun S : ℝ => (b / S - 1) ^ 2) Filter.atTop (nhds 1) := by
        simpa using hb.pow 2
      refine Filter.Tendsto.congr' ?_ hsq
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with S hS
      have hS0 : S ≠ 0 := by linarith
      field_simp
    have hsum : Filter.Tendsto (fun S : ℝ => a ^ 2 + (b - S) ^ 2 / S ^ 2)
        Filter.atTop (nhds (a ^ 2 + 1)) := by
      have hh := (tendsto_const_nhds (x := a ^ 2)).add hdiv
      simpa using hh
    have hmul : Filter.Tendsto
        (fun S : ℝ => -(1 / 2 : ℝ) * (a ^ 2 + (b - S) ^ 2 / S ^ 2))
        Filter.atTop (nhds (-(1 / 2 : ℝ) * (a ^ 2 + 1))) :=
      (tendsto_const_nhds (x := -(1 / 2 : ℝ))).mul hsum
    have hexp : Filter.Tendsto
        (fun S : ℝ => Real.exp (-(1 / 2 : ℝ) * (a ^ 2 + (b - S) ^ 2 / S ^ 2)))
        Filter.atTop (nhds (Real.exp (-(1 / 2 : ℝ) * (a ^ 2 + 1)))) := by
      simpa only [Function.comp_def] using
        (Real.continuous_exp.tendsto (-(1 / 2 : ℝ) * (a ^ 2 + 1))).comp hmul
    have heq : Real.exp (-(1 / 2 : ℝ) * (a ^ 2 + 1)) =
        Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2) / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq] at hexp
    exact hexp
  simpa [gf, ridgeRes] using key (ridgeRes c i x) (dot2 (dirt c) x)

theorem ridge_sum_tendsto (k : ℕ) (x : Vec 2) :
    Filter.Tendsto
      (fun S : ℝ => ∑ p ∈ pref k, Real.exp (-(1 / 2 : ℝ) *
        ((dot2 (dirn p.1) x - ridgeOff p.1 p.2) ^ 2 + (dot2 (dirt p.1) x - S) ^ 2 / S ^ 2)))
      Filter.atTop (nhds (Real.exp (-(1 / 2 : ℝ)) * ridgeSum k x)) := by
  have hterm : ∀ p : Fin 3 × ℤ, Filter.Tendsto
      (fun S : ℝ => Real.exp (-(1 / 2 : ℝ) *
        ((dot2 (dirn p.1) x - ridgeOff p.1 p.2) ^ 2 + (dot2 (dirt p.1) x - S) ^ 2 / S ^ 2)))
      Filter.atTop (nhds (Real.exp (-(1 / 2 : ℝ)) * ridgeFn p.1 p.2 x)) := by
    intro p
    simpa [ridgeFn] using ridge_gaussian_term_limit_exp p.1 p.2 x
  have hsum : ∀ s : Finset (Fin 3 × ℤ), Filter.Tendsto
      (fun S : ℝ => ∑ p ∈ s, Real.exp (-(1 / 2 : ℝ) *
        ((dot2 (dirn p.1) x - ridgeOff p.1 p.2) ^ 2 + (dot2 (dirt p.1) x - S) ^ 2 / S ^ 2)))
      Filter.atTop (nhds (∑ p ∈ s, Real.exp (-(1 / 2 : ℝ)) * ridgeFn p.1 p.2 x)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact tendsto_const_nhds
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hterm a).add ih
  have hfin := hsum (pref k)
  have hrw : Real.exp (-(1 / 2 : ℝ)) * ridgeSum k x =
      ∑ p ∈ pref k, Real.exp (-(1 / 2 : ℝ)) * ridgeFn p.1 p.2 x := by
    rw [ridgeSum, Finset.mul_sum]
  rw [hrw]
  exact hfin

end GmmUniversal
