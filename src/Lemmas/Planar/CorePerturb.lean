module

public import Lemmas.Defs
public import Lemmas.Planar.Defs
public import Lemmas.Planar.RidgeDefs
public import Lemmas.Planar.List
public import Lemmas.Planar.FanConv
public import Lemmas.Analysis.ModePersist
public import Lemmas.Planar.RidgeDeriv
public import Mathlib

@[expose] public section

set_option autoImplicit false
open Filter
open scoped Topology

namespace GmmUniversal

lemma continuous_dot2_left (u : Vec 2) :
    Continuous (fun x : Vec 2 => dot2 u x) := by
  have h : (fun x : Vec 2 => dot2 u x) = fun x => u 0 * x 0 + u 1 * x 1 := by
    funext x; simp [dot2, Fin.sum_univ_two]
  rw [h]
  exact (continuous_const.mul (continuous_apply (0 : Fin 2))).add
    (continuous_const.mul (continuous_apply (1 : Fin 2)))

lemma continuous_fanRes (K : ℕ) (c : Fin 3) (i : ℤ) :
    Continuous (fun z : ℝ × Vec 2 => fanRes K z.1 c i z.2) := by
  unfold fanRes
  have hdir : Continuous (fun z : ℝ × Vec 2 => dot2 (dirn c) z.2) :=
    (continuous_dot2_left (dirn c)).comp continuous_snd
  have hdirt : Continuous (fun z : ℝ × Vec 2 => dot2 (dirt c) z.2) :=
    (continuous_dot2_left (dirt c)).comp continuous_snd
  have hα : Continuous (fun z : ℝ × Vec 2 => z.1 * fanAlpha K c i) :=
    continuous_fst.mul continuous_const
  have hnum : Continuous (fun z : ℝ × Vec 2 =>
      dot2 (dirn c) z.2 + z.1 * fanAlpha K c i * dot2 (dirt c) z.2 - ridgeOff c i) :=
    (hdir.add (hα.mul hdirt)).sub continuous_const
  have hden : Continuous (fun z : ℝ × Vec 2 => Real.sqrt (1 + (z.1 * fanAlpha K c i) ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.add (hα.pow 2))
  refine hnum.div hden ?_
  intro z
  have hpos : 0 < 1 + (z.1 * fanAlpha K c i) ^ 2 := by positivity
  exact ne_of_gt (Real.sqrt_pos.mpr hpos)

lemma fanRes_zero (K : ℕ) (c : Fin 3) (i : ℤ) (x : Vec 2) :
    fanRes K 0 c i x = ridgeRes c i x := by
  simp [fanRes, ridgeRes]

lemma ridgeRes_sub (c : Fin 3) (i : ℤ) (x y : Vec 2) :
    ridgeRes c i x - ridgeRes c i y = dot2 (dirn c) (x - y) := by
  simp [ridgeRes, dot2, Fin.sum_univ_two]
  ring

lemma abs_dot2_dirn_le_two_norm (c : Fin 3) (h : Vec 2) :
    |dot2 (dirn c) h| ≤ 2 * ‖h‖ := by
  have h0 : |h 0| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm h 0
  have h1 : |h 1| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm h 1
  have hn : 0 ≤ ‖h‖ := norm_nonneg h
  have h3 : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  have h3nonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  fin_cases c
  · change |dot2 (dirn 0) h| ≤ 2 * ‖h‖
    simp [dot2, dirn, Fin.sum_univ_two]
    nlinarith
  · change |dot2 (dirn 1) h| ≤ 2 * ‖h‖
    have hc : dot2 (dirn 1) h = -(1 / 2) * h 0 + (Real.sqrt 3 / 2) * h 1 := by
      simp [dot2, dirn, Fin.sum_univ_two]
    rw [hc]
    have hd : |-(1 / 2) * h 0 + (Real.sqrt 3 / 2) * h 1| ≤
        (1 / 2) * |h 0| + (Real.sqrt 3 / 2) * |h 1| := by
      have ht := abs_add_le (-(1 / 2) * h 0) ((Real.sqrt 3 / 2) * h 1)
      have ha2 : |-(1 / 2 : ℝ)| = (1 / 2) := by norm_num
      have hb2 : |Real.sqrt 3 / 2| = Real.sqrt 3 / 2 := abs_of_nonneg (by positivity)
      calc |-(1 / 2) * h 0 + (Real.sqrt 3 / 2) * h 1|
          ≤ |-(1 / 2) * h 0| + |(Real.sqrt 3 / 2) * h 1| := ht
        _ = (1 / 2) * |h 0| + (Real.sqrt 3 / 2) * |h 1| := by
            rw [abs_mul, abs_mul, ha2, hb2]
    nlinarith
  · change |dot2 (dirn 2) h| ≤ 2 * ‖h‖
    have hc : dot2 (dirn 2) h = -(1 / 2) * h 0 + (-(Real.sqrt 3 / 2)) * h 1 := by
      simp [dot2, dirn, Fin.sum_univ_two]
    rw [hc]
    have hd : |-(1 / 2) * h 0 + (-(Real.sqrt 3 / 2)) * h 1| ≤
        (1 / 2) * |h 0| + (Real.sqrt 3 / 2) * |h 1| := by
      have ht := abs_add_le (-(1 / 2) * h 0) ((-(Real.sqrt 3 / 2)) * h 1)
      have ha2 : |-(1 / 2 : ℝ)| = (1 / 2) := by norm_num
      have hb2 : |-(Real.sqrt 3 / 2)| = Real.sqrt 3 / 2 := by
        rw [abs_neg]
        exact abs_of_nonneg (by positivity)
      calc |-(1 / 2) * h 0 + (-(Real.sqrt 3 / 2)) * h 1|
          ≤ |-(1 / 2) * h 0| + |(-(Real.sqrt 3 / 2)) * h 1| := ht
        _ = (1 / 2) * |h 0| + (Real.sqrt 3 / 2) * |h 1| := by
            rw [abs_mul, abs_mul, ha2, hb2]
    nlinarith

lemma ridge_mode_fan_eventually (K k : ℕ) (x0 : Vec 2)
    (h0 : IsNondegMode (ridgeSum k) x0) :
    ∀ᶠ δ in nhds (0 : ℝ), ∃ x : Vec 2,
      IsNondegMode (fanSum K δ k) x ∧
      ∀ p ∈ pref k, |fanRes K δ p.1 p.2 x - ridgeRes p.1 p.2 x0| < 1 / 50 := by
  classical
  let R : ℝ := 1 / 400
  have hR : 0 < R := by dsimp [R]; norm_num
  obtain ⟨hfcont, hconv2⟩ := fan_converges K k x0 R hR
  have h1 : ∀ η > 0, ∀ᶠ δ in nhds (0 : ℝ), ∀ x : Vec 2, dist x x0 ≤ R →
      ‖fderiv ℝ (fanSum K δ k) x - fderiv ℝ (ridgeSum k) x‖ ≤ η := by
    intro η hη
    filter_upwards [hconv2 η hη] with δ hδ
    exact hδ.1
  have h2 : ∀ η > 0, ∀ᶠ δ in nhds (0 : ℝ), ∀ x : Vec 2, dist x x0 ≤ R →
      ‖fderiv ℝ (fderiv ℝ (fanSum K δ k)) x -
        fderiv ℝ (fderiv ℝ (ridgeSum k)) x‖ ≤ η := by
    intro η hη
    filter_upwards [hconv2 η hη] with δ hδ
    exact hδ.2
  have hpers : ∀ r > 0, ∀ᶠ δ in nhds (0 : ℝ), ∃ x : Vec 2,
      IsNondegMode (fanSum K δ k) x ∧ dist x x0 < r :=
    mode_persists_of_c2_uniform (f := fun δ => fanSum K δ k) (f0 := ridgeSum k)
      (x0 := x0) (R := R) hR (ridgeSum_contDiff k) hfcont h0 h1 h2
  have hmodes : ∀ᶠ δ in nhds (0 : ℝ), ∃ x : Vec 2,
      IsNondegMode (fanSum K δ k) x ∧ dist x x0 < R := hpers R hR
  have hGcont : ∀ p : Fin 3 × ℤ, Continuous (fun z : ℝ × Vec 2 =>
      fanRes K z.1 p.1 p.2 z.2 - fanRes K 0 p.1 p.2 z.2) := by
    intro p
    have hcont := continuous_fanRes K p.1 p.2
    have h0cont : Continuous (fun z : ℝ × Vec 2 => fanRes K 0 p.1 p.2 z.2) := by
      have hcomp := hcont.comp (Continuous.prodMk (continuous_const : Continuous (fun _ : ℝ × Vec 2 => (0:ℝ))) continuous_snd)
      simpa [Function.comp_def] using hcomp
    exact hcont.sub h0cont
  have hev_res : ∀ᶠ δ in nhds (0 : ℝ), ∀ p ∈ pref k, ∀ x : Vec 2, dist x x0 ≤ R →
      |fanRes K δ p.1 p.2 x - fanRes K 0 p.1 p.2 x| ≤ 1 / 200 := by
    rw [Finset.eventually_all]
    intro p hp
    have h := fan_uniform_zero (G := fun δ x =>
        fanRes K δ p.1 p.2 x - fanRes K 0 p.1 p.2 x)
      (hGcont p) x0 R (by intro x hx; simp) (1 / 200) (by norm_num)
    filter_upwards [h] with δ hδ x hx
    simpa [Real.norm_eq_abs] using hδ x hx
  have hlin : ∀ p ∈ pref k, ∀ x : Vec 2, dist x x0 ≤ R →
      |fanRes K 0 p.1 p.2 x - ridgeRes p.1 p.2 x0| ≤ 1 / 200 := by
    intro p hp x hx
    have hfeq : fanRes K 0 p.1 p.2 x = ridgeRes p.1 p.2 x := fanRes_zero K p.1 p.2 x
    rw [hfeq]
    have hsub := ridgeRes_sub p.1 p.2 x x0
    rw [hsub]
    have hnorm := abs_dot2_dirn_le_two_norm p.1 (x - x0)
    have hdist : ‖x - x0‖ ≤ R := by
      rw [← dist_eq_norm]
      exact hx
    have hRval : 2 * R = 1 / 200 := by dsimp [R]; norm_num
    calc |dot2 (dirn p.1) (x - x0)|
        ≤ 2 * ‖x - x0‖ := hnorm
      _ ≤ 2 * R := mul_le_mul_of_nonneg_left hdist (by norm_num)
      _ = 1 / 200 := hRval
  have hboth := hmodes.and hev_res
  filter_upwards [hboth] with δ hδ
  obtain ⟨⟨x, hmode, hxdist⟩, hres⟩ := hδ
  have hxle : dist x x0 ≤ R := le_of_lt hxdist
  refine ⟨x, hmode, ?_⟩
  intro p hp
  have h1' := hres p hp x hxle
  have h2' := hlin p hp x hxle
  have htri : |fanRes K δ p.1 p.2 x - ridgeRes p.1 p.2 x0| < 1 / 50 := by
    have hdiff : fanRes K δ p.1 p.2 x - ridgeRes p.1 p.2 x0 =
        (fanRes K δ p.1 p.2 x - fanRes K 0 p.1 p.2 x) +
        (fanRes K 0 p.1 p.2 x - ridgeRes p.1 p.2 x0) := by ring
    rw [hdiff]
    have hle := abs_add_le (fanRes K δ p.1 p.2 x - fanRes K 0 p.1 p.2 x)
      (fanRes K 0 p.1 p.2 x - ridgeRes p.1 p.2 x0)
    linarith
  exact htri

end GmmUniversal
