module

public import Lemmas.Planar.Defs
public import Lemmas.Planar.RidgeDefs
public import Lemmas.Planar.List
public import Lemmas.Planar.RidgeDeriv
public import Lemmas.Planar.CrossGeom
public import Lemmas.Planar.TailSums
public import Lemmas.Planar.CrossAux7
public import Lemmas.Pang.Persist
public import Lemmas.Pang.ModeNbh
public import Mathlib

@[expose] public section

set_option autoImplicit false
open Filter
open scoped Topology

namespace GmmUniversal

noncomputable def eucSq (v : Vec 2) : ℝ := v 0 ^ 2 + v 1 ^ 2

noncomputable def eucNorm (v : Vec 2) : ℝ := Real.sqrt (eucSq v)

lemma eucSq_nonneg (v : Vec 2) : 0 ≤ eucSq v := by
  unfold eucSq
  positivity

lemma eucNorm_nonneg (v : Vec 2) : 0 ≤ eucNorm v := Real.sqrt_nonneg _

lemma eucNorm_sq (v : Vec 2) : eucNorm v ^ 2 = eucSq v := Real.sq_sqrt (eucSq_nonneg v)

lemma eucSq_eq_zero_iff (v : Vec 2) : eucSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have h0 : (v 0) ^ 2 = 0 := by
      have hsq1 : 0 ≤ (v 1) ^ 2 := sq_nonneg (v 1)
      have : eucSq v = (v 0) ^ 2 + (v 1) ^ 2 := rfl
      nlinarith
    have h1 : (v 1) ^ 2 = 0 := by
      have hsq0 : 0 ≤ (v 0) ^ 2 := sq_nonneg (v 0)
      have : eucSq v = (v 0) ^ 2 + (v 1) ^ 2 := rfl
      nlinarith
    have hz0 : v 0 = 0 := sq_eq_zero_iff.mp h0
    have hz1 : v 1 = 0 := sq_eq_zero_iff.mp h1
    funext i
    fin_cases i <;> assumption
  · intro h
    rw [h]
    unfold eucSq
    norm_num

lemma eucSq_smul (t : ℝ) (h : Vec 2) : eucSq (t • h) = t ^ 2 * eucSq h := by
  unfold eucSq
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma supNorm_le_eucNorm (v : Vec 2) : ‖v‖ ≤ eucNorm v := by
  have hsq : ‖v‖ ^ 2 ≤ eucSq v := by
    have h := norm_sq_le_sum_sq v
    have hsum : (∑ i : Fin 2, (v i) ^ 2) = eucSq v := by
      rw [Fin.sum_univ_two]
      rfl
    linarith
  calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
    _ ≤ Real.sqrt (eucSq v) := Real.sqrt_le_sqrt hsq
    _ = eucNorm v := rfl

lemma ridgeRes_sub_same (c : Fin 3) (m : ℤ) (x y : Vec 2) :
    ridgeRes c m x - ridgeRes c m y = dot2 (dirn c) (x - y) := by
  unfold ridgeRes
  rw [dot2_sub_right]
  ring

lemma abs_dot2_dirn_le (c : Fin 3) (h : Vec 2) :
    |dot2 (dirn c) h| ≤ eucNorm h := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : (dot2 (dirn c) h) ^ 2 ≤ eucSq h := by
    fin_cases c
    · change (dot2 (dirn 0) h) ^ 2 ≤ eucSq h
      have hc : dot2 (dirn 0) h = h 0 := by
        simp [dot2, dirn, Fin.sum_univ_two]
      rw [hc]
      unfold eucSq
      nlinarith [sq_nonneg (h 1)]
    · change (dot2 (dirn 1) h) ^ 2 ≤ eucSq h
      have hc : dot2 (dirn 1) h = -(1 / 2) * h 0 + (Real.sqrt 3 / 2) * h 1 := by
        simp [dot2, dirn, Fin.sum_univ_two]
      rw [hc]
      unfold eucSq
      nlinarith [h3, sq_nonneg ((Real.sqrt 3 / 2) * h 0 + (1 / 2) * h 1)]
    · change (dot2 (dirn 2) h) ^ 2 ≤ eucSq h
      have hc : dot2 (dirn 2) h = -(1 / 2) * h 0 + (-(Real.sqrt 3 / 2)) * h 1 := by
        simp [dot2, dirn, Fin.sum_univ_two]
      rw [hc]
      unfold eucSq
      nlinarith [h3, sq_nonneg ((Real.sqrt 3 / 2) * h 0 - (1 / 2) * h 1)]
  rw [← Real.sqrt_sq_eq_abs, eucNorm]
  exact Real.sqrt_le_sqrt hsq

lemma tri_center (i j l : ℤ) (hm : i + j + l = 0 ∨ i + j + l = -1) :
    ∃ p : Vec 2, ∃ σ : ℝ, |σ| = 9 / 10 ∧
      ridgeRes 0 i p = σ ∧ ridgeRes 1 j p = σ ∧ ridgeRes 2 l p = σ := by
  rcases hm with hm0 | hm1
  · let σ : ℝ := -9 / 10
    obtain ⟨p, hp, _⟩ := chart_bij 0 1 (by decide) i j σ σ
    refine ⟨p, σ, ?_, hp.1, hp.2, ?_⟩
    · dsimp [σ]; norm_num
    · have hthird := third_res_eq (c := 0) (c' := 1) (c'' := 2) (by decide) (by decide) (by decide)
        i j l p σ σ hp.1 hp.2
      rw [hthird]
      rw [hm0]
      dsimp [σ]
      push_cast
      norm_num [L0]
  · let σ : ℝ := 9 / 10
    obtain ⟨p, hp, _⟩ := chart_bij 0 1 (by decide) i j σ σ
    refine ⟨p, σ, ?_, hp.1, hp.2, ?_⟩
    · dsimp [σ]; norm_num
    · have hthird := third_res_eq (c := 0) (c' := 1) (c'' := 2) (by decide) (by decide) (by decide)
        i j l p σ σ hp.1 hp.2
      rw [hthird]
      rw [hm1]
      dsimp [σ]
      push_cast
      norm_num [L0]

lemma tri_psi_le {u : ℝ} (hu : |u| ≤ 47 / 50) :
    psiR u ≤ -((1 - (47 / 50) ^ 2) * (1 - (47 / 50) ^ 2 / 2)) := by
  have hu2 : u ^ 2 ≤ (47 / 50 : ℝ) ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg u, hu]
  have hb2lt : (47 / 50 : ℝ) ^ 2 < 1 := by norm_num
  have hcoef : u ^ 2 - 1 ≤ -(1 - (47 / 50 : ℝ) ^ 2) := by linarith
  have hcoef_nonpos : u ^ 2 - 1 ≤ 0 := by linarith
  have hgmin_le : 1 - (47 / 50 : ℝ) ^ 2 / 2 ≤ gf u := by
    have h1 : 1 - u ^ 2 / 2 ≤ Real.exp (-(u ^ 2 / 2)) := by
      have h := Real.add_one_le_exp (-(u ^ 2 / 2))
      linarith
    have h2 : 1 - (47 / 50 : ℝ) ^ 2 / 2 ≤ 1 - u ^ 2 / 2 := by linarith
    have hgoal : Real.exp (-(u ^ 2) / 2) = Real.exp (-(u ^ 2 / 2)) := by congr 1; ring
    rw [gf, hgoal]
    linarith
  have hgmin_nonneg : (0 : ℝ) ≤ 1 - (47 / 50 : ℝ) ^ 2 / 2 := by norm_num
  have hstep1 : (u ^ 2 - 1) * gf u ≤ (u ^ 2 - 1) * (1 - (47 / 50 : ℝ) ^ 2 / 2) :=
    mul_le_mul_of_nonpos_left hgmin_le hcoef_nonpos
  have hstep2 : (u ^ 2 - 1) * (1 - (47 / 50 : ℝ) ^ 2 / 2) ≤
      -(1 - (47 / 50 : ℝ) ^ 2) * (1 - (47 / 50 : ℝ) ^ 2 / 2) :=
    mul_le_mul_of_nonneg_right hcoef hgmin_nonneg
  unfold psiR
  linarith

lemma tri_family_sum_bound {k : ℕ} {c : Fin 3} {i : ℤ} {x : Vec 2} {u : ℝ}
    (hi : i ∈ ivs k c) (hres : ridgeRes c i x = u) (hu : |u| ≤ 47 / 50) :
    ∑ l ∈ ivs k c, psiR (ridgeRes c l x) ≤
      -((1 - (47 / 50) ^ 2) * (1 - (47 / 50) ^ 2 / 2)) + 2 / 799 := by
  let f : ℤ → ℝ := fun l => psiR (ridgeRes c l x)
  have hsplit : ∑ l ∈ ivs k c, f l =
      f i + ∑ l ∈ (ivs k c).filter (fun l => l ≠ i), f l := by
    have h := Finset.sum_filter_add_sum_filter_not (s := ivs k c) (p := fun l => l = i) (f := f)
    have hfilt : (ivs k c).filter (fun l => l = i) = {i} := by
      rw [Finset.filter_eq']
      simp [hi]
    rw [← h, hfilt, Finset.sum_singleton]
  have hf_i : f i = psiR u := by dsimp [f]; rw [hres]
  have htail : ∑ l ∈ (ivs k c).filter (fun l => l ≠ i), psiR (ridgeRes c l x) ≤ 2 / 799 :=
    same_fam_tail_sum_le (k := k) (c := c) (i := i) (x := x) (u := u) hres (by linarith [hu])
  have hactive := tri_psi_le hu
  have hrew : ∑ l ∈ ivs k c, psiR (ridgeRes c l x) =
      psiR u + ∑ l ∈ (ivs k c).filter (fun l => l ≠ i), psiR (ridgeRes c l x) := by
    have h1 : ∑ l ∈ ivs k c, psiR (ridgeRes c l x) = ∑ l ∈ ivs k c, f l := rfl
    have h2 : ∑ l ∈ (ivs k c).filter (fun l => l ≠ i), psiR (ridgeRes c l x) =
        ∑ l ∈ (ivs k c).filter (fun l => l ≠ i), f l := rfl
    rw [h1, h2, hsplit, hf_i]
  rw [hrew]
  linarith [hactive, htail]

lemma tri_hessian_bound {k : ℕ} {i j l : ℤ}
    (hi : i ∈ ivs k 0) (hj : j ∈ ivs k 1) (hl : l ∈ ivs k 2)
    (x v : Vec 2)
    (h0 : |ridgeRes 0 i x| ≤ 47 / 50)
    (h1 : |ridgeRes 1 j x| ≤ 47 / 50)
    (h2 : |ridgeRes 2 l x| ≤ 47 / 50) :
    (fderiv ℝ (fderiv ℝ (ridgeSum k)) x v) v ≤
      -(9 / 100) * (v 0 ^ 2 + v 1 ^ 2) := by
  classical
  have hres_sum : (fderiv ℝ (fderiv ℝ (ridgeSum k)) x v) v =
      ∑ p ∈ pref k, psiR (ridgeRes p.1 p.2 x) * (dot2 (dirn p.1) v) ^ 2 := by
    rw [ridgeSum_hessian_apply]
    refine Finset.sum_congr rfl ?_
    intro p hp
    unfold psiR
    ring
  rw [hres_sum]
  let Acoef : ℝ := (1 - (47 / 50) ^ 2) * (1 - (47 / 50) ^ 2 / 2)
  let Bcoef : ℝ := -Acoef + 2 / 799
  let F : Fin 3 → ℝ := fun c => ∑ m ∈ ivs k c, psiR (ridgeRes c m x) * (dot2 (dirn c) v) ^ 2
  have hfam_eq : ∑ p ∈ pref k, psiR (ridgeRes p.1 p.2 x) * (dot2 (dirn p.1) v) ^ 2 =
      F 0 + F 1 + F 2 := by
    have hrew : ∑ p ∈ pref k, psiR (ridgeRes p.1 p.2 x) * (dot2 (dirn p.1) v) ^ 2 =
        ∑ c : Fin 3, F c := by
      rw [sum_pref_eq k (fun p => psiR (ridgeRes p.1 p.2 x) * (dot2 (dirn p.1) v) ^ 2)]
    rw [hrew, Fin.sum_univ_three]
  rw [hfam_eq]
  have hF0 : F 0 ≤ Bcoef * (dot2 (dirn 0) v) ^ 2 := by
    have hsum := tri_family_sum_bound (k := k) (c := 0) (i := i) (x := x)
      (u := ridgeRes 0 i x) hi rfl h0
    have hEq : F 0 = (∑ m ∈ ivs k 0, psiR (ridgeRes 0 m x)) * (dot2 (dirn 0) v) ^ 2 := by
      dsimp [F]; rw [Finset.sum_mul]
    rw [hEq]
    exact mul_le_mul_of_nonneg_right (by simpa [Bcoef, Acoef] using hsum) (sq_nonneg _)
  have hF1 : F 1 ≤ Bcoef * (dot2 (dirn 1) v) ^ 2 := by
    have hsum := tri_family_sum_bound (k := k) (c := 1) (i := j) (x := x)
      (u := ridgeRes 1 j x) hj rfl h1
    have hEq : F 1 = (∑ m ∈ ivs k 1, psiR (ridgeRes 1 m x)) * (dot2 (dirn 1) v) ^ 2 := by
      dsimp [F]; rw [Finset.sum_mul]
    rw [hEq]
    exact mul_le_mul_of_nonneg_right (by simpa [Bcoef, Acoef] using hsum) (sq_nonneg _)
  have hF2 : F 2 ≤ Bcoef * (dot2 (dirn 2) v) ^ 2 := by
    have hsum := tri_family_sum_bound (k := k) (c := 2) (i := l) (x := x)
      (u := ridgeRes 2 l x) hl rfl h2
    have hEq : F 2 = (∑ m ∈ ivs k 2, psiR (ridgeRes 2 m x)) * (dot2 (dirn 2) v) ^ 2 := by
      dsimp [F]; rw [Finset.sum_mul]
    rw [hEq]
    exact mul_le_mul_of_nonneg_right (by simpa [Bcoef, Acoef] using hsum) (sq_nonneg _)
  have hsum_le : F 0 + F 1 + F 2 ≤
      Bcoef * ((dot2 (dirn 0) v) ^ 2 + (dot2 (dirn 1) v) ^ 2 + (dot2 (dirn 2) v) ^ 2) := by
    have hdist : Bcoef * ((dot2 (dirn 0) v) ^ 2 + (dot2 (dirn 1) v) ^ 2 + (dot2 (dirn 2) v) ^ 2) =
        Bcoef * (dot2 (dirn 0) v) ^ 2 + Bcoef * (dot2 (dirn 1) v) ^ 2 + Bcoef * (dot2 (dirn 2) v) ^ 2 := by ring
    rw [hdist]
    linarith [hF0, hF1, hF2]
  have hsumdots : (dot2 (dirn 0) v) ^ 2 + (dot2 (dirn 1) v) ^ 2 + (dot2 (dirn 2) v) ^ 2 =
      (3 / 2) * (v 0 ^ 2 + v 1 ^ 2) := by
    have h := frame_sqsum v
    rw [Fin.sum_univ_three] at h
    exact h
  have hcoef : Bcoef * (3 / 2) ≤ -(9 / 100) := by
    dsimp [Bcoef, Acoef]
    norm_num
  have hnonneg : 0 ≤ v 0 ^ 2 + v 1 ^ 2 := by positivity
  calc F 0 + F 1 + F 2
      ≤ Bcoef * ((dot2 (dirn 0) v) ^ 2 + (dot2 (dirn 1) v) ^ 2 + (dot2 (dirn 2) v) ^ 2) := hsum_le
    _ = Bcoef * ((3 / 2) * (v 0 ^ 2 + v 1 ^ 2)) := by rw [hsumdots]
    _ = (Bcoef * (3 / 2)) * (v 0 ^ 2 + v 1 ^ 2) := by ring
    _ ≤ -(9 / 100) * (v 0 ^ 2 + v 1 ^ 2) :=
        mul_le_mul_of_nonneg_right hcoef hnonneg

lemma tri_sum_fam_q {k : ℕ} {c : Fin 3} {i : ℤ} {x : Vec 2} {u : ℝ}
    (hi : i ∈ ivs k c) (hres : ridgeRes c i x = u) :
    ∑ m ∈ ivs k c, qR (ridgeRes c m x) = qR u +
      ∑ m ∈ (ivs k c).filter (fun m => m ≠ i), qR (ridgeRes c m x) := by
  have hsplit := sum_eq_at_add_filter (s := ivs k c) (i := i) hi (fun m => qR (ridgeRes c m x))
  have hfi : qR (ridgeRes c i x) = qR u := by rw [hres]
  rw [hsplit, hfi]

lemma tri_grad_bound {k : ℕ} {i j l : ℤ} {p : Vec 2} {σ : ℝ}
    (hi : i ∈ ivs k 0) (hj : j ∈ ivs k 1) (hl : l ∈ ivs k 2)
    (hp0 : ridgeRes 0 i p = σ) (hp1 : ridgeRes 1 j p = σ) (hp2 : ridgeRes 2 l p = σ)
    (hσ : |σ| ≤ 1) :
    ∀ h : Vec 2, |fderiv ℝ (ridgeSum k) p h| ≤ 3 * (5 / 8789) * eucNorm h := by
  intro h
  have hdotzero : dot2 (dirn 0) h + dot2 (dirn 1) h + dot2 (dirn 2) h = 0 := by
    simp [dot2, dirn, Fin.sum_univ_two]
    ring
  set t0 : ℝ := ∑ m ∈ (ivs k 0).filter (fun m => m ≠ i), qR (ridgeRes 0 m p)
  set t1 : ℝ := ∑ m ∈ (ivs k 1).filter (fun m => m ≠ j), qR (ridgeRes 1 m p)
  set t2 : ℝ := ∑ m ∈ (ivs k 2).filter (fun m => m ≠ l), qR (ridgeRes 2 m p)
  have ht0 : |t0| ≤ 5 / 8789 := by
    dsimp [t0]
    exact same_fam_tail_q_abs_sum (k := k) (c := 0) (i := i) (x := p) (u := σ) hp0 hσ
  have ht1 : |t1| ≤ 5 / 8789 := by
    dsimp [t1]
    exact same_fam_tail_q_abs_sum (k := k) (c := 1) (i := j) (x := p) (u := σ) hp1 hσ
  have ht2 : |t2| ≤ 5 / 8789 := by
    dsimp [t2]
    exact same_fam_tail_q_abs_sum (k := k) (c := 2) (i := l) (x := p) (u := σ) hp2 hσ
  have hS0 : ∑ m ∈ ivs k 0, qR (ridgeRes 0 m p) = qR σ + t0 := by
    have h := tri_sum_fam_q (k := k) (c := 0) (i := i) (x := p) (u := σ) hi hp0
    simpa [t0] using h
  have hS1 : ∑ m ∈ ivs k 1, qR (ridgeRes 1 m p) = qR σ + t1 := by
    have h := tri_sum_fam_q (k := k) (c := 1) (i := j) (x := p) (u := σ) hj hp1
    simpa [t1] using h
  have hS2 : ∑ m ∈ ivs k 2, qR (ridgeRes 2 m p) = qR σ + t2 := by
    have h := tri_sum_fam_q (k := k) (c := 2) (i := l) (x := p) (u := σ) hl hp2
    simpa [t2] using h
  have hderiv : fderiv ℝ (ridgeSum k) p h =
      -(t0 * dot2 (dirn 0) h + t1 * dot2 (dirn 1) h + t2 * dot2 (dirn 2) h) := by
    rw [ridgeSum_fderiv_apply]
    have hrew : ∑ p' ∈ pref k, -(ridgeRes p'.1 p'.2 p) * gf (ridgeRes p'.1 p'.2 p) * dot2 (dirn p'.1) h =
        ∑ p' ∈ pref k, -qR (ridgeRes p'.1 p'.2 p) * dot2 (dirn p'.1) h := by
      refine Finset.sum_congr rfl ?_
      intro p' hp'
      unfold qR
      ring
    rw [hrew]
    rw [sum_pref_eq k (fun p' => -qR (ridgeRes p'.1 p'.2 p) * dot2 (dirn p'.1) h)]
    have hstep : ∑ c : Fin 3, ∑ m ∈ ivs k c, -qR (ridgeRes c m p) * dot2 (dirn c) h =
        -∑ c : Fin 3, (∑ m ∈ ivs k c, qR (ridgeRes c m p)) * dot2 (dirn c) h := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro c hc
      calc ∑ m ∈ ivs k c, -qR (ridgeRes c m p) * dot2 (dirn c) h
          = ∑ m ∈ ivs k c, -(qR (ridgeRes c m p) * dot2 (dirn c) h) := by
              refine Finset.sum_congr rfl ?_
              intro m hm
              ring
        _ = -∑ m ∈ ivs k c, qR (ridgeRes c m p) * dot2 (dirn c) h := by
              rw [Finset.sum_neg_distrib]
        _ = -((∑ m ∈ ivs k c, qR (ridgeRes c m p)) * dot2 (dirn c) h) := by
              rw [← Finset.sum_mul]
    rw [hstep]
    rw [Fin.sum_univ_three, hS0, hS1, hS2]
    have hring : (qR σ + t0) * dot2 (dirn 0) h + (qR σ + t1) * dot2 (dirn 1) h +
        (qR σ + t2) * dot2 (dirn 2) h =
        qR σ * (dot2 (dirn 0) h + dot2 (dirn 1) h + dot2 (dirn 2) h) +
          (t0 * dot2 (dirn 0) h + t1 * dot2 (dirn 1) h + t2 * dot2 (dirn 2) h) := by ring
    rw [hring, hdotzero]
    ring
  rw [hderiv, abs_neg]
  set d0 : ℝ := dot2 (dirn 0) h
  set d1 : ℝ := dot2 (dirn 1) h
  set d2 : ℝ := dot2 (dirn 2) h
  have hb0 : |d0| ≤ eucNorm h := by dsimp [d0]; exact abs_dot2_dirn_le 0 h
  have hb1 : |d1| ≤ eucNorm h := by dsimp [d1]; exact abs_dot2_dirn_le 1 h
  have hb2 : |d2| ≤ eucNorm h := by dsimp [d2]; exact abs_dot2_dirn_le 2 h
  have hQ0 : (0 : ℝ) ≤ 5 / 8789 := by norm_num
  have hm0 : (5 / 8789) * |d0| ≤ (5 / 8789) * eucNorm h :=
    mul_le_mul_of_nonneg_left hb0 hQ0
  have hm1 : (5 / 8789) * |d1| ≤ (5 / 8789) * eucNorm h :=
    mul_le_mul_of_nonneg_left hb1 hQ0
  have hm2 : (5 / 8789) * |d2| ≤ (5 / 8789) * eucNorm h :=
    mul_le_mul_of_nonneg_left hb2 hQ0
  calc |t0 * d0 + t1 * d1 + t2 * d2|
      ≤ |t0 * d0| + |t1 * d1| + |t2 * d2| := by
        have h1 := abs_add_le (t0 * d0 + t1 * d1) (t2 * d2)
        have h2 := abs_add_le (t0 * d0) (t1 * d1)
        linarith
    _ = |t0| * |d0| + |t1| * |d1| + |t2| * |d2| := by rw [abs_mul, abs_mul, abs_mul]
    _ ≤ (5 / 8789) * |d0| + (5 / 8789) * |d1| + (5 / 8789) * |d2| := by
        have h0' : |t0| * |d0| ≤ (5 / 8789) * |d0| :=
          mul_le_mul_of_nonneg_right ht0 (abs_nonneg d0)
        have h1' : |t1| * |d1| ≤ (5 / 8789) * |d1| :=
          mul_le_mul_of_nonneg_right ht1 (abs_nonneg d1)
        have h2' : |t2| * |d2| ≤ (5 / 8789) * |d2| :=
          mul_le_mul_of_nonneg_right ht2 (abs_nonneg d2)
        linarith
    _ ≤ (5 / 8789) * eucNorm h + (5 / 8789) * eucNorm h + (5 / 8789) * eucNorm h :=
        by linarith [hm0, hm1, hm2]
    _ = 3 * (5 / 8789) * eucNorm h := by ring

lemma tri_same_fam_res_abs_ge_one {c : Fin 3} {i l : ℤ} {x : Vec 2} {u : ℝ}
    (hres : ridgeRes c i x = u) (hu : |u| ≤ 47 / 50) (hl : l ≠ i) :
    1 ≤ |ridgeRes c l x| := by
  rw [ridgeRes_same_family, hres]
  set m : ℤ := i - l with hmdef
  have hmne : m ≠ 0 := by dsimp [m]; omega
  have hmabs : (1 : ℝ) ≤ |(m : ℝ)| := int_abs_ge_one hmne
  have hL0pos : 0 < L0 := by unfold L0; norm_num
  have hL0m : |L0 * (m : ℝ)| = L0 * |(m : ℝ)| := by
    rw [abs_mul, abs_of_pos hL0pos]
  have htri : |L0 * (m : ℝ)| - |u| ≤ |u + L0 * (m : ℝ)| := by
    have h := abs_sub_abs_le_abs_sub (L0 * (m : ℝ)) (-u)
    have heq : L0 * (m : ℝ) - (-u) = u + L0 * (m : ℝ) := by ring
    rw [heq, abs_neg] at h
    exact h
  have hL0ge : L0 ≤ L0 * |(m : ℝ)| := by
    have h := mul_le_mul_of_nonneg_left hmabs (le_of_lt hL0pos)
    simpa using h
  rw [hL0m] at htri
  have hval : (1 : ℝ) ≤ L0 * |(m : ℝ)| - |u| := by
    unfold L0 at hL0ge
    unfold L0
    linarith
  linarith

lemma tri_ball_crit_persist {f : Vec 2 → ℝ} {p0 : Vec 2} {ρ c G : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c)
    (hf : Differentiable ℝ f) (hf2 : Differentiable ℝ (fderiv ℝ f))
    (hhess : ∀ x : Vec 2, eucNorm (x - p0) ≤ ρ → ∀ v : Vec 2,
      (fderiv ℝ (fderiv ℝ f) x v) v ≤ -c * eucSq v)
    (hgrad : ∀ h : Vec 2, |fderiv ℝ f p0 h| ≤ G * eucNorm h)
    (hsmall : G * ρ < c * ρ ^ 2 / 2) :
    ∃ p : Vec 2, eucNorm (p - p0) < ρ ∧ IsNondegMode f p := by
  haveI : ProperSpace (Vec 2) := FiniteDimensional.proper ℝ (Vec 2)
  let D : Set (Vec 2) := {x | eucSq (x - p0) ≤ ρ ^ 2}
  have hcont : Continuous (fun x : Vec 2 => eucSq (x - p0)) := by
    unfold eucSq
    have h0 : Continuous (fun x : Vec 2 => (x - p0) 0) :=
      (continuous_apply 0).sub (continuous_const : Continuous fun _ : Vec 2 => p0 0)
    have h1 : Continuous (fun x : Vec 2 => (x - p0) 1) :=
      (continuous_apply 1).sub (continuous_const : Continuous fun _ : Vec 2 => p0 1)
    exact (h0.pow 2).add (h1.pow 2)
  have hclosed : IsClosed D := by
    have h : IsClosed {x : Vec 2 | eucSq (x - p0) ≤ ρ ^ 2} :=
      isClosed_le hcont continuous_const
    simpa [D] using h
  have hsub : D ⊆ Metric.closedBall p0 ρ := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsup := supNorm_le_eucNorm (x - p0)
    have heuc : eucNorm (x - p0) ≤ ρ := by
      unfold eucNorm
      calc Real.sqrt (eucSq (x - p0)) ≤ Real.sqrt (ρ ^ 2) := Real.sqrt_le_sqrt hx
        _ = ρ := Real.sqrt_sq hρ.le
    linarith
  have hDcompact : IsCompact D :=
    (ProperSpace.isCompact_closedBall p0 ρ).of_isClosed_subset hclosed hsub
  have hp0D : p0 ∈ D := by
    dsimp [D]
    have h0 : eucSq (p0 - p0) = 0 := by
      have hz : p0 - p0 = (0 : Vec 2) := sub_self _
      rw [hz]
      unfold eucSq
      norm_num
    rw [h0]
    positivity
  have hDnonempty : D.Nonempty := ⟨p0, hp0D⟩
  obtain ⟨p, hpD, hpmax⟩ := hDcompact.exists_isMaxOn hDnonempty hf.continuous.continuousOn
  have hpD' : eucSq (p - p0) ≤ ρ ^ 2 := hpD
  have hpint : eucNorm (p - p0) < ρ := by
    by_contra hnot
    push Not at hnot
    have hge : ρ ^ 2 ≤ eucSq (p - p0) := by
      have hsq := eucNorm_sq (p - p0)
      have hnn := eucNorm_nonneg (p - p0)
      nlinarith
    have hpeqSq : eucSq (p - p0) = ρ ^ 2 := le_antisymm hpD' hge
    let h : Vec 2 := p - p0
    have hhSq : eucSq h = ρ ^ 2 := hpeqSq
    have hhnorm : eucNorm h = ρ := by
      have hsq := eucNorm_sq h
      have hnn := eucNorm_nonneg h
      nlinarith [hρ, hsq]
    have hline_cont : ∀ t ∈ Set.Icc (0 : ℝ) 1, eucNorm (p0 + t • h - p0) ≤ ρ := by
      intro t ht
      have hsubeq : p0 + t • h - p0 = t • h := by abel
      rw [hsubeq]
      have hsqle : eucSq (t • h) ≤ ρ ^ 2 := by
        rw [eucSq_smul, hhSq]
        have ht2 : t ^ 2 ≤ 1 := by
          have ht0 := ht.1
          have ht1 := ht.2
          nlinarith
        have hr2 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
        calc t ^ 2 * ρ ^ 2 ≤ 1 * ρ ^ 2 := mul_le_mul_of_nonneg_right ht2 hr2
          _ = ρ ^ 2 := one_mul _
      unfold eucNorm
      calc Real.sqrt (eucSq (t • h)) ≤ Real.sqrt (ρ ^ 2) := Real.sqrt_le_sqrt hsqle
        _ = ρ := Real.sqrt_sq hρ.le
    have hgdiff : Differentiable ℝ (fun t : ℝ => f (p0 + t • h)) := by
      intro t
      exact (hasDerivAt_line f hf p0 h t).differentiableAt
    have hg_eq : deriv (fun t : ℝ => f (p0 + t • h)) =
        fun t : ℝ => fderiv ℝ f (p0 + t • h) h := by
      funext t
      exact (hasDerivAt_line f hf p0 h t).deriv
    have hg2diff : Differentiable ℝ (deriv (fun t : ℝ => f (p0 + t • h))) := by
      rw [hg_eq]
      intro t
      exact (hasDerivAt_line_grad f hf2 p0 h t).differentiableAt
    have hC : |deriv (fun t : ℝ => f (p0 + t • h)) 0| ≤ G * ρ := by
      rw [hg_eq]
      have h0 : p0 + (0 : ℝ) • h = p0 := by simp
      change |fderiv ℝ f (p0 + (0 : ℝ) • h) h| ≤ G * ρ
      rw [h0, ← hhnorm]
      exact hgrad h
    have hg2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        deriv (deriv (fun s : ℝ => f (p0 + s • h))) t ≤ -(c * ρ ^ 2) := by
      intro t ht
      rw [line_second_deriv f hf hf2 p0 h t]
      have hmem := hline_cont t ht
      have hb := hhess (p0 + t • h) hmem h
      rw [hhSq] at hb
      linarith [hb]
    have hdrop := one_dim_drop hgdiff hg2diff hC hg2
    have hx1 : p0 + h = p := by
      funext i
      simp [h]
    have hp_lt : f p < f p0 := by
      have hdrop' : f p ≤ f p0 + G * ρ - (c * ρ ^ 2) / 2 := by
        simpa [hx1] using hdrop
      linarith
    have hle : f p0 ≤ f p := hpmax hp0D
    linarith
  let U : Set (Vec 2) := {x | eucNorm (x - p0) < ρ}
  have hUopen : IsOpen U := by
    have hcontN : Continuous (fun x : Vec 2 => eucNorm (x - p0)) := by
      unfold eucNorm
      exact Real.continuous_sqrt.comp hcont
    exact isOpen_Iio.preimage hcontN
  have hpU : p ∈ U := hpint
  have hUs : U ⊆ D := by
    intro x hx
    have hxle : eucNorm (x - p0) ≤ ρ := le_of_lt hx
    have hsq : eucSq (x - p0) = eucNorm (x - p0) ^ 2 := (eucNorm_sq (x - p0)).symm
    have hsqle : eucNorm (x - p0) ^ 2 ≤ ρ ^ 2 := by
      have hnn := eucNorm_nonneg (x - p0)
      nlinarith
    show eucSq (x - p0) ≤ ρ ^ 2
    rw [hsq]
    exact hsqle
  have hD_nhds : D ∈ 𝓝 p := mem_of_superset (hUopen.mem_nhds hpU) hUs
  have hlocal : IsLocalMax f p := by
    rw [IsLocalMax]
    filter_upwards [hD_nhds] with y hy
    exact hpmax hy
  refine ⟨p, hpint, hf p, hlocal.fderiv_eq_zero, hf2 p, ?_⟩
  intro v hv
  have hmemD : eucNorm (p - p0) ≤ ρ := le_of_lt hpint
  have hb := hhess p hmemD v
  have hne0 : eucSq v ≠ 0 := by
    intro hz
    exact hv ((eucSq_eq_zero_iff v).mp hz)
  have hpos : 0 < eucSq v := lt_of_le_of_ne (eucSq_nonneg v) (Ne.symm hne0)
  have hneg : -c * eucSq v < 0 := by
    have := mul_pos hc hpos
    nlinarith
  linarith

theorem triangle_region_modes (k : ℕ) (i j l : ℤ)
    (hi : i ∈ ivs k 0) (hj : j ∈ ivs k 1) (hl : l ∈ ivs k 2)
    (hm : i + j + l = 0 ∨ i + j + l = -1) :
    ∃ x : Vec 2, IsNondegMode (ridgeSum k) x ∧
      |ridgeRes 0 i x| ≤ 47 / 50 ∧ |ridgeRes 1 j x| ≤ 47 / 50 ∧ |ridgeRes 2 l x| ≤ 47 / 50 ∧
      ∀ (p : Fin 3 × ℤ), p ∈ pref k →
        p ≠ (0, i) → p ≠ (1, j) → p ≠ (2, l) → 1 ≤ |ridgeRes p.1 p.2 x| := by
  classical
  obtain ⟨p, σ, hσabs, hp0, hp1, hp2⟩ := tri_center i j l hm
  have hσle : |σ| ≤ 1 := by linarith [hσabs]
  let ρ : ℝ := 1 / 25
  let c : ℝ := 9 / 100
  let Q : ℝ := 5 / 8789
  let G : ℝ := 3 * Q
  have hρ : 0 < ρ := by dsimp [ρ]; norm_num
  have hc : 0 < c := by dsimp [c]; norm_num
  have hf : Differentiable ℝ (ridgeSum k) := (ridgeSum_contDiff k).differentiable (by norm_num)
  have hf2 : Differentiable ℝ (fderiv ℝ (ridgeSum k)) := by
    have hh : ContDiff ℝ (1 : WithTop ℕ∞) (fderiv ℝ (ridgeSum k)) :=
      (ridgeSum_contDiff k).fderiv_right (m := 1) (by norm_num)
    exact hh.differentiable (by norm_num)
  have hgrad : ∀ h : Vec 2, |fderiv ℝ (ridgeSum k) p h| ≤ G * eucNorm h := by
    intro h
    have hg := tri_grad_bound (k := k) hi hj hl hp0 hp1 hp2 hσle h
    simpa [G, Q] using hg
  have hmargin : ∀ (c' : Fin 3) (idx : ℤ) (y : Vec 2),
      ridgeRes c' idx p = σ → eucNorm (y - p) ≤ ρ →
        |ridgeRes c' idx y| ≤ 47 / 50 := by
    intro c' idx y hp' hy
    have hdiff : |ridgeRes c' idx y - σ| ≤ ρ := by
      rw [← hp', ridgeRes_sub_same c' idx y p]
      calc |dot2 (dirn c') (y - p)| ≤ eucNorm (y - p) := abs_dot2_dirn_le c' (y - p)
        _ ≤ ρ := hy
    have htri : |ridgeRes c' idx y| ≤ |ridgeRes c' idx y - σ| + |σ| := by
      have h := abs_add_le (ridgeRes c' idx y - σ) σ
      have hsum : ridgeRes c' idx y - σ + σ = ridgeRes c' idx y := by ring
      simpa [hsum] using h
    have hval : |ridgeRes c' idx y - σ| + |σ| ≤ ρ + 9 / 10 :=
      add_le_add hdiff (le_of_eq hσabs)
    have hnum : ρ + 9 / 10 = 47 / 50 := by dsimp [ρ]; norm_num
    linarith
  have hhess : ∀ x : Vec 2, eucNorm (x - p) ≤ ρ → ∀ v : Vec 2,
      (fderiv ℝ (fderiv ℝ (ridgeSum k)) x v) v ≤ -c * eucSq v := by
    intro x hx v
    have hr0 := hmargin 0 i x hp0 hx
    have hr1 := hmargin 1 j x hp1 hx
    have hr2 := hmargin 2 l x hp2 hx
    have hb := tri_hessian_bound (k := k) hi hj hl x v hr0 hr1 hr2
    simpa [c, eucSq] using hb
  have hsmall : G * ρ < c * ρ ^ 2 / 2 := by
    dsimp [G, Q, c, ρ]
    norm_num
  obtain ⟨x, hxdist, hmode⟩ :=
    tri_ball_crit_persist (f := ridgeSum k) (p0 := p) (ρ := ρ) (c := c) (G := G)
      hρ hc hf hf2 hhess hgrad hsmall
  have hxle0 : |ridgeRes 0 i x| ≤ 47 / 50 := hmargin 0 i x hp0 (le_of_lt hxdist)
  have hxle1 : |ridgeRes 1 j x| ≤ 47 / 50 := hmargin 1 j x hp1 (le_of_lt hxdist)
  have hxle2 : |ridgeRes 2 l x| ≤ 47 / 50 := hmargin 2 l x hp2 (le_of_lt hxdist)
  refine ⟨x, hmode, hxle0, hxle1, hxle2, ?_⟩
  intro p' hp' hne0 hne1 hne2
  rcases p' with ⟨c', m'⟩
  fin_cases c'
  · have hmne : m' ≠ i := by
      intro h
      exact hne0 (by simp [h])
    exact tri_same_fam_res_abs_ge_one (c := 0) (i := i) (l := m') (x := x)
      (u := ridgeRes 0 i x) rfl hxle0 hmne
  · have hmne : m' ≠ j := by
      intro h
      exact hne1 (by simp [h])
    exact tri_same_fam_res_abs_ge_one (c := 1) (i := j) (l := m') (x := x)
      (u := ridgeRes 1 j x) rfl hxle1 hmne
  · have hmne : m' ≠ l := by
      intro h
      exact hne2 (by simp [h])
    exact tri_same_fam_res_abs_ge_one (c := 2) (i := l) (l := m') (x := x)
      (u := ridgeRes 2 l x) rfl hxle2 hmne

end GmmUniversal
