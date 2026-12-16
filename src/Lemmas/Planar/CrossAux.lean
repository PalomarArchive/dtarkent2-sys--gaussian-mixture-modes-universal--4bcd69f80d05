module

public import Lemmas.Planar.Defs
public import Lemmas.Planar.RidgeDefs
public import Lemmas.Planar.List
public import Lemmas.Planar.RidgeDeriv
public import Lemmas.Planar.CrossGeom
public import Lemmas.Planar.TailSums
public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace GmmUniversal

lemma dot2_add_right (u v w : Vec 2) : dot2 u (v + w) = dot2 u v + dot2 u w := by simp [dot2, Finset.sum_add_distrib, mul_add]
lemma dot2_sub_right (u v w : Vec 2) : dot2 u (v - w) = dot2 u v - dot2 u w := by simp [dot2, Finset.sum_sub_distrib, mul_sub]
lemma dot2_smul_right (a : ℝ) (u v : Vec 2) : dot2 u (a • v) = a * dot2 u v := by simp [dot2]; ring
lemma dot2_neg_right (u v : Vec 2) : dot2 u (-v) = - dot2 u v := by simp [dot2, Finset.sum_neg_distrib, mul_neg]

lemma sum_pref_eq (k : ℕ) (f : Fin 3 × ℤ → ℝ) :
    ∑ p ∈ pref k, f p = ∑ c : Fin 3, ∑ i ∈ ivs k c, f (c, i) := by
  unfold pref
  rw [Finset.sum_biUnion ?_]
  · refine Finset.sum_congr rfl ?_
    intro c hc
    refine Finset.sum_image ?_
    intro a ha b hb h
    exact (Prod.mk.inj h).2
  · intro c hc c' hc' hne
    change Disjoint ((ivs k c).image (fun i => (c, i))) ((ivs k c').image (fun i => (c', i)))
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [Finset.mem_image] at hp hp'
    obtain ⟨a, ha, rfl⟩ := hp
    obtain ⟨b, hb, h⟩ := hp'
    simp only [Prod.mk.injEq] at h
    exact hne h.1.symm

lemma exists_third (c c' : Fin 3) (hc : c ≠ c') :
    ∃ c'' : Fin 3, c'' ≠ c ∧ c'' ≠ c' := by
  fin_cases c <;> fin_cases c' <;> simp at hc
  all_goals decide

lemma sum_fin3_three (c c' c'' : Fin 3) (hc : c ≠ c')
    (h1 : c'' ≠ c) (h2 : c'' ≠ c') (F : Fin 3 → ℝ) :
    ∑ x : Fin 3, F x = F c + F c' + F c'' := by
  fin_cases c <;> fin_cases c' <;> fin_cases c'' <;> simp at hc h1 h2
  all_goals
    simp [Fin.sum_univ_three]
    try ring

structure CrossChart (c c' : Fin 3) (i j : ℤ) where
  p00 : Vec 2
  pu : Vec 2
  pv : Vec 2
  h00c : ridgeRes c i p00 = 0
  h00c' : ridgeRes c' j p00 = 0
  h10c : ridgeRes c i pu = 1
  h10c' : ridgeRes c' j pu = 0
  h01c : ridgeRes c i pv = 0
  h01c' : ridgeRes c' j pv = 1

noncomputable def crossChart (c c' : Fin 3) (hc : c ≠ c') (i j : ℤ) :
    CrossChart c c' i j := by
  classical
  have h00 : ∃ x : Vec 2, ridgeRes c i x = 0 ∧ ridgeRes c' j x = 0 := by
    rcases chart_bij c c' hc i j 0 0 with ⟨x, hx, _⟩
    exact ⟨x, hx⟩
  have h10 : ∃ x : Vec 2, ridgeRes c i x = 1 ∧ ridgeRes c' j x = 0 := by
    rcases chart_bij c c' hc i j 1 0 with ⟨x, hx, _⟩
    exact ⟨x, hx⟩
  have h01 : ∃ x : Vec 2, ridgeRes c i x = 0 ∧ ridgeRes c' j x = 1 := by
    rcases chart_bij c c' hc i j 0 1 with ⟨x, hx, _⟩
    exact ⟨x, hx⟩
  let p00 : Vec 2 := Classical.choose h00
  have hp00 : ridgeRes c i p00 = 0 ∧ ridgeRes c' j p00 = 0 := Classical.choose_spec h00
  let pu : Vec 2 := Classical.choose h10
  have hpu : ridgeRes c i pu = 1 ∧ ridgeRes c' j pu = 0 := Classical.choose_spec h10
  let pv : Vec 2 := Classical.choose h01
  have hpv : ridgeRes c i pv = 0 ∧ ridgeRes c' j pv = 1 := Classical.choose_spec h01
  exact ⟨p00, pu, pv, hp00.1, hp00.2, hpu.1, hpu.2, hpv.1, hpv.2⟩

noncomputable def CrossChart.pt {c c' : Fin 3} {i j : ℤ} (ch : CrossChart c c' i j)
    (y : Vec 2) : Vec 2 :=
  ch.p00 + y 0 • (ch.pu - ch.p00) + y 1 • (ch.pv - ch.p00)

lemma dot2_of_res_zero {c : Fin 3} {i : ℤ} {x : Vec 2}
    (h : ridgeRes c i x = 0) : dot2 (dirn c) x = ridgeOff c i := by
  unfold ridgeRes at h
  linarith

lemma dot2_of_res_one {c : Fin 3} {i : ℤ} {x : Vec 2}
    (h : ridgeRes c i x = 1) : dot2 (dirn c) x = ridgeOff c i + 1 := by
  unfold ridgeRes at h
  linarith

lemma CrossChart.pt_res_c {c c' : Fin 3} {i j : ℤ} (ch : CrossChart c c' i j)
    (y : Vec 2) : ridgeRes c i (ch.pt y) = y 0 := by
  have hlin : dot2 (dirn c) (ch.pt y) =
      dot2 (dirn c) ch.p00 + y 0 * (dot2 (dirn c) ch.pu - dot2 (dirn c) ch.p00) +
        y 1 * (dot2 (dirn c) ch.pv - dot2 (dirn c) ch.p00) := by
    unfold CrossChart.pt
    rw [dot2_add_right, dot2_add_right, dot2_smul_right, dot2_smul_right, dot2_sub_right, dot2_sub_right]
  have h0 : dot2 (dirn c) ch.p00 = ridgeOff c i := dot2_of_res_zero ch.h00c
  have h1 : dot2 (dirn c) ch.pu = ridgeOff c i + 1 := dot2_of_res_one ch.h10c
  have h2 : dot2 (dirn c) ch.pv = ridgeOff c i := dot2_of_res_zero ch.h01c
  rw [h0, h1, h2] at hlin
  unfold ridgeRes
  rw [hlin]
  ring

lemma CrossChart.pt_res_c' {c c' : Fin 3} {i j : ℤ} (ch : CrossChart c c' i j)
    (y : Vec 2) : ridgeRes c' j (ch.pt y) = y 1 := by
  have hlin : dot2 (dirn c') (ch.pt y) =
      dot2 (dirn c') ch.p00 + y 0 * (dot2 (dirn c') ch.pu - dot2 (dirn c') ch.p00) +
        y 1 * (dot2 (dirn c') ch.pv - dot2 (dirn c') ch.p00) := by
    unfold CrossChart.pt
    rw [dot2_add_right, dot2_add_right, dot2_smul_right, dot2_smul_right, dot2_sub_right, dot2_sub_right]
  have h0 : dot2 (dirn c') ch.p00 = ridgeOff c' j := dot2_of_res_zero ch.h00c'
  have h1 : dot2 (dirn c') ch.pu = ridgeOff c' j := dot2_of_res_zero ch.h10c'
  have h2 : dot2 (dirn c') ch.pv = ridgeOff c' j + 1 := dot2_of_res_one ch.h01c'
  rw [h0, h1, h2] at hlin
  unfold ridgeRes
  rw [hlin]
  ring

lemma ridgeRes_same_family (c : Fin 3) (i l : ℤ) (x : Vec 2) :
    ridgeRes c l x = ridgeRes c i x + L0 * (((i - l : ℤ) : ℝ)) := by
  unfold ridgeRes ridgeOff
  push_cast
  ring

lemma third_dirn (c c' c'' : Fin 3) (hc : c ≠ c') (h1 : c'' ≠ c) (h2 : c'' ≠ c') :
    dirn c'' = -(dirn c + dirn c') := by
  funext kk
  have hk : dirn 0 kk + dirn 1 kk + dirn 2 kk = 0 := by
    have h := congrFun frame_sum_zero kk
    simpa [Fin.sum_univ_three, Pi.add_apply] using h
  fin_cases kk <;> fin_cases c <;> fin_cases c' <;> fin_cases c'' <;> simp at hc h1 h2
  all_goals (simp [dirn] at hk ⊢; try linarith)

lemma ridgeOff_sum_third {c c' c'' : Fin 3} (hc : c ≠ c') (h1 : c'' ≠ c) (h2 : c'' ≠ c')
    (i j l : ℤ) :
    ridgeOff c i + ridgeOff c' j + ridgeOff c'' l = L0 * (((i + j + l : ℤ) : ℝ) + 1 / 2) := by
  fin_cases c <;> fin_cases c' <;> fin_cases c'' <;> simp at hc h1 h2
  all_goals (simp [ridgeOff]; push_cast; ring)

lemma dot2_neg_left (u v : Vec 2) : dot2 (-u) v = - dot2 u v := by
  simp [dot2, Finset.sum_neg_distrib, neg_mul]

lemma dot2_add_left (u v w : Vec 2) : dot2 (u + v) w = dot2 u w + dot2 v w := by
  simp [dot2, Finset.sum_add_distrib, add_mul]

lemma third_res_eq {c c' c'' : Fin 3} (hc : c ≠ c') (h1 : c'' ≠ c) (h2 : c'' ≠ c')
    (i j l : ℤ) (x : Vec 2) (u v : ℝ)
    (huc : ridgeRes c i x = u) (hvc : ridgeRes c' j x = v) :
    ridgeRes c'' l x = -L0 * (((i + j + l : ℤ) : ℝ) + 1 / 2) - (u + v) := by
  have hdir := third_dirn c c' c'' hc h1 h2
  have hdot : dot2 (dirn c'') x = -(dot2 (dirn c) x + dot2 (dirn c') x) := by
    rw [hdir, dot2_neg_left, dot2_add_left]
  have hdotc : dot2 (dirn c) x = ridgeOff c i + u := by unfold ridgeRes at huc; linarith
  have hdotc' : dot2 (dirn c') x = ridgeOff c' j + v := by unfold ridgeRes at hvc; linarith
  have hoff := ridgeOff_sum_third hc h1 h2 i j l
  unfold ridgeRes
  rw [hdot, hdotc, hdotc']
  linarith

noncomputable def psiR (t : ℝ) : ℝ := (t ^ 2 - 1) * gf t
noncomputable def qR (t : ℝ) : ℝ := t * gf t

lemma gf_neg (t : ℝ) : gf (-t) = gf t := by unfold gf; ring_nf
lemma qR_neg (t : ℝ) : qR (-t) = - qR t := by unfold qR; rw [gf_neg]; ring
lemma psiR_neg (t : ℝ) : psiR (-t) = psiR t := by unfold psiR; rw [gf_neg]; ring

lemma psiR_hasDerivAt (s : ℝ) : HasDerivAt psiR ((3 * s - s ^ 3) * gf s) s := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 - 1) (2 * s) s := by
    have h := (hasDerivAt_pow 2 s).sub_const 1
    convert h using 1
    ring
  have h2 := h1.mul (gf_hasDerivAt s)
  convert h2 using 1
  · ext t
    simp [psiR]
  · ring

lemma qR_hasDerivAt (s : ℝ) : HasDerivAt qR ((1 - s ^ 2) * gf s) s := by
  have h1 : HasDerivAt (fun t : ℝ => t) (1 : ℝ) s := hasDerivAt_id s
  have h2 := h1.mul (gf_hasDerivAt s)
  convert h2 using 1
  · ext t
    simp [qR]
  · ring

lemma psiR_antitone : AntitoneOn psiR (Set.Ici (2 : ℝ)) := by
  have hdiff : Differentiable ℝ psiR := fun t => (psiR_hasDerivAt t).differentiableAt
  apply antitoneOn_of_deriv_nonpos (convex_Ici (2 : ℝ))
  · exact hdiff.continuous.continuousOn
  · exact hdiff.differentiableOn
  · intro t ht
    have ht2 : (2 : ℝ) < t := by simpa [interior_Ici] using ht
    rw [(psiR_hasDerivAt t).deriv]
    have hgfpos : 0 < gf t := Real.exp_pos _
    have hcoef : 3 * t - t ^ 3 ≤ 0 := by nlinarith [ht2, sq_nonneg t]
    exact mul_nonpos_of_nonpos_of_nonneg hcoef (le_of_lt hgfpos)

lemma qR_antitone : AntitoneOn qR (Set.Ici (2 : ℝ)) := by
  have hdiff : Differentiable ℝ qR := fun t => (qR_hasDerivAt t).differentiableAt
  apply antitoneOn_of_deriv_nonpos (convex_Ici (2 : ℝ))
  · exact hdiff.continuous.continuousOn
  · exact hdiff.differentiableOn
  · intro t ht
    have ht2 : (2 : ℝ) < t := by simpa [interior_Ici] using ht
    rw [(qR_hasDerivAt t).deriv]
    have hgfpos : 0 < gf t := Real.exp_pos _
    have hcoef : 1 - t ^ 2 ≤ 0 := by nlinarith
    exact mul_nonpos_of_nonpos_of_nonneg hcoef (le_of_lt hgfpos)

lemma psiR_abs_le_of_ge_two {T c : ℝ} (hc : 2 ≤ c) (hT : c ≤ |T|) : |psiR T| ≤ psiR c := by
  have hTge2 : 2 ≤ |T| := le_trans hc hT
  have hT2 : 1 ≤ T ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg T, hTge2]
  have hpos : 0 ≤ psiR T := by unfold psiR; exact mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _))
  rw [abs_of_nonneg hpos]
  have hTeq : psiR T = psiR |T| := by
    unfold psiR
    rw [← sq_abs T]
    congr 1
    unfold gf
    congr 1
    rw [sq_abs]
  rw [hTeq]
  exact psiR_antitone hc hTge2 hT

lemma qR_abs_le_of_ge_two {T c : ℝ} (hc : 2 ≤ c) (hT : c ≤ |T|) : |qR T| ≤ qR c := by
  have hTge2 : 2 ≤ |T| := le_trans hc hT
  have hTeq : |qR T| = qR |T| := by
    unfold qR
    rw [abs_mul, abs_of_pos (show 0 < gf T from Real.exp_pos _)]
    congr 1
    unfold gf
    congr 1
    rw [sq_abs]
  rw [hTeq]
  exact qR_antitone hc hTge2 hT

lemma exp_neg_le_inv_psum {x S : ℝ} (hx : 0 ≤ x) {n : ℕ}
    (hS : S ≤ ∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ)) (hSpos : 0 < S) :
    Real.exp (-x) ≤ S⁻¹ := by
  have hexp : S ≤ Real.exp x := le_trans hS (Real.sum_le_exp_of_nonneg hx n)
  rw [Real.exp_neg]
  exact inv_anti₀ hSpos hexp

lemma exp_neg_13689_5000_le_inv : Real.exp (-(13689 / 5000 : ℝ)) ≤ (153 / 10 : ℝ)⁻¹ := by
  apply exp_neg_le_inv_psum (x := (13689 / 5000 : ℝ)) (S := (153 / 10 : ℝ)) (n := 8)
  · norm_num
  · norm_num [Finset.sum_range_succ, Nat.factorial]
  · norm_num

lemma exp_neg_729_200_le_inv : Real.exp (-(729 / 200 : ℝ)) ≤ (3775 / 100 : ℝ)⁻¹ := by
  apply exp_neg_le_inv_psum (x := (729 / 200 : ℝ)) (S := (3775 / 100 : ℝ)) (n := 9)
  · norm_num
  · norm_num [Finset.sum_range_succ, Nat.factorial]
  · norm_num

lemma gf_at_117_le : gf (117 / 50 : ℝ) ≤ (153 / 10 : ℝ)⁻¹ := by
  have h := exp_neg_13689_5000_le_inv
  have harg : -((117 / 50 : ℝ) ^ 2) / 2 = -(13689 / 5000 : ℝ) := by norm_num
  unfold gf
  rw [harg]
  exact h

lemma gf_at_27_le : gf (27 / 10 : ℝ) ≤ (3775 / 100 : ℝ)⁻¹ := by
  have h := exp_neg_729_200_le_inv
  have harg : -((27 / 10 : ℝ) ^ 2) / 2 = -(729 / 200 : ℝ) := by norm_num
  unfold gf
  rw [harg]
  exact h

lemma psiR_at_117_le : psiR (117 / 50 : ℝ) ≤ 3 / 10 := by
  have hgf := gf_at_117_le
  have hcoef : 0 ≤ (117 / 50 : ℝ) ^ 2 - 1 := by norm_num
  have hmul := mul_le_mul_of_nonneg_left hgf hcoef
  have hnum : ((117 / 50 : ℝ) ^ 2 - 1) * (153 / 10 : ℝ)⁻¹ ≤ 3 / 10 := by norm_num
  unfold psiR
  linarith

lemma psiR_at_27_le : psiR (27 / 10 : ℝ) ≤ 1 / 6 := by
  have hgf := gf_at_27_le
  have hcoef : 0 ≤ (27 / 10 : ℝ) ^ 2 - 1 := by norm_num
  have hmul := mul_le_mul_of_nonneg_left hgf hcoef
  have hnum : ((27 / 10 : ℝ) ^ 2 - 1) * (3775 / 100 : ℝ)⁻¹ ≤ 1 / 6 := by norm_num
  unfold psiR
  linarith

lemma qR_at_117_le : qR (117 / 50 : ℝ) ≤ 153 / 1000 := by
  have hgf := gf_at_117_le
  have hcoef : (0 : ℝ) ≤ 117 / 50 := by norm_num
  have hmul := mul_le_mul_of_nonneg_left hgf hcoef
  have hnum : (117 / 50 : ℝ) * (153 / 10 : ℝ)⁻¹ ≤ 153 / 1000 := by norm_num
  unfold qR
  linarith

lemma psiR_abs_le_117 {T : ℝ} (hT : 117 / 50 ≤ |T|) : |psiR T| ≤ 3 / 10 :=
  le_trans (psiR_abs_le_of_ge_two (by norm_num) hT) psiR_at_117_le

lemma psiR_abs_le_27 {T : ℝ} (hT : 27 / 10 ≤ |T|) : |psiR T| ≤ 1 / 6 :=
  le_trans (psiR_abs_le_of_ge_two (by norm_num) hT) psiR_at_27_le

lemma qR_abs_le_117 {T : ℝ} (hT : 117 / 50 ≤ |T|) : |qR T| ≤ 153 / 1000 :=
  le_trans (qR_abs_le_of_ge_two (by norm_num) hT) qR_at_117_le

lemma near_left_abs_ge (d : ℝ) (hd : |d| ≤ 9 / 25) : 117 / 50 ≤ |-L0 / 2 + d| := by
  have h := abs_sub_abs_le_abs_sub (L0 / 2) d
  have heq : |L0 / 2 - d| = |-L0 / 2 + d| := by
    rw [show L0 / 2 - d = -(-L0 / 2 + d) by ring, abs_neg]
  have hapos : |L0 / 2| = L0 / 2 := abs_of_pos (by unfold L0; norm_num)
  rw [hapos] at h
  have hge : L0 / 2 - 9 / 25 ≤ |L0 / 2 - d| := by linarith [h, hd]
  have hval : L0 / 2 - 9 / 25 = 117 / 50 := by unfold L0; norm_num
  rw [hval] at hge
  rwa [heq] at hge

lemma near_right_abs_ge (d : ℝ) (hd : |d| ≤ 9 / 25) : 117 / 50 ≤ |L0 / 2 + d| := by
  have h := abs_sub_abs_le_abs_sub (L0 / 2) (-d)
  have heq : L0 / 2 - (-d) = L0 / 2 + d := by ring
  rw [heq, abs_neg] at h
  have hapos : |L0 / 2| = L0 / 2 := abs_of_pos (by unfold L0; norm_num)
  rw [hapos] at h
  have hge : L0 / 2 - 9 / 25 ≤ |L0 / 2 + d| := by linarith [h, hd]
  have hval : L0 / 2 - 9 / 25 = 117 / 50 := by unfold L0; norm_num
  rw [hval] at hge
  exact hge

lemma psiR_near_sum_le {d : ℝ} (hd : |d| ≤ 9 / 25) :
    psiR (-L0 / 2 + d) + psiR (L0 / 2 + d) ≤ 3 / 10 + 1 / 6 := by
  set a : ℝ := L0 / 2 with ha_def
  have ha : a = 27 / 10 := by rw [ha_def]; unfold L0; norm_num
  have hconv1 : -L0 / 2 + d = -a + d := by rw [ha_def]; try ring
  have hconv2 : L0 / 2 + d = a + d := by rw [ha_def]; try ring
  have h1 : 117 / 50 ≤ |-a + d| := by
    rw [← hconv1]
    exact near_left_abs_ge d hd
  have h2 : 117 / 50 ≤ |a + d| := by
    rw [← hconv2]
    exact near_right_abs_ge d hd
  rw [hconv1, hconv2]
  have hp1 : psiR (-a + d) ≤ |psiR (-a + d)| := le_abs_self _
  have hp2 : psiR (a + d) ≤ |psiR (a + d)| := le_abs_self _
  by_cases hdnonneg : 0 ≤ d
  · have hlarge : 27 / 10 ≤ |a + d| := by
      have hpos : 0 ≤ a + d := by rw [ha]; linarith
      rw [abs_of_nonneg hpos]
      rw [ha]
      linarith
    have hb1 := psiR_abs_le_117 h1
    have hb2 := psiR_abs_le_27 hlarge
    linarith
  · have hdneg : d < 0 := lt_of_not_ge hdnonneg
    have hlarge : 27 / 10 ≤ |-a + d| := by
      have hneg : -a + d ≤ 0 := by rw [ha]; linarith
      rw [abs_of_nonpos hneg]
      rw [ha]
      linarith
    have hb1 := psiR_abs_le_117 h2
    have hb2 := psiR_abs_le_27 hlarge
    linarith

lemma psiR_nonneg_of_abs_ge_one {t : ℝ} (ht : 1 ≤ |t|) : 0 ≤ psiR t := by
  unfold psiR
  have ht2 : 1 ≤ t ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t, ht]
  exact mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _))

lemma qR_nonneg_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ qR t := by
  unfold qR
  exact mul_nonneg ht (le_of_lt (Real.exp_pos _))

lemma qR_near_sum_le {d : ℝ} (hd : |d| ≤ 9 / 25) :
    |qR (-L0 / 2 + d) + qR (L0 / 2 + d)| ≤ 153 / 1000 := by
  set a : ℝ := L0 / 2 with ha_def
  have ha : a = 27 / 10 := by rw [ha_def]; unfold L0; norm_num
  have hdl := (abs_le.mp hd).1
  have hdu := (abs_le.mp hd).2
  have hconv1 : -L0 / 2 + d = -a + d := by rw [ha_def]; try ring
  have hconv2 : L0 / 2 + d = a + d := by rw [ha_def]; try ring
  have h1 : 117 / 50 ≤ |-a + d| := by
    rw [← hconv1]
    exact near_left_abs_ge d hd
  have h2 : 117 / 50 ≤ |a + d| := by
    rw [← hconv2]
    exact near_right_abs_ge d hd
  rw [hconv1, hconv2]
  have hEq : qR (-a + d) + qR (a + d) = qR (a + d) - qR (a - d) := by
    have h1' : -a + d = -(a - d) := by ring
    rw [h1', qR_neg]
    ring
  rw [hEq]
  have hXpos : 0 ≤ a - d := by rw [ha]; linarith
  have hYpos : 0 ≤ a + d := by rw [ha]; linarith
  have hX : 117 / 50 ≤ a - d := by
    have hxe : |-a + d| = a - d := by
      have h1' : -a + d = -(a - d) := by ring
      rw [h1', abs_neg, abs_of_nonneg hXpos]
    rwa [hxe] at h1
  have hY : 117 / 50 ≤ a + d := by
    have hye : |a + d| = a + d := abs_of_nonneg hYpos
    rwa [hye] at h2
  have hXq : qR (a - d) ≤ 153 / 1000 := by
    have habs := qR_abs_le_117 (T := a - d) (by rw [abs_of_nonneg hXpos]; exact hX)
    exact le_trans (le_abs_self _) habs
  have hYq : qR (a + d) ≤ 153 / 1000 := by
    have habs := qR_abs_le_117 (T := a + d) (by rw [abs_of_nonneg hYpos]; exact hY)
    exact le_trans (le_abs_self _) habs
  have hXnonneg : 0 ≤ qR (a - d) := qR_nonneg_of_nonneg hXpos
  have hYnonneg : 0 ≤ qR (a + d) := qR_nonneg_of_nonneg hYpos
  have hXmem : a - d ∈ Set.Ici (2 : ℝ) := by show 2 ≤ a - d; linarith [hX]
  have hYmem : a + d ∈ Set.Ici (2 : ℝ) := by show 2 ≤ a + d; linarith [hY]
  by_cases hdn : 0 ≤ d
  · have hXY : a - d ≤ a + d := by linarith
    have hmono : qR (a + d) ≤ qR (a - d) := qR_antitone hXmem hYmem hXY
    have hdiff : |qR (a + d) - qR (a - d)| = qR (a - d) - qR (a + d) := by
      rw [abs_of_nonpos (by linarith)]
      try ring
    rw [hdiff]
    linarith
  · have hdlt : d < 0 := lt_of_not_ge hdn
    have hXY : a + d ≤ a - d := by linarith
    have hmono : qR (a - d) ≤ qR (a + d) := qR_antitone hYmem hXmem hXY
    have hdiff : |qR (a + d) - qR (a - d)| = qR (a + d) - qR (a - d) := by
      rw [abs_of_nonneg (by linarith)]
      try ring
    rw [hdiff]
    linarith

end GmmUniversal
