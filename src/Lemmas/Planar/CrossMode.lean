module

public import Lemmas.Planar.CrossAux7

@[expose] public section

set_option autoImplicit false
open Filter
open scoped Topology

namespace GmmUniversal

theorem cross_region_modes (k : ℕ) (c c' : Fin 3) (hc : c ≠ c')
    (i j : ℤ) (hi : i ∈ ivs k c) (hj : j ∈ ivs k c') :
    ∃ x : Vec 2, IsNondegMode (ridgeSum k) x ∧
      |ridgeRes c i x| ≤ 9 / 50 ∧ |ridgeRes c' j x| ≤ 9 / 50 ∧
      ∀ (p : Fin 3 × ℤ), p ∈ pref k → p ≠ (c, i) → p ≠ (c', j) →
        1 ≤ |ridgeRes p.1 p.2 x| := by
  classical
  obtain ⟨c'', hc1, hc2⟩ := exists_third c c' hc
  let ch : CrossChart c c' i j := crossChart c c' hc i j
  let F : Vec 2 → ℝ := fun y => ridgeSum k (ch.pt y)
  let b : ℝ := 9 / 50
  let box : Set (Vec 2) := Set.univ.pi (fun _ : Fin 2 => Set.Icc (-b) b)
  have hbpos : 0 < b := by dsimp [b]; norm_num
  have hbox_compact : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hbox_nonempty : box.Nonempty := by
    refine ⟨fun _ : Fin 2 => (0 : ℝ), ?_⟩
    intro j hj
    simp only [Set.mem_Icc]
    constructor <;> linarith [hbpos]
  have hFcontDiff : ContDiff ℝ 2 F := ridgeSum_comp_contDiff (k := k) ch
  have hFcont : Continuous F := hFcontDiff.continuous
  obtain ⟨y0, hy0box, hymax⟩ := hbox_compact.exists_isMaxOn hbox_nonempty hFcont.continuousOn
  have hy0coord : ∀ j : Fin 2, -b ≤ y0 j ∧ y0 j ≤ b := by
    intro j
    simpa [box] using hy0box (i := j) (by simp)
  have hy0abs0 : |y0 0| ≤ b := abs_le.mpr (hy0coord 0)
  have hy0abs1 : |y0 1| ≤ b := abs_le.mpr (hy0coord 1)
  have hF_hasFDeriv : HasFDerivAt F (fderiv ℝ F y0) y0 :=
    (hFcontDiff.differentiable (by norm_num) y0).hasFDerivAt
  have hy0lt0 : |y0 0| < b := by
    rcases lt_or_eq_of_le hy0abs0 with hlt | heq
    · exact hlt
    · exfalso
      rcases (abs_eq (le_of_lt hbpos)).mp heq with hpos | hneg
      · have hv1 : |y0 1| ≤ 9 / 50 := by simpa [b] using hy0abs1
        have hnegy : fderiv ℝ F y0 dirU < 0 := by
          have h := du_neg_at_pos_b (k := k) hc hc1 hc2 hi hj (ch := ch) (v := y0 1) hv1
          have hyeq : y0 = (fun kk : Fin 2 => if kk = 0 then b else y0 1) := by
            funext kk
            fin_cases kk <;> simp [hpos]
          rw [← hyeq] at h
          change fderiv ℝ F y0 dirU < 0
          exact h
        have hposdir : 0 < fderiv ℝ F y0 (-dirU) := by
          have hmap : fderiv ℝ F y0 (-dirU) = - fderiv ℝ F y0 dirU := by
            exact map_neg (fderiv ℝ F y0) dirU
          rw [hmap]
          linarith
        obtain ⟨t, htpos, htlt, hgt⟩ :=
          exists_small_gt_of_fderiv_pos F hF_hasFDeriv hposdir (eps := 2 * b) (by linarith [hbpos])
        let y' : Vec 2 := y0 + t • (-dirU)
        have hy'box : y' ∈ box := by
          intro j hj
          simp only [Set.mem_Icc]
          fin_cases j
          · change -b ≤ y' 0 ∧ y' 0 ≤ b
            have hcomp0 : y' 0 = b - t := by
              dsimp [y']
              simp [dirU, hpos]
              try ring
            constructor
            · rw [hcomp0]; linarith [htlt]
            · rw [hcomp0]; linarith [htpos]
          · change -b ≤ y' 1 ∧ y' 1 ≤ b
            have hcomp1 : y' 1 = y0 1 := by
              dsimp [y']
              simp [dirU]
            rw [hcomp1]
            exact hy0coord 1
        have hgt' : F y' > F y0 := by simpa [y'] using hgt
        have hle := hymax hy'box
        exact (not_lt_of_ge hle) hgt'
      · have hneg' : y0 0 = -(9 / 50 : ℝ) := by simpa [b] using hneg
        have hv1 : |y0 1| ≤ 9 / 50 := by simpa [b] using hy0abs1
        have hposdir : 0 < fderiv ℝ F y0 dirU := by
          have h := du_pos_at_neg_b (k := k) hc hc1 hc2 hi hj (ch := ch) (v := y0 1) hv1
          have hyeq : y0 = (fun kk : Fin 2 => if kk = 0 then -(9 / 50) else y0 1) := by
            funext kk
            fin_cases kk <;> simp [hneg']
          rw [← hyeq] at h
          change 0 < fderiv ℝ F y0 dirU
          exact h
        obtain ⟨t, htpos, htlt, hgt⟩ :=
          exists_small_gt_of_fderiv_pos F hF_hasFDeriv hposdir (eps := 2 * b) (by linarith [hbpos])
        let y' : Vec 2 := y0 + t • dirU
        have hy'box : y' ∈ box := by
          intro j hj
          simp only [Set.mem_Icc]
          fin_cases j
          · change -b ≤ y' 0 ∧ y' 0 ≤ b
            have hcomp0 : y' 0 = -b + t := by
              dsimp [y']
              simp [dirU, hneg]
              try ring
            constructor
            · rw [hcomp0]; linarith [htpos]
            · rw [hcomp0]; linarith [htlt]
          · change -b ≤ y' 1 ∧ y' 1 ≤ b
            have hcomp1 : y' 1 = y0 1 := by
              dsimp [y']
              simp [dirU]
            rw [hcomp1]
            exact hy0coord 1
        have hgt' : F y' > F y0 := by simpa [y'] using hgt
        have hle := hymax hy'box
        exact (not_lt_of_ge hle) hgt'
  have hy0lt1 : |y0 1| < b := by
    rcases lt_or_eq_of_le hy0abs1 with hlt | heq
    · exact hlt
    · exfalso
      rcases (abs_eq (le_of_lt hbpos)).mp heq with hpos | hneg
      · have hu0 : |y0 0| ≤ 9 / 50 := by simpa [b] using hy0abs0
        have hnegy : fderiv ℝ F y0 dirV < 0 := by
          have h := dv_neg_at_pos_b (k := k) hc hc1 hc2 hi hj (ch := ch) (u := y0 0) hu0
          have hyeq : y0 = (fun kk : Fin 2 => if kk = 1 then b else y0 0) := by
            funext kk
            fin_cases kk <;> simp [hpos]
          rw [← hyeq] at h
          change fderiv ℝ F y0 dirV < 0
          exact h
        have hposdir : 0 < fderiv ℝ F y0 (-dirV) := by
          have hmap : fderiv ℝ F y0 (-dirV) = - fderiv ℝ F y0 dirV := by
            exact map_neg (fderiv ℝ F y0) dirV
          rw [hmap]
          linarith
        obtain ⟨t, htpos, htlt, hgt⟩ :=
          exists_small_gt_of_fderiv_pos F hF_hasFDeriv hposdir (eps := 2 * b) (by linarith [hbpos])
        let y' : Vec 2 := y0 + t • (-dirV)
        have hy'box : y' ∈ box := by
          intro j hj
          simp only [Set.mem_Icc]
          fin_cases j
          · change -b ≤ y' 0 ∧ y' 0 ≤ b
            have hcomp0 : y' 0 = y0 0 := by
              dsimp [y']
              simp [dirV]
            rw [hcomp0]
            exact hy0coord 0
          · change -b ≤ y' 1 ∧ y' 1 ≤ b
            have hcomp1 : y' 1 = b - t := by
              dsimp [y']
              simp [dirV, hpos]
              try ring
            constructor
            · rw [hcomp1]; linarith [htlt]
            · rw [hcomp1]; linarith [htpos]
        have hgt' : F y' > F y0 := by simpa [y'] using hgt
        have hle := hymax hy'box
        exact (not_lt_of_ge hle) hgt'
      · have hneg' : y0 1 = -(9 / 50 : ℝ) := by simpa [b] using hneg
        have hu0 : |y0 0| ≤ 9 / 50 := by simpa [b] using hy0abs0
        have hposdir : 0 < fderiv ℝ F y0 dirV := by
          have h := dv_pos_at_neg_b (k := k) hc hc1 hc2 hi hj (ch := ch) (u := y0 0) hu0
          have hyeq : y0 = (fun kk : Fin 2 => if kk = 1 then -(9 / 50) else y0 0) := by
            funext kk
            fin_cases kk <;> simp [hneg']
          rw [← hyeq] at h
          change 0 < fderiv ℝ F y0 dirV
          exact h
        obtain ⟨t, htpos, htlt, hgt⟩ :=
          exists_small_gt_of_fderiv_pos F hF_hasFDeriv hposdir (eps := 2 * b) (by linarith [hbpos])
        let y' : Vec 2 := y0 + t • dirV
        have hy'box : y' ∈ box := by
          intro j hj
          simp only [Set.mem_Icc]
          fin_cases j
          · change -b ≤ y' 0 ∧ y' 0 ≤ b
            have hcomp0 : y' 0 = y0 0 := by
              dsimp [y']
              simp [dirV]
            rw [hcomp0]
            exact hy0coord 0
          · change -b ≤ y' 1 ∧ y' 1 ≤ b
            have hcomp1 : y' 1 = -b + t := by
              dsimp [y']
              simp [dirV, hneg]
              try ring
            constructor
            · rw [hcomp1]; linarith [htpos]
            · rw [hcomp1]; linarith [htlt]
        have hgt' : F y' > F y0 := by simpa [y'] using hgt
        have hle := hymax hy'box
        exact (not_lt_of_ge hle) hgt'
  have hy0lt_all : ∀ j : Fin 2, |y0 j| < b := by
    intro j
    fin_cases j
    · exact hy0lt0
    · exact hy0lt1
  have hlocalmax : IsLocalMax F y0 := by
    rw [IsLocalMax]
    let opBox : Set (Vec 2) := Set.univ.pi (fun _ : Fin 2 => Set.Ioo (-b) b)
    have hopen : IsOpen opBox := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
    have hy0op : y0 ∈ opBox := by
      intro j hj
      have h := abs_lt.mp (hy0lt_all j)
      exact ⟨h.1, h.2⟩
    have hbox_subset : opBox ⊆ box := by
      intro y hy j hj
      have h := hy j hj
      exact ⟨le_of_lt h.1, le_of_lt h.2⟩
    have hnhds : box ∈ 𝓝 y0 := mem_of_superset (hopen.mem_nhds hy0op) hbox_subset
    filter_upwards [hnhds] with y hy
    exact hymax hy
  have hfderivF0 : fderiv ℝ F y0 = 0 := hlocalmax.fderiv_eq_zero
  let x : Vec 2 := ch.pt y0
  have hx_c : ridgeRes c i x = y0 0 := ch.pt_res_c y0
  have hx_c' : ridgeRes c' j x = y0 1 := ch.pt_res_c' y0
  have hcomp0 : (fderiv ℝ (ridgeSum k) x).comp (crossLin ch) = 0 := by
    have h := (ridgeSum_comp_hasFDerivAt (k := k) ch y0).fderiv
    rw [hfderivF0] at h
    exact h.symm
  have hsurj : ∀ v : Vec 2, ∃ q : Vec 2, crossLin ch q = v := by
    intro v
    let q : Vec 2 := fun kk : Fin 2 =>
      if kk = 0 then dot2 (dirn c) v else dot2 (dirn c') v
    refine ⟨q, ?_⟩
    have hq0 : q 0 = dot2 (dirn c) v := by simp [q]
    have hq1 : q 1 = dot2 (dirn c') v := by simp [q]
    have hzero : crossLin ch q - v = 0 := by
      apply dot2_sep hc
      · rw [dot2_sub_right, crossLin_res_c, hq0]
        ring
      · rw [dot2_sub_right, crossLin_res_c', hq1]
        ring
    exact sub_eq_zero.mp hzero
  have hgrad0 : fderiv ℝ (ridgeSum k) x = 0 := by
    ext v
    obtain ⟨q, rfl⟩ := hsurj v
    have h := congrArg (fun L : Vec 2 →L[ℝ] ℝ => L q) hcomp0
    simpa [ContinuousLinearMap.comp_apply] using h
  have hdiff1 : DifferentiableAt ℝ (ridgeSum k) x :=
    (ridgeSum_contDiff k).differentiable (by norm_num) x
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (ridgeSum k)) x := by
    have hh : ContDiff ℝ (1 : WithTop ℕ∞) (fderiv ℝ (ridgeSum k)) :=
      (ridgeSum_contDiff k).fderiv_right (m := 1) (by norm_num)
    exact hh.differentiable (by norm_num) x
  have hu_le : |y0 0| ≤ 9 / 50 := by simpa [b] using le_of_lt hy0lt0
  have hv_le : |y0 1| ≤ 9 / 50 := by simpa [b] using le_of_lt hy0lt1
  have hHneg : ∀ v : Vec 2, v ≠ 0 →
      (fderiv ℝ (fderiv ℝ (ridgeSum k)) x v) v < 0 := by
    intro v hv
    have hb := hessian_bound_at (k := k) hc hc1 hc2 hi hj hx_c hx_c' hu_le hv_le v
    have hpos_sum : 0 < (dot2 (dirn c) v) ^ 2 + (dot2 (dirn c') v) ^ 2 := by
      rcases eq_or_ne (dot2 (dirn c) v) 0 with hU | hU
      · rcases eq_or_ne (dot2 (dirn c') v) 0 with hV | hV
        · exfalso
          exact hv (dot2_sep hc v hU hV)
        · have hsq : 0 < (dot2 (dirn c') v) ^ 2 := sq_pos_of_ne_zero hV
          nlinarith [sq_nonneg (dot2 (dirn c) v)]
      · have hsq : 0 < (dot2 (dirn c) v) ^ 2 := sq_pos_of_ne_zero hU
        nlinarith [sq_nonneg (dot2 (dirn c') v)]
    have hcpos := crossC0_pos
    nlinarith [hb, hcpos, hpos_sum]
  have hmode : IsNondegMode (ridgeSum k) x :=
    ⟨hdiff1, hgrad0, hdiff2, hHneg⟩
  refine ⟨x, hmode, ?_, ?_, ?_⟩
  · rw [hx_c]
    exact hu_le
  · rw [hx_c']
    exact hv_le
  · intro p hp hpc hpc'
    rcases p with ⟨cc, l⟩
    rcases fin3_eq_triple c c' c'' hc hc1 hc2 cc with hcc | hcc | hcc
    · rw [hcc] at hpc hpc' ⊢
      have hlne : l ≠ i := by
        intro hli
        exact hpc (Prod.ext rfl hli)
      exact same_fam_res_abs_ge_one (c := c) (i := i) (l := l) (x := x) (u := y0 0)
        hx_c hu_le hlne
    · rw [hcc] at hpc hpc' ⊢
      have hlne : l ≠ j := by
        intro hlj
        exact hpc' (Prod.ext rfl hlj)
      exact same_fam_res_abs_ge_one (c := c') (i := j) (l := l) (x := x) (u := y0 1)
        hx_c' hv_le hlne
    · rw [hcc] at hpc hpc' ⊢
      exact third_res_abs_ge_one hc hc1 hc2 i j l hx_c hx_c' hu_le hv_le

end GmmUniversal
