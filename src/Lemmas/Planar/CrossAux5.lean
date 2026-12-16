module

public import Lemmas.Planar.CrossAux4

@[expose] public section

set_option autoImplicit false

namespace GmmUniversal

def dirU : Vec 2 := fun i => if i = 0 then (1 : ℝ) else 0
def dirV : Vec 2 := fun i => if i = 1 then (1 : ℝ) else 0

lemma dirU_apply0 : dirU 0 = (1 : ℝ) := by simp [dirU]
lemma dirU_apply1 : dirU 1 = (0 : ℝ) := by simp [dirU]
lemma dirV_apply0 : dirV 0 = (0 : ℝ) := by simp [dirV]
lemma dirV_apply1 : dirV 1 = (1 : ℝ) := by simp [dirV]

lemma sum_eq_at_add_filter {α : Type*} [DecidableEq α] {s : Finset α} {i : α}
    (hi : i ∈ s) (f : α → ℝ) :
    ∑ l ∈ s, f l = f i + ∑ l ∈ s.filter (fun l => l ≠ i), f l := by
  have h := Finset.sum_filter_add_sum_filter_not (s := s) (p := fun l => l = i) (f := f)
  have hfilt : s.filter (fun l => l = i) = {i} := by
    rw [Finset.filter_eq']
    simp [hi]
  rw [← h, hfilt, Finset.sum_singleton]

lemma same_fam_tail_q_abs_sum {k : ℕ} {c : Fin 3} {i : ℤ} {x : Vec 2} {u : ℝ}
    (hres : ridgeRes c i x = u) (hu : |u| ≤ 1) :
    |∑ l ∈ (ivs k c).filter (fun l => l ≠ i), qR (ridgeRes c l x)| ≤ 5 / 8789 := by
  calc |∑ l ∈ (ivs k c).filter (fun l => l ≠ i), qR (ridgeRes c l x)|
      ≤ ∑ l ∈ (ivs k c).filter (fun l => l ≠ i), |qR (ridgeRes c l x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ 5 / 8789 := same_fam_tail_q_abs hres hu

lemma crossLin_res_c'' {c c' c'' : Fin 3} (hc : c ≠ c') (h1 : c'' ≠ c) (h2 : c'' ≠ c')
    {i j : ℤ} (ch : CrossChart c c' i j) (q : Vec 2) :
    dot2 (dirn c'') (crossLin ch q) = -(q 0 + q 1) := by
  have hdir := third_dirn c c' c'' hc h1 h2
  rw [hdir, dot2_neg_left, dot2_add_left, crossLin_res_c, crossLin_res_c']

lemma du_rest_abs_le {k : ℕ} {c c' c'' : Fin 3} (hc : c ≠ c')
    (h1 : c'' ≠ c) (h2 : c'' ≠ c') {i j : ℤ} (hi : i ∈ ivs k c) (hj : j ∈ ivs k c')
    {ch : CrossChart c c' i j} (y : Vec 2) (hy0 : |y 0| ≤ 9 / 50) (hy1 : |y 1| ≤ 9 / 50) :
    |fderiv ℝ (fun y => ridgeSum k (ch.pt y)) y dirU + qR (ridgeRes c i (ch.pt y))| ≤
      153 / 1000 + 2 * (5 / 8789) := by
  set x : Vec 2 := ch.pt y with hxdef
  have hx0 : ridgeRes c i x = y 0 := ch.pt_res_c y
  have hx1 : ridgeRes c' j x = y 1 := ch.pt_res_c' y
  have hdir_c : dot2 (dirn c) (crossLin ch dirU) = 1 := by
    rw [crossLin_res_c]
    simp [dirU]
  have hdir_c' : dot2 (dirn c') (crossLin ch dirU) = 0 := by
    rw [crossLin_res_c']
    simp [dirU]
  have hdir_c'' : dot2 (dirn c'') (crossLin ch dirU) = -1 := by
    rw [crossLin_res_c'' hc h1 h2]
    simp [dirU]
  have hderiv : fderiv ℝ (fun y => ridgeSum k (ch.pt y)) y dirU =
      -(∑ l ∈ ivs k c, qR (ridgeRes c l x)) +
        (∑ l ∈ ivs k c'', qR (ridgeRes c'' l x)) := by
    rw [ridgeSum_comp_fderiv_apply]
    rw [ridgeSum_fderiv_apply k x (crossLin ch dirU)]
    have hrew0 : ∑ p ∈ pref k,
        -(ridgeRes p.1 p.2 x) * gf (ridgeRes p.1 p.2 x) * dot2 (dirn p.1) (crossLin ch dirU) =
        ∑ p ∈ pref k, - qR (ridgeRes p.1 p.2 x) * dot2 (dirn p.1) (crossLin ch dirU) := by
      refine Finset.sum_congr rfl ?_
      intro p hp
      unfold qR
      ring
    rw [hrew0]
    rw [sum_pref_eq k (fun p => - qR (ridgeRes p.1 p.2 x) * dot2 (dirn p.1) (crossLin ch dirU))]
    let G : Fin 3 → ℝ := fun cc =>
      ∑ l ∈ ivs k cc, - qR (ridgeRes cc l x) * dot2 (dirn cc) (crossLin ch dirU)
    have hfam : ∑ cc : Fin 3,
        ∑ l ∈ ivs k cc, - qR (ridgeRes cc l x) * dot2 (dirn cc) (crossLin ch dirU) =
        G c + G c' + G c'' := by
      exact sum_fin3_three c c' c'' hc h1 h2 G
    rw [hfam]
    have hGc : G c = -(∑ l ∈ ivs k c, qR (ridgeRes c l x)) := by
      dsimp [G]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro l hl
      rw [hdir_c]
      ring
    have hGc' : G c' = 0 := by
      dsimp [G]
      apply Finset.sum_eq_zero
      intro l hl
      rw [hdir_c']
      ring
    have hGc'' : G c'' = ∑ l ∈ ivs k c'', qR (ridgeRes c'' l x) := by
      dsimp [G]
      refine Finset.sum_congr rfl ?_
      intro l hl
      rw [hdir_c'']
      ring
    rw [hGc, hGc', hGc'']
    ring
  have hsplit_c : ∑ l ∈ ivs k c, qR (ridgeRes c l x) =
      qR (ridgeRes c i x) +
        ∑ l ∈ (ivs k c).filter (fun l => l ≠ i), qR (ridgeRes c l x) :=
    sum_eq_at_add_filter hi (fun l => qR (ridgeRes c l x))
  have hother : |∑ l ∈ (ivs k c).filter (fun l => l ≠ i), qR (ridgeRes c l x)| ≤ 5 / 8789 :=
    same_fam_tail_q_abs_sum hx0 (by linarith [hy0])
  have hthird : |∑ l ∈ ivs k c'', qR (ridgeRes c'' l x)| ≤ 153 / 1000 + 5 / 8789 :=
    third_sum_q_bound hc h1 h2 i j hx0 hx1 hy0 hy1
  have hrew : fderiv ℝ (fun y => ridgeSum k (ch.pt y)) y dirU + qR (ridgeRes c i x) =
      -(∑ l ∈ (ivs k c).filter (fun l => l ≠ i), qR (ridgeRes c l x)) +
        (∑ l ∈ ivs k c'', qR (ridgeRes c'' l x)) := by
    rw [hderiv, hsplit_c]
    ring
  calc |fderiv ℝ (fun y => ridgeSum k (ch.pt y)) y dirU + qR (ridgeRes c i x)|
      = |(-(∑ l ∈ (ivs k c).filter (fun l => l ≠ i), qR (ridgeRes c l x))) +
          (∑ l ∈ ivs k c'', qR (ridgeRes c'' l x))| := by rw [hrew]
    _ ≤ |-(∑ l ∈ (ivs k c).filter (fun l => l ≠ i), qR (ridgeRes c l x))| +
          |∑ l ∈ ivs k c'', qR (ridgeRes c'' l x)| := abs_add_le _ _
    _ = |∑ l ∈ (ivs k c).filter (fun l => l ≠ i), qR (ridgeRes c l x)| +
          |∑ l ∈ ivs k c'', qR (ridgeRes c'' l x)| := by rw [abs_neg]
    _ ≤ 153 / 1000 + 2 * (5 / 8789) := by linarith [hother, hthird]

lemma dv_rest_abs_le {k : ℕ} {c c' c'' : Fin 3} (hc : c ≠ c')
    (h1 : c'' ≠ c) (h2 : c'' ≠ c') {i j : ℤ} (hi : i ∈ ivs k c) (hj : j ∈ ivs k c')
    {ch : CrossChart c c' i j} (y : Vec 2) (hy0 : |y 0| ≤ 9 / 50) (hy1 : |y 1| ≤ 9 / 50) :
    |fderiv ℝ (fun y => ridgeSum k (ch.pt y)) y dirV + qR (ridgeRes c' j (ch.pt y))| ≤
      153 / 1000 + 2 * (5 / 8789) := by
  set x : Vec 2 := ch.pt y with hxdef
  have hx0 : ridgeRes c i x = y 0 := ch.pt_res_c y
  have hx1 : ridgeRes c' j x = y 1 := ch.pt_res_c' y
  have hdir_c : dot2 (dirn c) (crossLin ch dirV) = 0 := by
    rw [crossLin_res_c]
    simp [dirV]
  have hdir_c' : dot2 (dirn c') (crossLin ch dirV) = 1 := by
    rw [crossLin_res_c']
    simp [dirV]
  have hdir_c'' : dot2 (dirn c'') (crossLin ch dirV) = -1 := by
    rw [crossLin_res_c'' hc h1 h2]
    simp [dirV]
  have hderiv : fderiv ℝ (fun y => ridgeSum k (ch.pt y)) y dirV =
      -(∑ l ∈ ivs k c', qR (ridgeRes c' l x)) +
        (∑ l ∈ ivs k c'', qR (ridgeRes c'' l x)) := by
    rw [ridgeSum_comp_fderiv_apply]
    rw [ridgeSum_fderiv_apply k x (crossLin ch dirV)]
    have hrew0 : ∑ p ∈ pref k,
        -(ridgeRes p.1 p.2 x) * gf (ridgeRes p.1 p.2 x) * dot2 (dirn p.1) (crossLin ch dirV) =
        ∑ p ∈ pref k, - qR (ridgeRes p.1 p.2 x) * dot2 (dirn p.1) (crossLin ch dirV) := by
      refine Finset.sum_congr rfl ?_
      intro p hp
      unfold qR
      ring
    rw [hrew0]
    rw [sum_pref_eq k (fun p => - qR (ridgeRes p.1 p.2 x) * dot2 (dirn p.1) (crossLin ch dirV))]
    let G : Fin 3 → ℝ := fun cc =>
      ∑ l ∈ ivs k cc, - qR (ridgeRes cc l x) * dot2 (dirn cc) (crossLin ch dirV)
    have hfam : ∑ cc : Fin 3,
        ∑ l ∈ ivs k cc, - qR (ridgeRes cc l x) * dot2 (dirn cc) (crossLin ch dirV) =
        G c + G c' + G c'' := by
      exact sum_fin3_three c c' c'' hc h1 h2 G
    rw [hfam]
    have hGc : G c = 0 := by
      dsimp [G]
      apply Finset.sum_eq_zero
      intro l hl
      rw [hdir_c]
      ring
    have hGc' : G c' = -(∑ l ∈ ivs k c', qR (ridgeRes c' l x)) := by
      dsimp [G]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro l hl
      rw [hdir_c']
      ring
    have hGc'' : G c'' = ∑ l ∈ ivs k c'', qR (ridgeRes c'' l x) := by
      dsimp [G]
      refine Finset.sum_congr rfl ?_
      intro l hl
      rw [hdir_c'']
      ring
    rw [hGc, hGc', hGc'']
    ring
  have hsplit_c : ∑ l ∈ ivs k c', qR (ridgeRes c' l x) =
      qR (ridgeRes c' j x) +
        ∑ l ∈ (ivs k c').filter (fun l => l ≠ j), qR (ridgeRes c' l x) :=
    sum_eq_at_add_filter hj (fun l => qR (ridgeRes c' l x))
  have hother : |∑ l ∈ (ivs k c').filter (fun l => l ≠ j), qR (ridgeRes c' l x)| ≤ 5 / 8789 :=
    same_fam_tail_q_abs_sum hx1 (by linarith [hy1])
  have hthird : |∑ l ∈ ivs k c'', qR (ridgeRes c'' l x)| ≤ 153 / 1000 + 5 / 8789 :=
    third_sum_q_bound hc h1 h2 i j hx0 hx1 hy0 hy1
  have hrew : fderiv ℝ (fun y => ridgeSum k (ch.pt y)) y dirV + qR (ridgeRes c' j x) =
      -(∑ l ∈ (ivs k c').filter (fun l => l ≠ j), qR (ridgeRes c' l x)) +
        (∑ l ∈ ivs k c'', qR (ridgeRes c'' l x)) := by
    rw [hderiv, hsplit_c]
    ring
  calc |fderiv ℝ (fun y => ridgeSum k (ch.pt y)) y dirV + qR (ridgeRes c' j x)|
      = |(-(∑ l ∈ (ivs k c').filter (fun l => l ≠ j), qR (ridgeRes c' l x))) +
          (∑ l ∈ ivs k c'', qR (ridgeRes c'' l x))| := by rw [hrew]
    _ ≤ |-(∑ l ∈ (ivs k c').filter (fun l => l ≠ j), qR (ridgeRes c' l x))| +
          |∑ l ∈ ivs k c'', qR (ridgeRes c'' l x)| := abs_add_le _ _
    _ = |∑ l ∈ (ivs k c').filter (fun l => l ≠ j), qR (ridgeRes c' l x)| +
          |∑ l ∈ ivs k c'', qR (ridgeRes c'' l x)| := by rw [abs_neg]
    _ ≤ 153 / 1000 + 2 * (5 / 8789) := by linarith [hother, hthird]

lemma qR_at_9_50_ge : (9 / 50 : ℝ) * (1 - (9 / 50) ^ 2 / 2) ≤ qR (9 / 50) := by
  have h := Real.add_one_le_exp (-((9 / 50 : ℝ) ^ 2 / 2))
  have harg : -((9 / 50 : ℝ) ^ 2) / 2 = -((9 / 50 : ℝ) ^ 2 / 2) := by ring
  have hgf : 1 - (9 / 50 : ℝ) ^ 2 / 2 ≤ gf (9 / 50) := by
    rw [gf, harg]
    linarith
  have hbpos : (0 : ℝ) ≤ 9 / 50 := by norm_num
  have hm := mul_le_mul_of_nonneg_left hgf hbpos
  unfold qR
  linarith

lemma cross_bdry_margin : 153 / 1000 + 2 * (5 / 8789) < (9 / 50 : ℝ) * (1 - (9 / 50) ^ 2 / 2) := by
  norm_num

end GmmUniversal
