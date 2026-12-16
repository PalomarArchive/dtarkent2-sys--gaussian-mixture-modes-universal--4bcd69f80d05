module

public import Lemmas.Planar.ToGaussian
public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter
open Set
open scoped Topology

namespace GmmUniversal

noncomputable def tgCenter (K : ℕ) (δ : ℝ) (p : Fin 3 × ℤ) (u : ℝ) : Vec 2 :=
  fun j => tgOff K δ p.1 p.2 * tgN K δ p.1 p.2 j +
    (1 / u) * tgT K δ p.1 p.2 j

private def det2 (u v : Vec 2) : ℝ := u 0 * v 1 - u 1 * v 0

private def rot90 (v : Vec 2) : Vec 2 :=
  fun j => if j = 0 then -v 1 else v 0

private lemma rot90_dirn (c : Fin 3) : rot90 (dirn c) = dirt c := by
  fin_cases c <;> funext j <;> fin_cases j <;> simp [rot90, dirn, dirt]

private lemma rot90_dirt (c : Fin 3) : rot90 (dirt c) = fun j => -dirn c j := by
  fin_cases c <;> funext j <;> fin_cases j <;> simp [rot90, dirn, dirt]

private lemma rot90_add_smul (a b : ℝ) (u v : Vec 2) :
    rot90 (fun j => a * u j + b * v j) = fun j => a * rot90 u j + b * rot90 v j := by
  funext j
  fin_cases j <;> simp [rot90]
  all_goals ring

private lemma tgT_eq_rot90 (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) :
    tgT K δ c i = rot90 (tgN K δ c i) := by
  rw [tgN_form, tgT_form, rot90_add_smul, rot90_dirn, rot90_dirt]
  funext j
  simp
  ring

private lemma det2_rot90 (u v : Vec 2) : det2 (rot90 u) (rot90 v) = det2 u v := by
  simp [det2, rot90]
  ring

private lemma det2_tgT_tgT (K : ℕ) (δ : ℝ) (p q : Fin 3 × ℤ) :
    det2 (tgT K δ p.1 p.2) (tgT K δ q.1 q.2) =
      det2 (tgN K δ p.1 p.2) (tgN K δ q.1 q.2) := by
  rw [tgT_eq_rot90, tgT_eq_rot90, det2_rot90]

private lemma det2_self (u : Vec 2) : det2 u u = 0 := by
  simp [det2]; ring

private lemma det2_antisymm (u v : Vec 2) : det2 u v = -det2 v u := by
  simp [det2]; ring

private lemma eucSq_dot2 (v : Vec 2) : eucSq v = dot2 v v := by
  simp [eucSq, dot2, Fin.sum_univ_two]
  ring

private lemma lagrange_det2 (u v : Vec 2) :
    (det2 u v) ^ 2 = dot2 u u * dot2 v v - (dot2 u v) ^ 2 := by
  simp [det2, dot2, Fin.sum_univ_two]
  ring

private lemma eucSq_sub_ge_det2_sq (u v : Vec 2)
    (hu : dot2 u u = 1) (hv : dot2 v v = 1) :
    (det2 u v) ^ 2 ≤ eucSq (fun j => u j - v j) := by
  have hlag := lagrange_det2 u v
  have hdot : eucSq (fun j => u j - v j) = dot2 u u + dot2 v v - 2 * dot2 u v := by
    simp [eucSq, dot2, Fin.sum_univ_two]
    ring
  rw [hlag, hdot, hu, hv]
  nlinarith [sq_nonneg (dot2 u v - 1)]

private lemma dot2_tgN_tgCenter (K : ℕ) (δ : ℝ) (p : Fin 3 × ℤ) (u : ℝ) :
    dot2 (tgN K δ p.1 p.2) (tgCenter K δ p u) = tgOff K δ p.1 p.2 := by
  unfold tgCenter
  rw [dot2_lin_right (tgN K δ p.1 p.2) (tgT K δ p.1 p.2) (tgN K δ p.1 p.2)
    (tgOff K δ p.1 p.2) (1 / u)]
  rw [tgN_dotN, tgN_dotT]
  ring

private lemma dot2_tgT_tgCenter (K : ℕ) (δ : ℝ) (p : Fin 3 × ℤ) (u : ℝ) :
    dot2 (tgT K δ p.1 p.2) (tgCenter K δ p u) = 1 / u := by
  unfold tgCenter
  rw [dot2_lin_right (tgN K δ p.1 p.2) (tgT K δ p.1 p.2) (tgT K δ p.1 p.2)
    (tgOff K δ p.1 p.2) (1 / u)]
  rw [tgT_dotN, tgT_dotT]
  ring

private lemma dot2_sub_center_eq (K : ℕ) (δ : ℝ) (p : Fin 3 × ℤ) (u : ℝ) (x : Vec 2) :
    dot2 (tgN K δ p.1 p.2) x - tgOff K δ p.1 p.2 =
      dot2 (tgN K δ p.1 p.2) (fun j => x j - tgCenter K δ p u j) := by
  have h : dot2 (tgN K δ p.1 p.2) (fun j => x j - tgCenter K δ p u j) =
      dot2 (tgN K δ p.1 p.2) x - dot2 (tgN K δ p.1 p.2) (tgCenter K δ p u) := by
    simp [dot2, Fin.sum_univ_two]
    ring
  rw [h, dot2_tgN_tgCenter]

private lemma dot2_t_sub_center_eq (K : ℕ) (δ : ℝ) (p : Fin 3 × ℤ) (u : ℝ) (x : Vec 2)
    (hu : u ≠ 0) :
    u * dot2 (tgT K δ p.1 p.2) x - 1 =
      u * dot2 (tgT K δ p.1 p.2) (fun j => x j - tgCenter K δ p u j) := by
  have h : dot2 (tgT K δ p.1 p.2) (fun j => x j - tgCenter K δ p u j) =
      dot2 (tgT K δ p.1 p.2) x - dot2 (tgT K δ p.1 p.2) (tgCenter K δ p u) := by
    simp [dot2, Fin.sum_univ_two]
    ring
  rw [h, dot2_tgT_tgCenter]
  field_simp [hu]

private lemma D2vec_quad (n t : Vec 2) (off u : ℝ) (x v : Vec 2) :
    ((D2vec n t off u x) v) v =
      Phi n t off u x * (-(dot2 n v) ^ 2 - u ^ 2 * (dot2 t v) ^ 2 +
        (Lvec n t off u x v) ^ 2) := by
  rw [D2vec_apply_apply, DLvec_apply]
  simp [linV_apply]
  ring

private lemma Lvec_apply_eq (n t : Vec 2) (off u : ℝ) (x v : Vec 2) :
    Lvec n t off u x v =
      -(dot2 n x - off) * dot2 n v - u * (u * dot2 t x - 1) * dot2 t v := by
  simp [Lvec, linV_apply]
  ring

private lemma tgD2f_quad (K : ℕ) (δ : ℝ) (p : Fin 3 × ℤ) (u : ℝ) (x v : Vec 2) :
    ((tgD2f K δ p u x) v) v =
      tgPhif K δ p u x * (-(dot2 (tgN K δ p.1 p.2) v) ^ 2 -
        u ^ 2 * (dot2 (tgT K δ p.1 p.2) v) ^ 2 +
        (-(dot2 (tgN K δ p.1 p.2) x - tgOff K δ p.1 p.2) *
            dot2 (tgN K δ p.1 p.2) v -
          u * (u * dot2 (tgT K δ p.1 p.2) x - 1) *
            dot2 (tgT K δ p.1 p.2) v) ^ 2) := by
  rw [tgD2f, tgPhif, D2vec_quad, Lvec_apply_eq]
  rfl

private lemma tgD1f_self_center_zero (K : ℕ) (δ : ℝ) (p : Fin 3 × ℤ) (u : ℝ) :
    tgD1f K δ p u (tgCenter K δ p u) = 0 := by
  ext v
  rw [tgD1f]
  simp only [D1vec, smul_apply, Lvec_apply_eq, smul_eq_mul, zero_apply]
  have hA : dot2 (tgN K δ p.1 p.2) (tgCenter K δ p u) - tgOff K δ p.1 p.2 = 0 := by
    rw [dot2_tgN_tgCenter]; ring
  have hC : u * (u * dot2 (tgT K δ p.1 p.2) (tgCenter K δ p u) - 1) = 0 := by
    rw [dot2_tgT_tgCenter]
    by_cases hu : u = 0
    · subst hu; simp
    · field_simp [hu]; ring
  rw [hA, hC]
  ring

private lemma unit_coord_abs_le_one (n : Vec 2) (hn : dot2 n n = 1) (i : Fin 2) :
    |n i| ≤ 1 := by
  have hsum : n 0 * n 0 + n 1 * n 1 = 1 := by
    simpa [dot2, Fin.sum_univ_two] using hn
  have h0sq : (n 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (n 1)]
  have h1sq : (n 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (n 0)]
  fin_cases i
  · rw [← sq_le_one_iff_abs_le_one]
    simpa using h0sq
  · rw [← sq_le_one_iff_abs_le_one]
    simpa using h1sq

private lemma abs_dot2_le_two_mul (n y : Vec 2) (hn : dot2 n n = 1)
    {b : ℝ} (_hb : 0 ≤ b) (hy0 : |y 0| ≤ b) (hy1 : |y 1| ≤ b) :
    |dot2 n y| ≤ 2 * b := by
  have hdot : dot2 n y = n 0 * y 0 + n 1 * y 1 := by
    simp [dot2, Fin.sum_univ_two]
  have hn0 := unit_coord_abs_le_one n hn 0
  have hn1 := unit_coord_abs_le_one n hn 1
  rw [hdot]
  calc |n 0 * y 0 + n 1 * y 1|
      ≤ |n 0 * y 0| + |n 1 * y 1| := abs_add_le _ _
    _ = |n 0| * |y 0| + |n 1| * |y 1| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * b + 1 * b := by
        apply add_le_add
        · exact mul_le_mul hn0 hy0 (abs_nonneg _) zero_le_one
        · exact mul_le_mul hn1 hy1 (abs_nonneg _) zero_le_one
    _ = 2 * b := by ring

private lemma own_quad_le (A C u α β : ℝ)
    (hA : |A| ≤ 1 / 8) (hC : |C| ≤ 1 / 8)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    -(α ^ 2) - u ^ 2 * β ^ 2 + (A * α + u * C * β) ^ 2 ≤
      -(4 / 5 : ℝ) * u ^ 2 * (α ^ 2 + β ^ 2) := by
  have hA2 : A ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg A) hA 2
    rwa [sq_abs] at h
  have hC2 : C ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg C) hC 2
    rwa [sq_abs] at h
  have hsum : A ^ 2 + C ^ 2 ≤ 1 / 32 := by
    nlinarith [hA2, hC2]
  have hcauchy : (A * α + u * C * β) ^ 2 ≤
      (A ^ 2 + C ^ 2) * (α ^ 2 + (u * β) ^ 2) :=
    by nlinarith [sq_nonneg (A * (u * β) - C * α)]
  have hu2 : u ^ 2 ≤ 1 := by
    have hnonneg : 0 ≤ u * (1 - u) := mul_nonneg hu0 (by linarith)
    nlinarith
  have hmono : u ^ 2 * (α ^ 2 + β ^ 2) ≤ α ^ 2 + u ^ 2 * β ^ 2 := by
    have hnonneg : 0 ≤ (1 - u ^ 2) * α ^ 2 := mul_nonneg (by linarith) (sq_nonneg α)
    nlinarith
  have hB : -(α ^ 2) - u ^ 2 * β ^ 2 + (A * α + u * C * β) ^ 2 ≤
      -(31 / 32 : ℝ) * (α ^ 2 + u ^ 2 * β ^ 2) := by
    have h1 : (A ^ 2 + C ^ 2) * (α ^ 2 + (u * β) ^ 2) ≤
        (1 / 32) * (α ^ 2 + u ^ 2 * β ^ 2) := by
      have hnonneg : 0 ≤ α ^ 2 + u ^ 2 * β ^ 2 := by positivity
      nlinarith [hsum, hnonneg]
    have hαβ : α ^ 2 + (u * β) ^ 2 = α ^ 2 + u ^ 2 * β ^ 2 := by ring
    nlinarith [hcauchy, h1, hαβ]
  have hpos : 0 ≤ u ^ 2 * (α ^ 2 + β ^ 2) := by positivity
  nlinarith [hB, hmono, hpos]

private lemma tgD2f_own_bound (K : ℕ) (δ : ℝ) (p : Fin 3 × ℤ) (u : ℝ)
    (hu : 0 < u) (hu1 : u ≤ 1) (x v : Vec 2)
    (hx0 : |x 0 - tgCenter K δ p u 0| ≤ 1 / 25)
    (hx1 : |x 1 - tgCenter K δ p u 1| ≤ 1 / 25) :
    ((tgD2f K δ p u x) v) v ≤ -(2 / 5 : ℝ) * u ^ 2 * eucSq v := by
  set n := tgN K δ p.1 p.2
  set t := tgT K δ p.1 p.2
  set off := tgOff K δ p.1 p.2
  set ctr := tgCenter K δ p u
  set y : Vec 2 := fun j => x j - ctr j
  have hu_ne : u ≠ 0 := ne_of_gt hu
  have hAeq : dot2 n x - off = dot2 n y := dot2_sub_center_eq K δ p u x
  have hCeq : u * dot2 t x - 1 = u * dot2 t y :=
    dot2_t_sub_center_eq K δ p u x hu_ne
  have hA_le : |dot2 n y| ≤ 1 / 8 := by
    have h := abs_dot2_le_two_mul n y (tgN_dotN K δ p.1 p.2)
      (by norm_num : (0 : ℝ) ≤ 1 / 25) hx0 hx1
    have h2 : (2 : ℝ) * (1 / 25) ≤ 1 / 8 := by norm_num
    linarith
  have hC_le : |u * dot2 t y| ≤ 1 / 8 := by
    have hdt := abs_dot2_le_two_mul t y (tgT_dotT K δ p.1 p.2)
      (by norm_num : (0 : ℝ) ≤ 1 / 25) hx0 hx1
    have hdt' : |dot2 t y| ≤ 2 / 25 := by norm_num at hdt ⊢; linarith
    have h_abs : |u * dot2 t y| = |u| * |dot2 t y| := abs_mul _ _
    have huabs : |u| ≤ 1 := by rw [abs_of_pos hu]; exact hu1
    calc |u * dot2 t y| = |u| * |dot2 t y| := h_abs
      _ ≤ 1 * (2 / 25) := mul_le_mul huabs hdt' (abs_nonneg _) zero_le_one
      _ = 2 / 25 := by ring
      _ ≤ 1 / 8 := by norm_num
  have hA2 : (dot2 n y) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hA_le 2
    rwa [sq_abs] at h
  have hC2 : (u * dot2 t y) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hC_le 2
    rwa [sq_abs] at h
  have hAC : (dot2 n y) ^ 2 + (u * dot2 t y) ^ 2 ≤ 1 / 32 := by
    nlinarith [hA2, hC2]
  have hPhi_eq : tgPhif K δ p u x =
      Real.exp (-(1 / 2 : ℝ) * ((dot2 n y) ^ 2 + (u * dot2 t y) ^ 2)) := by
    unfold tgPhif tgPhi Phi
    rw [hAeq, hCeq]
  have hPhi_ge : (1 / 2 : ℝ) ≤ tgPhif K δ p u x := by
    rw [hPhi_eq]
    have hexp_arg : -(1 / 64 : ℝ) ≤ -(1 / 2 : ℝ) *
        ((dot2 n y) ^ 2 + (u * dot2 t y) ^ 2) := by nlinarith [hAC]
    have hexp_le : Real.exp (-(1 / 64 : ℝ)) ≤
        Real.exp (-(1 / 2 : ℝ) * ((dot2 n y) ^ 2 + (u * dot2 t y) ^ 2)) :=
      Real.exp_le_exp.mpr hexp_arg
    have hexp_lower : Real.exp (-(1 / 64 : ℝ)) ≥ (1 / 2 : ℝ) := by
      have h := Real.add_one_le_exp (-(1 / 64 : ℝ))
      linarith
    linarith
  have hown := own_quad_le (dot2 n y) (u * dot2 t y) u
    (dot2 n v) (dot2 t v) hA_le hC_le (le_of_lt hu) hu1
  have hnt : (dot2 n v) ^ 2 + (dot2 t v) ^ 2 = eucSq v :=
    tg_nt_sqsum K δ p.1 p.2 v
  have hBsq : (-(dot2 n y) * dot2 n v - u * (u * dot2 t y) * dot2 t v) ^ 2 =
      (dot2 n y * dot2 n v + u * (u * dot2 t y) * dot2 t v) ^ 2 := by ring
  have hBle : -(dot2 n v) ^ 2 - u ^ 2 * (dot2 t v) ^ 2 +
      (-(dot2 n y) * dot2 n v - u * (u * dot2 t y) * dot2 t v) ^ 2 ≤
      -(4 / 5 : ℝ) * u ^ 2 * eucSq v := by
    rw [hBsq]
    have hown' : -(dot2 n v) ^ 2 - u ^ 2 * (dot2 t v) ^ 2 +
        (dot2 n y * dot2 n v + u * (u * dot2 t y) * dot2 t v) ^ 2 ≤
        -(4 / 5 : ℝ) * u ^ 2 * ((dot2 n v) ^ 2 + (dot2 t v) ^ 2) := hown
    rwa [hnt] at hown'
  have hBnonpos : -(dot2 n v) ^ 2 - u ^ 2 * (dot2 t v) ^ 2 +
      (-(dot2 n y) * dot2 n v - u * (u * dot2 t y) * dot2 t v) ^ 2 ≤ 0 := by
    have hnonneg : 0 ≤ (4 / 5 : ℝ) * u ^ 2 * eucSq v :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg u)) (eucSq_nonneg v)
    linarith
  have hformula := tgD2f_quad K δ p u x v
  rw [hformula, hAeq, hCeq]
  have hPhiB : tgPhif K δ p u x * (-(dot2 n v) ^ 2 - u ^ 2 * (dot2 t v) ^ 2 +
        (-(dot2 n y) * dot2 n v - u * (u * dot2 t y) * dot2 t v) ^ 2) ≤
      (1 / 2) * (-(dot2 n v) ^ 2 - u ^ 2 * (dot2 t v) ^ 2 +
        (-(dot2 n y) * dot2 n v - u * (u * dot2 t y) * dot2 t v) ^ 2) := by
    have hprod : (tgPhif K δ p u x - 1 / 2) *
        (-(dot2 n v) ^ 2 - u ^ 2 * (dot2 t v) ^ 2 +
          (-(dot2 n y) * dot2 n v - u * (u * dot2 t y) * dot2 t v) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [hPhi_ge]) hBnonpos
    nlinarith [hprod]
  calc tgPhif K δ p u x * (-(dot2 n v) ^ 2 - u ^ 2 * (dot2 t v) ^ 2 +
        (-(dot2 n y) * dot2 n v - u * (u * dot2 t y) * dot2 t v) ^ 2)
      ≤ (1 / 2) * (-(dot2 n v) ^ 2 - u ^ 2 * (dot2 t v) ^ 2 +
        (-(dot2 n y) * dot2 n v - u * (u * dot2 t y) * dot2 t v) ^ 2) := hPhiB
    _ ≤ (1 / 2) * (-(4 / 5 : ℝ) * u ^ 2 * eucSq v) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        exact hBle
    _ = -(2 / 5 : ℝ) * u ^ 2 * eucSq v := by ring

private lemma exp_decay_eventually (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (m : ℕ)
    (eta : ℝ) (heta : 0 < eta) :
    ∀ᶠ u in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      C * Real.exp (-c / u ^ 2) / u ^ m ≤ eta := by
  by_cases hC0 : C = 0
  · have h0 : (0 : ℝ) ≤ eta := le_of_lt heta
    filter_upwards with u
    simpa [hC0] using h0
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    let l : Filter ℝ := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    have hpos_mem : ∀ᶠ u in l, 0 < u := self_mem_nhdsWithin
    have hle1_mem : ∀ᶠ u in l, u ≤ 1 := by
      have hIio : Set.Iio (1 : ℝ) ∈ nhds (0 : ℝ) := isOpen_Iio.mem_nhds (by norm_num)
      have h := nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0) hIio
      filter_upwards [h] with u hu
      exact le_of_lt hu
    let xfun : ℝ → ℝ := fun u => c / u ^ 2
    have hx_tend : Tendsto xfun l atTop := by
      have hinv : Tendsto (fun u : ℝ => u⁻¹) l atTop := tendsto_inv_nhdsGT_zero
      have hsquare : Tendsto (fun u : ℝ => (u⁻¹) ^ 2) l atTop := by
        apply tendsto_atTop_mono' l _ hinv
        filter_upwards [hinv.eventually_ge_atTop (1 : ℝ)] with u hu
        nlinarith [sq_nonneg (u⁻¹)]
      have hmul : Tendsto (fun u : ℝ => c * (u⁻¹) ^ 2) l atTop :=
        hsquare.const_mul_atTop hc
      refine hmul.congr' ?_
      filter_upwards [hpos_mem] with u hu
      unfold xfun
      rw [div_eq_mul_inv, inv_pow]
    let eta' : ℝ := c ^ m * eta / C
    have heta' : 0 < eta' := by
      dsimp [eta']
      exact div_pos (mul_pos (pow_pos hc m) heta) hCpos
    have hzero := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp hx_tend
    have hlt := hzero.eventually_lt_const heta'
    filter_upwards [hpos_mem, hle1_mem, hlt] with u hu hu1 hltu
    have hcne : c ≠ 0 := ne_of_gt hc
    have hune : u ≠ 0 := ne_of_gt hu
    have hcpow : 0 < c ^ m := pow_pos hc m
    have hxpos : 0 < xfun u := by dsimp [xfun]; positivity
    have hpow_nonneg : 0 ≤ xfun u ^ m * Real.exp (-(xfun u)) := by positivity
    have hu_pow_le1 : u ^ m ≤ 1 := pow_le_one₀ hu.le hu1
    have hupow : (u ^ 2) ^ m = (u ^ m) ^ 2 := by
      rw [← pow_mul, mul_comm 2 m, pow_mul]
    have hmain : C * Real.exp (-c / u ^ 2) / u ^ m =
        (C / c ^ m) * u ^ m * (xfun u ^ m * Real.exp (-(xfun u))) := by
      dsimp [xfun]
      rw [div_pow, hupow]
      field_simp [hcne, hune]
    have hcoef : 0 < C / c ^ m := div_pos hCpos hcpow
    calc C * Real.exp (-c / u ^ 2) / u ^ m
        = (C / c ^ m) * u ^ m * (xfun u ^ m * Real.exp (-(xfun u))) := hmain
      _ ≤ (C / c ^ m) * 1 * (xfun u ^ m * Real.exp (-(xfun u))) := by
          apply mul_le_mul_of_nonneg_right _ hpow_nonneg
          exact mul_le_mul_of_nonneg_left hu_pow_le1 (le_of_lt hcoef)
      _ ≤ (C / c ^ m) * eta' := by
          have h1 : (C / c ^ m) * (xfun u ^ m * Real.exp (-(xfun u))) <
              (C / c ^ m) * eta' := mul_lt_mul_of_pos_left hltu hcoef
          nlinarith
      _ = eta := by
          dsimp [eta']
          field_simp

private noncomputable def tgOffBound (K : ℕ) (δ : ℝ) (k : ℕ) : ℝ :=
  ∑ p ∈ pref k, |tgOff K δ p.1 p.2|

private lemma tgOffBound_nonneg (K : ℕ) (δ : ℝ) (k : ℕ) : 0 ≤ tgOffBound K δ k := by
  unfold tgOffBound
  apply Finset.sum_nonneg
  intro p hp
  exact abs_nonneg _

private lemma tgOff_abs_le_bound (K : ℕ) (δ : ℝ) (k : ℕ) (p : Fin 3 × ℤ)
    (hp : p ∈ pref k) : |tgOff K δ p.1 p.2| ≤ tgOffBound K δ k := by
  unfold tgOffBound
  exact Finset.single_le_sum (s := pref k) (f := fun q : Fin 3 × ℤ => |tgOff K δ q.1 q.2|)
    (fun q hq => abs_nonneg _) hp

private lemma det2_tgN_tgT (K : ℕ) (δ : ℝ) (p : Fin 3 × ℤ) :
    det2 (tgN K δ p.1 p.2) (tgT K δ p.1 p.2) = 1 := by
  rw [tgT_eq_rot90]
  have h : det2 (tgN K δ p.1 p.2) (rot90 (tgN K δ p.1 p.2)) =
      dot2 (tgN K δ p.1 p.2) (tgN K δ p.1 p.2) := by
    simp [det2, rot90, dot2, Fin.sum_univ_two]
  rw [h, tgN_dotN]

private lemma vec_eq_tg_basis (K : ℕ) (δ : ℝ) (p : Fin 3 × ℤ) (v : Vec 2) :
    v = fun j => dot2 (tgN K δ p.1 p.2) v * tgN K δ p.1 p.2 j +
      dot2 (tgT K δ p.1 p.2) v * tgT K δ p.1 p.2 j := by
  let n := tgN K δ p.1 p.2
  let t := tgT K δ p.1 p.2
  let w : Vec 2 := fun j => v j - (dot2 n v * n j + dot2 t v * t j)
  have hwN : dot2 n w = 0 := by
    have h1 : dot2 n w = dot2 n v - dot2 n (fun j => dot2 n v * n j + dot2 t v * t j) := by
      simp [w, dot2, Fin.sum_univ_two]
      ring
    rw [h1, dot2_lin_right n t n (dot2 n v) (dot2 t v)]
    rw [tgN_dotN, tgN_dotT]
    ring
  have hwT : dot2 t w = 0 := by
    have h1 : dot2 t w = dot2 t v - dot2 t (fun j => dot2 n v * n j + dot2 t v * t j) := by
      simp [w, dot2, Fin.sum_univ_two]
      ring
    rw [h1, dot2_lin_right n t t (dot2 n v) (dot2 t v)]
    rw [tgT_dotN, tgT_dotT]
    ring
  have hw0 : w = 0 := tg_span K δ p.1 p.2 w hwN hwT
  funext j
  have hj := congr_fun hw0 j
  dsimp [w] at hj
  linarith

private lemma dot2_tgT_tgN_eq_det2 (K : ℕ) (δ : ℝ) (p q : Fin 3 × ℤ) :
    dot2 (tgT K δ p.1 p.2) (tgN K δ q.1 q.2) =
      det2 (tgN K δ p.1 p.2) (tgN K δ q.1 q.2) := by
  let n := tgN K δ p.1 p.2
  let t := tgT K δ p.1 p.2
  let nq := tgN K δ q.1 q.2
  change dot2 t nq = det2 n nq
  have hq : nq = fun j => dot2 n nq * n j + dot2 t nq * t j :=
    vec_eq_tg_basis K δ p nq
  rw [hq]
  have hleft : dot2 t (fun j => dot2 n nq * n j + dot2 t nq * t j) = dot2 t nq := by
    rw [dot2_lin_right n t t (dot2 n nq) (dot2 t nq)]
    rw [tgT_dotN, tgT_dotT]
    ring
  have hlin : det2 n (fun j => dot2 n nq * n j + dot2 t nq * t j) =
      dot2 n nq * det2 n n + dot2 t nq * det2 n t := by
    simp [det2]
    ring
  rw [hleft, hlin, det2_self]
  have hnt : det2 n t = 1 := det2_tgN_tgT K δ p
  rw [hnt]
  ring

private lemma abs_dot2_le_two_of_unit (u v : Vec 2) (hu : dot2 u u = 1)
    (hv : dot2 v v = 1) : |dot2 u v| ≤ 2 := by
  have h := abs_dot2_le_two_mul u v hu (by norm_num : (0 : ℝ) ≤ 1)
    (unit_coord_abs_le_one v hv 0) (unit_coord_abs_le_one v hv 1)
  norm_num at h ⊢
  exact h

private lemma tgCenter_coord_abs_le (K : ℕ) (δ : ℝ) (k : ℕ) (p : Fin 3 × ℤ)
    (u : ℝ) (j : Fin 2) (hp : p ∈ pref k) (hu : 0 < u) :
    |tgCenter K δ p u j| ≤ tgOffBound K δ k + 1 / u := by
  have ho := tgOff_abs_le_bound K δ k p hp
  have hn := unit_coord_abs_le_one (tgN K δ p.1 p.2) (tgN_dotN K δ p.1 p.2) j
  have ht := unit_coord_abs_le_one (tgT K δ p.1 p.2) (tgT_dotT K δ p.1 p.2) j
  have h1u : |1 / u| = 1 / u := abs_of_pos (one_div_pos.mpr hu)
  unfold tgCenter
  calc |tgOff K δ p.1 p.2 * tgN K δ p.1 p.2 j +
        (1 / u) * tgT K δ p.1 p.2 j|
      ≤ |tgOff K δ p.1 p.2 * tgN K δ p.1 p.2 j| +
          |(1 / u) * tgT K δ p.1 p.2 j| := abs_add_le _ _
    _ = |tgOff K δ p.1 p.2| * |tgN K δ p.1 p.2 j| +
          |1 / u| * |tgT K δ p.1 p.2 j| := by rw [abs_mul, abs_mul]
    _ ≤ tgOffBound K δ k * 1 + (1 / u) * 1 := by
        apply add_le_add
        · exact mul_le_mul ho hn (abs_nonneg _) (tgOffBound_nonneg K δ k)
        · rw [h1u]
          exact mul_le_mul_of_nonneg_left ht (le_of_lt (one_div_pos.mpr hu))
    _ = tgOffBound K δ k + 1 / u := by ring

private lemma tgBox_coord_abs_le (K : ℕ) (δ : ℝ) (k : ℕ) (p0 : Fin 3 × ℤ)
    (u : ℝ) (x : Vec 2) (j : Fin 2) (hp0 : p0 ∈ pref k) (hu : 0 < u)
    (hx : |x j - tgCenter K δ p0 u j| ≤ 1 / 25) :
    |x j| ≤ tgOffBound K δ k + 1 / u + 1 / 25 := by
  have hc := tgCenter_coord_abs_le K δ k p0 u j hp0 hu
  have hsplit : x j = (x j - tgCenter K δ p0 u j) + tgCenter K δ p0 u j := by ring
  rw [hsplit]
  calc |(x j - tgCenter K δ p0 u j) + tgCenter K δ p0 u j|
      ≤ |x j - tgCenter K δ p0 u j| + |tgCenter K δ p0 u j| := abs_add_le _ _
    _ ≤ 1 / 25 + (tgOffBound K δ k + 1 / u) := add_le_add hx hc
    _ = tgOffBound K δ k + 1 / u + 1 / 25 := by ring

private noncomputable def tgM (K : ℕ) (δ : ℝ) (k : ℕ) : ℝ :=
  3 * tgOffBound K δ k + 2 / 25

private noncomputable def tgAconst (K : ℕ) (δ : ℝ) (k : ℕ) : ℝ :=
  3 * tgOffBound K δ k + 2 / 25 + 2

private noncomputable def tgCconst (K : ℕ) (δ : ℝ) (k : ℕ) : ℝ :=
  2 * tgOffBound K δ k + 2 / 25 + 3

private noncomputable def tgHconst (K : ℕ) (δ : ℝ) (k : ℕ) : ℝ :=
  1 + 2 * ((tgAconst K δ k) ^ 2 + (tgCconst K δ k) ^ 2)

private lemma tgM_pos (K : ℕ) (δ : ℝ) (k : ℕ) : 0 < tgM K δ k := by
  have hO := tgOffBound_nonneg K δ k
  unfold tgM
  norm_num
  linarith

private lemma tgAconst_pos (K : ℕ) (δ : ℝ) (k : ℕ) : 0 < tgAconst K δ k := by
  have hO := tgOffBound_nonneg K δ k
  unfold tgAconst
  norm_num
  linarith

private lemma tgCconst_pos (K : ℕ) (δ : ℝ) (k : ℕ) : 0 < tgCconst K δ k := by
  have hO := tgOffBound_nonneg K δ k
  unfold tgCconst
  norm_num
  linarith

private lemma tgHconst_nonneg (K : ℕ) (δ : ℝ) (k : ℕ) : 0 ≤ tgHconst K δ k := by
  unfold tgHconst
  have hA := tgAconst_pos K δ k
  have hC := tgCconst_pos K δ k
  nlinarith [sq_nonneg (tgAconst K δ k), sq_nonneg (tgCconst K δ k)]

private lemma other_residual_decomp (K : ℕ) (δ : ℝ) (p0 q : Fin 3 × ℤ)
    (u : ℝ) (x : Vec 2) :
    dot2 (tgN K δ q.1 q.2) x - tgOff K δ q.1 q.2 =
      (1 / u) * dot2 (tgN K δ q.1 q.2) (tgT K δ p0.1 p0.2) +
        (tgOff K δ p0.1 p0.2 * dot2 (tgN K δ q.1 q.2) (tgN K δ p0.1 p0.2) +
          dot2 (tgN K δ q.1 q.2) (fun j => x j - tgCenter K δ p0 u j) -
          tgOff K δ q.1 q.2) := by
  unfold tgCenter
  simp [dot2, Fin.sum_univ_two]
  ring

private lemma other_residual_lower (K : ℕ) (δ : ℝ) (k : ℕ) (p0 q : Fin 3 × ℤ)
    (theta : ℝ) (hθ : 0 < theta) (hp0 : p0 ∈ pref k) (hq : q ∈ pref k) (hpq : p0 ≠ q)
    (hsep_pq : theta ≤ |det2 (tgN K δ p0.1 p0.2) (tgN K δ q.1 q.2)|)
    (u : ℝ) (x : Vec 2) (hu : 0 < u) (hu1 : u ≤ 1)
    (huM : u ≤ theta / (2 * tgM K δ k))
    (hx0 : |x 0 - tgCenter K δ p0 u 0| ≤ 1 / 25)
    (hx1 : |x 1 - tgCenter K δ p0 u 1| ≤ 1 / 25) :
    theta / (2 * u) ≤ |dot2 (tgN K δ q.1 q.2) x - tgOff K δ q.1 q.2| := by
  let O := tgOffBound K δ k
  let n0 := tgN K δ p0.1 p0.2
  let t0 := tgT K δ p0.1 p0.2
  let nq := tgN K δ q.1 q.2
  let tq := tgT K δ q.1 q.2
  have hO : 0 ≤ O := tgOffBound_nonneg K δ k
  have hMpos : 0 < tgM K δ k := tgM_pos K δ k
  have hMdef : tgM K δ k = 3 * O + 2 / 25 := rfl
  have ho0 : |tgOff K δ p0.1 p0.2| ≤ O := tgOff_abs_le_bound K δ k p0 hp0
  have hoq : |tgOff K δ q.1 q.2| ≤ O := tgOff_abs_le_bound K δ k q hq
  have hndot : |dot2 nq n0| ≤ 2 :=
    abs_dot2_le_two_of_unit nq n0 (tgN_dotN K δ q.1 q.2) (tgN_dotN K δ p0.1 p0.2)
  have hx0' : |x 0| ≤ O + 1 / u + 1 / 25 := by
    have htmp := tgBox_coord_abs_le K δ k p0 u x 0 hp0 hu hx0
    simpa [O] using htmp
  have hx1' : |x 1| ≤ O + 1 / u + 1 / 25 := by
    have htmp := tgBox_coord_abs_le K δ k p0 u x 1 hp0 hu hx1
    simpa [O] using htmp
  have hy : |dot2 nq (fun j => x j - tgCenter K δ p0 u j)| ≤ 2 / 25 := by
    have h := abs_dot2_le_two_mul nq (fun j => x j - tgCenter K δ p0 u j)
      (tgN_dotN K δ q.1 q.2) (by norm_num : (0 : ℝ) ≤ 1 / 25) hx0 hx1
    norm_num at h ⊢
    exact h
  have hB : |tgOff K δ p0.1 p0.2 * dot2 nq n0 +
      dot2 nq (fun j => x j - tgCenter K δ p0 u j) - tgOff K δ q.1 q.2| ≤ tgM K δ k := by
    rw [hMdef]
    have htri : |tgOff K δ p0.1 p0.2 * dot2 nq n0 +
        dot2 nq (fun j => x j - tgCenter K δ p0 u j) - tgOff K δ q.1 q.2| ≤
        |tgOff K δ p0.1 p0.2 * dot2 nq n0| +
        |dot2 nq (fun j => x j - tgCenter K δ p0 u j)| + |tgOff K δ q.1 q.2| := by
      have h1 := abs_add_le (tgOff K δ p0.1 p0.2 * dot2 nq n0 +
        dot2 nq (fun j => x j - tgCenter K δ p0 u j)) (-tgOff K δ q.1 q.2)
      have h2 := abs_add_le (tgOff K δ p0.1 p0.2 * dot2 nq n0)
        (dot2 nq (fun j => x j - tgCenter K δ p0 u j))
      rw [abs_neg] at h1
      have h1' : |tgOff K δ p0.1 p0.2 * dot2 nq n0 +
          dot2 nq (fun j => x j - tgCenter K δ p0 u j) - tgOff K δ q.1 q.2| ≤
          |tgOff K δ p0.1 p0.2 * dot2 nq n0 +
            dot2 nq (fun j => x j - tgCenter K δ p0 u j)| + |tgOff K δ q.1 q.2| := by
        simpa [sub_eq_add_neg] using h1
      linarith
    have hprod : |tgOff K δ p0.1 p0.2 * dot2 nq n0| ≤ O * 2 := by
      rw [abs_mul]
      exact mul_le_mul ho0 hndot (abs_nonneg _) hO
    linarith
  have hT : theta / u ≤ |(1 / u) * dot2 nq t0| := by
    have hdet : dot2 nq t0 = det2 n0 nq := by
      rw [dot2_comm]
      exact dot2_tgT_tgN_eq_det2 K δ p0 q
    have hdetabs : theta ≤ |dot2 nq t0| := by
      rw [hdet]
      exact hsep_pq
    have h1uabs : |(1 / u) * dot2 nq t0| = (1 / u) * |dot2 nq t0| := by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hu)]
    rw [h1uabs]
    have h1upos : 0 ≤ 1 / u := le_of_lt (one_div_pos.mpr hu)
    have hmain : theta / u = (1 / u) * theta := by
      field_simp [ne_of_gt hu]
    rw [hmain]
    exact mul_le_mul_of_nonneg_left hdetabs h1upos
  have hMle : tgM K δ k ≤ theta / (2 * u) := by
    have h2Mpos : 0 < 2 * tgM K δ k := mul_pos (by norm_num) hMpos
    have h2upos : 0 < 2 * u := mul_pos (by norm_num) hu
    rw [le_div_iff₀ h2Mpos] at huM
    rw [le_div_iff₀ h2upos]
    nlinarith [huM]
  have hdec := other_residual_decomp K δ p0 q u x
  rw [hdec]
  let T : ℝ := (1 / u) * dot2 nq t0
  let B : ℝ := tgOff K δ p0.1 p0.2 * dot2 nq n0 +
          dot2 nq (fun j => x j - tgCenter K δ p0 u j) - tgOff K δ q.1 q.2
  have htri : |T| ≤ |T + B| + |B| := by
    have h := abs_add_le (T + B) (-B)
    have hsub : (T + B) + (-B) = T := by ring
    rw [hsub, abs_neg] at h
    exact h
  have hT' : theta / u ≤ |T| := hT
  have hB' : |B| ≤ tgM K δ k := hB
  have hhalf : theta / u = 2 * (theta / (2 * u)) := by
    field_simp [ne_of_gt hu]
  have : theta / (2 * u) ≤ theta / u - tgM K δ k := by linarith
  linarith

private lemma other_quad_abs_le (A C u α β Ac Cc : ℝ)
    (hA : |A| ≤ Ac / u) (hC : |C| ≤ Cc)
    (hu : 0 < u) (hu1 : u ≤ 1) (_hAc : 0 ≤ Ac) (_hCc : 0 ≤ Cc) :
    |-(α ^ 2) - u ^ 2 * β ^ 2 + (-A * α - u * C * β) ^ 2| ≤
      (1 + 2 * (Ac ^ 2 + Cc ^ 2)) * (1 / u ^ 2) * (α ^ 2 + β ^ 2) := by
  have hu2pos : 0 < u ^ 2 := by positivity
  have hAu : |A| * u ≤ Ac := (le_div_iff₀ hu).mp hA
  have hAu2 : A ^ 2 * u ^ 2 ≤ Ac ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ |A| * u) hAu 2
    have hsq : (|A| * u) ^ 2 = A ^ 2 * u ^ 2 := by rw [mul_pow, sq_abs]
    rwa [hsq] at h
  have hC2 : C ^ 2 ≤ Cc ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg C) hC 2
    rwa [sq_abs] at h
  have hu2 : u ^ 2 ≤ 1 := by
    have hnonneg : 0 ≤ u * (1 - u) := mul_nonneg (le_of_lt hu) (by linarith)
    nlinarith
  have hu4 : u ^ 4 ≤ 1 := by
    have h : (u ^ 2) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (sq_nonneg u) hu2 2
    have h' : (u ^ 2) ^ 2 = u ^ 4 := by ring
    have h1 : (1 : ℝ) ^ 2 = 1 := by norm_num
    rwa [h', h1] at h
  have hLu : |A * u * α + u ^ 2 * C * β| ≤ Ac * |α| + Cc * |β| := by
    have htri : |A * u * α + u ^ 2 * C * β| ≤ |A * u * α| + |u ^ 2 * C * β| :=
      abs_add_le _ _
    have hAu_abs : |A| * |u| ≤ Ac := by
      rw [abs_of_pos hu]
      exact hAu
    have h1 : |A * u * α| ≤ Ac * |α| := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right hAu_abs (abs_nonneg α)
    have h2 : |u ^ 2 * C * β| ≤ Cc * |β| := by
      rw [abs_mul, abs_mul]
      have hu2abs : |u ^ 2| ≤ 1 := by rw [abs_of_pos hu2pos]; exact hu2
      have hprod : |u ^ 2| * |C| ≤ 1 * Cc :=
        mul_le_mul hu2abs hC (abs_nonneg _) zero_le_one
      nlinarith [hprod, abs_nonneg β]
    linarith
  have hLs_sq : (A * u * α + u ^ 2 * C * β) ^ 2 ≤
      2 * (Ac ^ 2 * α ^ 2 + Cc ^ 2 * β ^ 2) := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hLu 2
    have hrhs : (Ac * |α| + Cc * |β|) ^ 2 ≤ 2 * (Ac ^ 2 * α ^ 2 + Cc ^ 2 * β ^ 2) := by
      have hsqA : (Ac * |α|) ^ 2 = Ac ^ 2 * α ^ 2 := by rw [mul_pow, sq_abs]
      have hsqC : (Cc * |β|) ^ 2 = Cc ^ 2 * β ^ 2 := by rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg (Ac * |α| - Cc * |β|)]
    have hleft : (|A * u * α + u ^ 2 * C * β|) ^ 2 =
        (A * u * α + u ^ 2 * C * β) ^ 2 := sq_abs _
    linarith
  have hBabs : |-(α ^ 2) - u ^ 2 * β ^ 2 + (-A * α - u * C * β) ^ 2| ≤
      α ^ 2 + u ^ 2 * β ^ 2 + (-A * α - u * C * β) ^ 2 := by
    have h1 := abs_add_le (-(α ^ 2) - u ^ 2 * β ^ 2) ((-A * α - u * C * β) ^ 2)
    have h2 : |-(α ^ 2) - u ^ 2 * β ^ 2| = α ^ 2 + u ^ 2 * β ^ 2 := by
      rw [abs_of_nonpos]
      · ring
      · nlinarith [sq_nonneg α, sq_nonneg β, sq_nonneg u]
    have h3 : |(-A * α - u * C * β) ^ 2| = (-A * α - u * C * β) ^ 2 :=
      abs_of_nonneg (sq_nonneg _)
    linarith
  have hmul : |-(α ^ 2) - u ^ 2 * β ^ 2 + (-A * α - u * C * β) ^ 2| * u ^ 2 ≤
      (1 + 2 * (Ac ^ 2 + Cc ^ 2)) * (α ^ 2 + β ^ 2) := by
    have hLexp : u ^ 2 * (-A * α - u * C * β) ^ 2 =
        (A * u * α + u ^ 2 * C * β) ^ 2 := by ring
    have hmul_b := mul_le_mul_of_nonneg_left hBabs hu2pos.le
    have hua : u ^ 2 * α ^ 2 ≤ 1 * α ^ 2 :=
      mul_le_mul_of_nonneg_right hu2 (sq_nonneg α)
    have hub : u ^ 4 * β ^ 2 ≤ 1 * β ^ 2 :=
      mul_le_mul_of_nonneg_right hu4 (sq_nonneg β)
    have hbound : u ^ 2 * (α ^ 2 + u ^ 2 * β ^ 2 + (-A * α - u * C * β) ^ 2) ≤
        (1 + 2 * (Ac ^ 2 + Cc ^ 2)) * (α ^ 2 + β ^ 2) := by
      rw [show u ^ 2 * (α ^ 2 + u ^ 2 * β ^ 2 + (-A * α - u * C * β) ^ 2) =
          u ^ 2 * α ^ 2 + u ^ 4 * β ^ 2 + u ^ 2 * (-A * α - u * C * β) ^ 2 by ring]
      rw [hLexp]
      nlinarith [hLs_sq, hua, hub, sq_nonneg α, sq_nonneg β, sq_nonneg Ac, sq_nonneg Cc]
    linarith
  have hfinal : |-(α ^ 2) - u ^ 2 * β ^ 2 + (-A * α - u * C * β) ^ 2| ≤
      ((1 + 2 * (Ac ^ 2 + Cc ^ 2)) * (α ^ 2 + β ^ 2)) / u ^ 2 := by
    apply (le_div_iff₀ hu2pos).mpr
    exact hmul
  calc |-(α ^ 2) - u ^ 2 * β ^ 2 + (-A * α - u * C * β) ^ 2|
      ≤ ((1 + 2 * (Ac ^ 2 + Cc ^ 2)) * (α ^ 2 + β ^ 2)) / u ^ 2 := hfinal
    _ = (1 + 2 * (Ac ^ 2 + Cc ^ 2)) * (1 / u ^ 2) * (α ^ 2 + β ^ 2) := by
        field_simp [ne_of_gt hu2pos]

private lemma tgPhif_le_exp_of_residual (K : ℕ) (δ : ℝ) (p : Fin 3 × ℤ)
    (u : ℝ) (x : Vec 2) (theta : ℝ) (hθ : 0 < theta) (hu : 0 < u)
    (hres : theta / (2 * u) ≤ |dot2 (tgN K δ p.1 p.2) x - tgOff K δ p.1 p.2|) :
    tgPhif K δ p u x ≤ Real.exp (-(theta ^ 2 / (8 * u ^ 2))) := by
  let A := dot2 (tgN K δ p.1 p.2) x - tgOff K δ p.1 p.2
  let C := u * dot2 (tgT K δ p.1 p.2) x - 1
  have hPhi_eq : tgPhif K δ p u x =
      Real.exp (-(1 / 2 : ℝ) * (A ^ 2 + C ^ 2)) := by
    unfold tgPhif tgPhi Phi
    rfl
  have hsq : (theta / (2 * u)) ^ 2 ≤ A ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ theta / (2 * u)) hres 2
    rwa [sq_abs] at h
  have harg : -(1 / 2 : ℝ) * (A ^ 2 + C ^ 2) ≤ -(theta ^ 2 / (8 * u ^ 2)) := by
    have hc2 : 0 ≤ C ^ 2 := sq_nonneg _
    have hhalf : -(1 / 2 : ℝ) * (theta / (2 * u)) ^ 2 = -(theta ^ 2 / (8 * u ^ 2)) := by
      field_simp [ne_of_gt hu]
      ring
    have h1 : -(1 / 2 : ℝ) * (A ^ 2 + C ^ 2) ≤ -(1 / 2 : ℝ) * (theta / (2 * u)) ^ 2 :=
      by nlinarith [hsq, hc2]
    rwa [hhalf] at h1
  rw [hPhi_eq]
  exact Real.exp_le_exp.mpr harg

private lemma tgD2f_other_bound (K : ℕ) (δ : ℝ) (k : ℕ) (p0 q : Fin 3 × ℤ)
    (theta : ℝ) (hθ : 0 < theta) (hp0 : p0 ∈ pref k) (hq : q ∈ pref k) (hpq : p0 ≠ q)
    (hsep_pq : theta ≤ |det2 (tgN K δ p0.1 p0.2) (tgN K δ q.1 q.2)|)
    (u : ℝ) (x v : Vec 2) (hu : 0 < u) (hu1 : u ≤ 1)
    (huM : u ≤ theta / (2 * tgM K δ k))
    (hx0 : |x 0 - tgCenter K δ p0 u 0| ≤ 1 / 25)
    (hx1 : |x 1 - tgCenter K δ p0 u 1| ≤ 1 / 25) :
    |((tgD2f K δ q u x) v) v| ≤
      tgHconst K δ k * (1 / u ^ 2) * Real.exp (-(theta ^ 2 / (8 * u ^ 2))) * eucSq v := by
  let O := tgOffBound K δ k
  let nq := tgN K δ q.1 q.2
  let tq := tgT K δ q.1 q.2
  let oq := tgOff K δ q.1 q.2
  let Aq := dot2 nq x - oq
  let Cq := u * dot2 tq x - 1
  let α := dot2 nq v
  let β := dot2 tq v
  have hO : 0 ≤ O := tgOffBound_nonneg K δ k
  have hoq : |oq| ≤ O := tgOff_abs_le_bound K δ k q hq
  have hx0' : |x 0| ≤ O + 1 / u + 1 / 25 := by
    have htmp := tgBox_coord_abs_le K δ k p0 u x 0 hp0 hu hx0
    simpa [O] using htmp
  have hx1' : |x 1| ≤ O + 1 / u + 1 / 25 := by
    have htmp := tgBox_coord_abs_le K δ k p0 u x 1 hp0 hu hx1
    simpa [O] using htmp
  have hbnonneg : 0 ≤ O + 1 / u + 1 / 25 := by
    have h1 : 0 ≤ 1 / u := le_of_lt (one_div_pos.mpr hu)
    linarith
  have hndotx : |dot2 nq x| ≤ 2 * (O + 1 / u + 1 / 25) :=
    abs_dot2_le_two_mul nq x (tgN_dotN K δ q.1 q.2) hbnonneg hx0' hx1'
  have hAraw : |Aq| ≤ 3 * O + 2 / u + 2 / 25 := by
    have htri := abs_sub (dot2 nq x) oq
    have h2 : 2 * (O + 1 / u + 1 / 25) = 2 * O + 2 / u + 2 / 25 := by ring
    linarith
  have hAq_le : |Aq| ≤ tgAconst K δ k / u := by
    have hAdef : tgAconst K δ k = 3 * O + 2 / 25 + 2 := rfl
    rw [hAdef, le_div_iff₀ hu]
    have hmul := mul_le_mul_of_nonneg_left hAraw (le_of_lt hu)
    have hexp : u * (3 * O + 2 / u + 2 / 25) = 3 * O * u + (2 / u) * u + 2 * u / 25 :=
      by ring
    have h2u : (2 / u) * u = 2 := by field_simp [ne_of_gt hu]
    rw [hexp, h2u] at hmul
    nlinarith [hmul, hO, hu, hu1]
  have hndott : |dot2 tq x| ≤ 2 * (O + 1 / u + 1 / 25) :=
    abs_dot2_le_two_mul tq x (tgT_dotT K δ q.1 q.2) hbnonneg hx0' hx1'
  have hCq_le : |Cq| ≤ tgCconst K δ k := by
    have htri : |Cq| ≤ u * |dot2 tq x| + 1 := by
      have h := abs_sub (u * dot2 tq x) 1
      have hval : u * |dot2 tq x| = |u * dot2 tq x| := by
        rw [abs_mul, abs_of_pos hu]
      rw [abs_one] at h
      simpa [Cq, hval] using h
    have hmul := mul_le_mul_of_nonneg_left hndott (le_of_lt hu)
    have hexp : u * (2 * (O + 1 / u + 1 / 25)) = 2 * u * O + 2 + 2 * u / 25 := by
      field_simp [ne_of_gt hu]
    rw [hexp] at hmul
    have hCdef : tgCconst K δ k = 2 * O + 2 / 25 + 3 := rfl
    rw [hCdef]
    nlinarith [htri, hmul, hO, hu, hu1]
  have hres := other_residual_lower K δ k p0 q theta hθ hp0 hq hpq hsep_pq
    u x hu hu1 huM hx0 hx1
  have hres' : theta / (2 * u) ≤ |Aq| := by simpa [Aq] using hres
  have hPhi_le : tgPhif K δ q u x ≤ Real.exp (-(theta ^ 2 / (8 * u ^ 2))) :=
    tgPhif_le_exp_of_residual K δ q u x theta hθ hu hres'
  have hPhi_nonneg : 0 ≤ tgPhif K δ q u x := by
    unfold tgPhif tgPhi Phi
    exact le_of_lt (Real.exp_pos _)
  have hBq_abs : |-(α ^ 2) - u ^ 2 * β ^ 2 + (-Aq * α - u * Cq * β) ^ 2| ≤
      tgHconst K δ k * (1 / u ^ 2) * (α ^ 2 + β ^ 2) := by
    have h := other_quad_abs_le Aq Cq u α β (tgAconst K δ k) (tgCconst K δ k)
      hAq_le hCq_le hu hu1 (le_of_lt (tgAconst_pos K δ k)) (le_of_lt (tgCconst_pos K δ k))
    have hH : 1 + 2 * ((tgAconst K δ k) ^ 2 + (tgCconst K δ k) ^ 2) =
        tgHconst K δ k := rfl
    rwa [hH] at h
  have hnt : α ^ 2 + β ^ 2 = eucSq v := tg_nt_sqsum K δ q.1 q.2 v
  have hBq_abs' : |-(α ^ 2) - u ^ 2 * β ^ 2 + (-Aq * α - u * Cq * β) ^ 2| ≤
      tgHconst K δ k * (1 / u ^ 2) * eucSq v := by
    rwa [hnt] at hBq_abs
  have hformula := tgD2f_quad K δ q u x v
  have hbound : |((tgD2f K δ q u x) v) v| ≤
      Real.exp (-(theta ^ 2 / (8 * u ^ 2))) *
        (tgHconst K δ k * (1 / u ^ 2) * eucSq v) := by
    rw [hformula, abs_mul, abs_of_nonneg hPhi_nonneg]
    change tgPhif K δ q u x * |-(α ^ 2) - u ^ 2 * β ^ 2 +
      (-Aq * α - u * Cq * β) ^ 2| ≤ _
    exact mul_le_mul hPhi_le hBq_abs' (abs_nonneg _) (le_of_lt (Real.exp_pos _))
  calc |((tgD2f K δ q u x) v) v|
      ≤ Real.exp (-(theta ^ 2 / (8 * u ^ 2))) *
          (tgHconst K δ k * (1 / u ^ 2) * eucSq v) := hbound
    _ = tgHconst K δ k * (1 / u ^ 2) *
          Real.exp (-(theta ^ 2 / (8 * u ^ 2))) * eucSq v := by ring

private lemma tgD1f_other_at_center_bound (K : ℕ) (δ : ℝ) (k : ℕ) (p0 q : Fin 3 × ℤ)
    (theta : ℝ) (hθ : 0 < theta) (hp0 : p0 ∈ pref k) (hq : q ∈ pref k) (hpq : p0 ≠ q)
    (hsep_pq : theta ≤ |det2 (tgN K δ p0.1 p0.2) (tgN K δ q.1 q.2)|)
    (u : ℝ) (h : Vec 2) (hu : 0 < u) (hu1 : u ≤ 1)
    (huM : u ≤ theta / (2 * tgM K δ k)) (hh : ∀ j : Fin 2, |h j| ≤ 1 / 25) :
    |tgD1f K δ q u (tgCenter K δ p0 u) h| ≤
      ((2 / 25) * (tgAconst K δ k + tgCconst K δ k)) * (1 / u) *
        Real.exp (-(theta ^ 2 / (8 * u ^ 2))) := by
  let O := tgOffBound K δ k
  let nq := tgN K δ q.1 q.2
  let tq := tgT K δ q.1 q.2
  let oq := tgOff K δ q.1 q.2
  let x0 := tgCenter K δ p0 u
  let Aq := dot2 nq x0 - oq
  let Cq := u * dot2 tq x0 - 1
  have hO : 0 ≤ O := tgOffBound_nonneg K δ k
  have hbnonneg : 0 ≤ O + 1 / u := by
    have h1 : 0 ≤ 1 / u := le_of_lt (one_div_pos.mpr hu)
    linarith
  have hndotx : |dot2 nq x0| ≤ 2 * (O + 1 / u) := by
    apply abs_dot2_le_two_mul nq x0 (tgN_dotN K δ q.1 q.2) hbnonneg
    · exact tgCenter_coord_abs_le K δ k p0 u 0 hp0 hu
    · exact tgCenter_coord_abs_le K δ k p0 u 1 hp0 hu
  have hAraw : |Aq| ≤ 3 * O + 2 / u := by
    have htri := abs_sub (dot2 nq x0) oq
    have hoq := tgOff_abs_le_bound K δ k q hq
    have h2 : 2 * (O + 1 / u) = 2 * O + 2 / u := by ring
    linarith
  have hAq_le : |Aq| ≤ tgAconst K δ k / u := by
    have hAdef : tgAconst K δ k = 3 * O + 2 / 25 + 2 := rfl
    rw [hAdef, le_div_iff₀ hu]
    have hmul := mul_le_mul_of_nonneg_left hAraw (le_of_lt hu)
    have hexp : u * (3 * O + 2 / u) = 3 * O * u + (2 / u) * u := by ring
    have h2u : (2 / u) * u = 2 := by field_simp [ne_of_gt hu]
    rw [hexp, h2u] at hmul
    nlinarith [hmul, hO, hu, hu1]
  have hndott : |dot2 tq x0| ≤ 2 * (O + 1 / u) := by
    apply abs_dot2_le_two_mul tq x0 (tgT_dotT K δ q.1 q.2) hbnonneg
    · exact tgCenter_coord_abs_le K δ k p0 u 0 hp0 hu
    · exact tgCenter_coord_abs_le K δ k p0 u 1 hp0 hu
  have hCq_le : |Cq| ≤ tgCconst K δ k := by
    have htri : |Cq| ≤ u * |dot2 tq x0| + 1 := by
      have h := abs_sub (u * dot2 tq x0) 1
      have hval : u * |dot2 tq x0| = |u * dot2 tq x0| := by
        rw [abs_mul, abs_of_pos hu]
      rw [abs_one] at h
      simpa [Cq, hval] using h
    have hmul := mul_le_mul_of_nonneg_left hndott (le_of_lt hu)
    have hexp : u * (2 * (O + 1 / u)) = 2 * u * O + 2 := by
      field_simp [ne_of_gt hu]
    rw [hexp] at hmul
    have hCdef : tgCconst K δ k = 2 * O + 2 / 25 + 3 := rfl
    rw [hCdef]
    nlinarith [htri, hmul, hO, hu, hu1]
  have hx0mem0 : |x0 0 - tgCenter K δ p0 u 0| ≤ 1 / 25 := by simp [x0]
  have hx0mem1 : |x0 1 - tgCenter K δ p0 u 1| ≤ 1 / 25 := by simp [x0]
  have hres := other_residual_lower K δ k p0 q theta hθ hp0 hq hpq hsep_pq
    u x0 hu hu1 huM hx0mem0 hx0mem1
  have hres' : theta / (2 * u) ≤ |Aq| := by simpa [Aq] using hres
  have hPhi_le : tgPhif K δ q u x0 ≤ Real.exp (-(theta ^ 2 / (8 * u ^ 2))) :=
    tgPhif_le_exp_of_residual K δ q u x0 theta hθ hu hres'
  have hPhi_nonneg : 0 ≤ tgPhif K δ q u x0 := by
    unfold tgPhif tgPhi Phi
    exact le_of_lt (Real.exp_pos _)
  have hnh : |dot2 nq h| ≤ 2 / 25 := by
    have h' := abs_dot2_le_two_mul nq h (tgN_dotN K δ q.1 q.2)
      (by norm_num : (0 : ℝ) ≤ 1 / 25) (hh 0) (hh 1)
    norm_num at h' ⊢
    exact h'
  have hth : |dot2 tq h| ≤ 2 / 25 := by
    have h' := abs_dot2_le_two_mul tq h (tgT_dotT K δ q.1 q.2)
      (by norm_num : (0 : ℝ) ≤ 1 / 25) (hh 0) (hh 1)
    norm_num at h' ⊢
    exact h'
  have hLvec_eq : Lvec nq tq oq u x0 h = -Aq * dot2 nq h - u * Cq * dot2 tq h := by
    rw [Lvec_apply_eq]
  have hLvec_le : |Lvec nq tq oq u x0 h| ≤
      ((2 / 25) * (tgAconst K δ k + tgCconst K δ k)) * (1 / u) := by
    have htri : |Lvec nq tq oq u x0 h| ≤
        |Aq| * |dot2 nq h| + u * |Cq| * |dot2 tq h| := by
      rw [hLvec_eq]
      have h1 := abs_add_le (-Aq * dot2 nq h) (-(u * Cq * dot2 tq h))
      have h2 : -Aq * dot2 nq h - u * Cq * dot2 tq h =
          (-Aq * dot2 nq h) + (-(u * Cq * dot2 tq h)) := by ring
      rw [h2]
      have hneg : |-(u * Cq * dot2 tq h)| = u * |Cq| * |dot2 tq h| := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos hu]
      have hpos : |-Aq * dot2 nq h| = |Aq| * |dot2 nq h| := by
        rw [abs_mul, abs_neg]
      rw [hpos, hneg] at h1
      exact h1
    have h1 : |Aq| * |dot2 nq h| ≤ (tgAconst K δ k / u) * (2 / 25) :=
      mul_le_mul hAq_le hnh (abs_nonneg _) (le_of_lt (div_pos (tgAconst_pos K δ k) hu))
    have h2 : u * |Cq| * |dot2 tq h| ≤ u * tgCconst K δ k * (2 / 25) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hCq_le (le_of_lt hu)) hth (abs_nonneg _)
        (mul_nonneg (le_of_lt hu) (le_of_lt (tgCconst_pos K δ k)))
    have h3 : u * tgCconst K δ k * (2 / 25) ≤ tgCconst K δ k * (2 / 25) :=
      by nlinarith [tgCconst_pos K δ k, hu1, hu]
    have h4 : tgCconst K δ k * (2 / 25) ≤ tgCconst K δ k * (2 / 25) * (1 / u) := by
      have h1u : 1 ≤ 1 / u := by
        rw [le_div_iff₀ hu]
        linarith
      have hnonneg : 0 ≤ tgCconst K δ k * (2 / 25) :=
        mul_nonneg (le_of_lt (tgCconst_pos K δ k)) (by norm_num)
      nlinarith
    have h5 : (tgAconst K δ k / u) * (2 / 25) = (2 / 25) * tgAconst K δ k * (1 / u) :=
      by field_simp [ne_of_gt hu]
    nlinarith [htri, h1, h2, h3, h4, h5]
  have hD1_eq : tgD1f K δ q u x0 h = tgPhif K δ q u x0 * Lvec nq tq oq u x0 h := by
    rw [tgD1f]
    change (D1vec nq tq oq u x0) h = tgPhif K δ q u x0 * Lvec nq tq oq u x0 h
    rw [D1vec]
    rw [smul_apply, smul_eq_mul]
    rfl
  have hbound : |tgD1f K δ q u x0 h| ≤
      Real.exp (-(theta ^ 2 / (8 * u ^ 2))) *
        (((2 / 25) * (tgAconst K δ k + tgCconst K δ k)) * (1 / u)) := by
    rw [hD1_eq, abs_mul, abs_of_nonneg hPhi_nonneg]
    exact mul_le_mul hPhi_le hLvec_le (abs_nonneg _) (le_of_lt (Real.exp_pos _))
  calc |tgD1f K δ q u x0 h|
      ≤ Real.exp (-(theta ^ 2 / (8 * u ^ 2))) *
          (((2 / 25) * (tgAconst K δ k + tgCconst K δ k)) * (1 / u)) := hbound
    _ = ((2 / 25) * (tgAconst K δ k + tgCconst K δ k)) * (1 / u) *
          Real.exp (-(theta ^ 2 / (8 * u ^ 2))) := by ring

end GmmUniversal
