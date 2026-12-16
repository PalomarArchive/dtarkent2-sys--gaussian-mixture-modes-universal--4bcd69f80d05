module

public import Lemmas.Planar.CrossAux5

@[expose] public section

set_option autoImplicit false

namespace GmmUniversal

lemma du_neg_at_pos_b {k : ℕ} {c c' c'' : Fin 3} (hc : c ≠ c')
    (h1 : c'' ≠ c) (h2 : c'' ≠ c') {i j : ℤ} (hi : i ∈ ivs k c) (hj : j ∈ ivs k c')
    {ch : CrossChart c c' i j} {v : ℝ} (hv : |v| ≤ 9 / 50) :
    fderiv ℝ (fun y => ridgeSum k (ch.pt y))
      (fun kk : Fin 2 => if kk = 0 then (9 / 50 : ℝ) else v) dirU < 0 := by
  set y : Vec 2 := fun kk : Fin 2 => if kk = 0 then (9 / 50 : ℝ) else v with hydef
  have hy0 : y 0 = 9 / 50 := by simp [y]
  have hy1 : y 1 = v := by simp [y]
  have hy0abs : |y 0| ≤ 9 / 50 := by rw [hy0]; norm_num
  have hy1abs : |y 1| ≤ 9 / 50 := by rw [hy1]; exact hv
  have hrest := du_rest_abs_le (k := k) hc h1 h2 hi hj (ch := ch) y hy0abs hy1abs
  have hpt0 : ridgeRes c i (ch.pt y) = y 0 := ch.pt_res_c y
  rw [hpt0, hy0] at hrest
  have hle := (abs_le.mp hrest).2
  have hq := qR_at_9_50_ge
  have hmargin := cross_bdry_margin
  linarith

lemma du_pos_at_neg_b {k : ℕ} {c c' c'' : Fin 3} (hc : c ≠ c')
    (h1 : c'' ≠ c) (h2 : c'' ≠ c') {i j : ℤ} (hi : i ∈ ivs k c) (hj : j ∈ ivs k c')
    {ch : CrossChart c c' i j} {v : ℝ} (hv : |v| ≤ 9 / 50) :
    0 < fderiv ℝ (fun y => ridgeSum k (ch.pt y))
      (fun kk : Fin 2 => if kk = 0 then (-(9 / 50) : ℝ) else v) dirU := by
  set y : Vec 2 := fun kk : Fin 2 => if kk = 0 then (-(9 / 50) : ℝ) else v with hydef
  have hy0 : y 0 = -(9 / 50) := by simp [y]
  have hy1 : y 1 = v := by simp [y]
  have hy0abs : |y 0| ≤ 9 / 50 := by rw [hy0]; norm_num
  have hy1abs : |y 1| ≤ 9 / 50 := by rw [hy1]; exact hv
  have hrest := du_rest_abs_le (k := k) hc h1 h2 hi hj (ch := ch) y hy0abs hy1abs
  have hpt0 : ridgeRes c i (ch.pt y) = y 0 := ch.pt_res_c y
  have hy0' : y 0 = -(9 / 50 : ℝ) := hy0
  rw [hpt0, hy0'] at hrest
  have hneg : qR (-(9 / 50 : ℝ)) = - qR (9 / 50) := qR_neg (9 / 50)
  rw [hneg] at hrest
  have hle := (abs_le.mp hrest).1
  have hq := qR_at_9_50_ge
  have hmargin := cross_bdry_margin
  linarith

lemma dv_neg_at_pos_b {k : ℕ} {c c' c'' : Fin 3} (hc : c ≠ c')
    (h1 : c'' ≠ c) (h2 : c'' ≠ c') {i j : ℤ} (hi : i ∈ ivs k c) (hj : j ∈ ivs k c')
    {ch : CrossChart c c' i j} {u : ℝ} (hu : |u| ≤ 9 / 50) :
    fderiv ℝ (fun y => ridgeSum k (ch.pt y))
      (fun kk : Fin 2 => if kk = 1 then (9 / 50 : ℝ) else u) dirV < 0 := by
  set y : Vec 2 := fun kk : Fin 2 => if kk = 1 then (9 / 50 : ℝ) else u with hydef
  have hy0 : y 0 = u := by simp [y]
  have hy1 : y 1 = 9 / 50 := by simp [y]
  have hy0abs : |y 0| ≤ 9 / 50 := by rw [hy0]; exact hu
  have hy1abs : |y 1| ≤ 9 / 50 := by rw [hy1]; norm_num
  have hrest := dv_rest_abs_le (k := k) hc h1 h2 hi hj (ch := ch) y hy0abs hy1abs
  have hpt1 : ridgeRes c' j (ch.pt y) = y 1 := ch.pt_res_c' y
  rw [hpt1, hy1] at hrest
  have hle := (abs_le.mp hrest).2
  have hq := qR_at_9_50_ge
  have hmargin := cross_bdry_margin
  linarith

lemma dv_pos_at_neg_b {k : ℕ} {c c' c'' : Fin 3} (hc : c ≠ c')
    (h1 : c'' ≠ c) (h2 : c'' ≠ c') {i j : ℤ} (hi : i ∈ ivs k c) (hj : j ∈ ivs k c')
    {ch : CrossChart c c' i j} {u : ℝ} (hu : |u| ≤ 9 / 50) :
    0 < fderiv ℝ (fun y => ridgeSum k (ch.pt y))
      (fun kk : Fin 2 => if kk = 1 then (-(9 / 50) : ℝ) else u) dirV := by
  set y : Vec 2 := fun kk : Fin 2 => if kk = 1 then (-(9 / 50) : ℝ) else u with hydef
  have hy0 : y 0 = u := by simp [y]
  have hy1 : y 1 = -(9 / 50) := by simp [y]
  have hy0abs : |y 0| ≤ 9 / 50 := by rw [hy0]; exact hu
  have hy1abs : |y 1| ≤ 9 / 50 := by rw [hy1]; norm_num
  have hrest := dv_rest_abs_le (k := k) hc h1 h2 hi hj (ch := ch) y hy0abs hy1abs
  have hpt1 : ridgeRes c' j (ch.pt y) = y 1 := ch.pt_res_c' y
  have hy1' : y 1 = -(9 / 50 : ℝ) := hy1
  rw [hpt1, hy1'] at hrest
  have hneg : qR (-(9 / 50 : ℝ)) = - qR (9 / 50) := qR_neg (9 / 50)
  rw [hneg] at hrest
  have hle := (abs_le.mp hrest).1
  have hq := qR_at_9_50_ge
  have hmargin := cross_bdry_margin
  linarith

end GmmUniversal
