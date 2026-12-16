module

public import Lemmas.Defs
public import Lemmas.Planar.Defs
public import Lemmas.Planar.RidgeDefs
public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace GmmUniversal

theorem dot2_comm (u v : Vec 2) : dot2 u v = dot2 v u := by
  simp [dot2, Fin.sum_univ_two]
  ring

theorem dirn_dot_dirt (c : Fin 3) : dot2 (dirn c) (dirt c) = 0 := by
  rw [dot2_comm, dirt_dot_dirn]

theorem dirt_dot_dirn' (c : Fin 3) : dot2 (dirt c) (dirn c) = 0 := dirt_dot_dirn c

theorem dot2_sub_lin (p u v w : Vec 2) (a b : ℝ) :
    dot2 p (fun j => w j - (a * u j + b * v j)) =
      dot2 p w - a * dot2 p u - b * dot2 p v := by
  simp [dot2, Fin.sum_univ_two]
  ring

theorem quadForm_rank1_add (u v w : Vec 2) (lam : ℝ) :
    quadForm (fun a b : Fin 2 => u a * u b + lam * (v a * v b)) w =
      (dot2 u w) ^ 2 + lam * (dot2 v w) ^ 2 := by
  simp [quadForm, dot2, Fin.sum_univ_two]
  ring

noncomputable def gaussPrecMat (S : ℝ) (c : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun a b => dirn c a * dirn c b + (1 / S ^ 2) * (dirt c a * dirt c b)

theorem gaussPrecMat_symm (S : ℝ) (c : Fin 3) :
    ∀ i j, gaussPrecMat S c i j = gaussPrecMat S c j i := by
  intro i j
  simp [gaussPrecMat]
  ring

theorem dirn_dirt_indep (c : Fin 3) (v : Vec 2)
    (h1 : dot2 (dirn c) v = 0) (h2 : dot2 (dirt c) v = 0) :
    v = 0 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hid0 : v 0 = dirt c 1 * dot2 (dirn c) v - dirn c 1 * dot2 (dirt c) v := by
    fin_cases c <;> simp [dot2, dirn, dirt, Fin.sum_univ_two] <;> ring_nf <;>
      rw [h3] <;> ring
  have hid1 : v 1 = -(dirt c 0) * dot2 (dirn c) v + dirn c 0 * dot2 (dirt c) v := by
    fin_cases c <;> simp [dot2, dirn, dirt, Fin.sum_univ_two] <;> ring_nf <;>
      rw [h3] <;> ring
  have h0 : v 0 = 0 := by rw [hid0, h1, h2]; simp
  have h1' : v 1 = 0 := by rw [hid1, h1, h2]; simp
  funext i
  fin_cases i
  · change v 0 = 0
    exact h0
  · change v 1 = 0
    exact h1'

theorem gaussPrecMat_pos (S : ℝ) (hS : 0 < S) (c : Fin 3) :
    ∀ v : Vec 2, (∃ i, v i ≠ 0) → 0 < quadForm (gaussPrecMat S c) v := by
  intro v hv
  have hq : quadForm (gaussPrecMat S c) v =
      (dot2 (dirn c) v) ^ 2 + (1 / S ^ 2) * (dot2 (dirt c) v) ^ 2 := by
    change quadForm (fun a b : Fin 2 => dirn c a * dirn c b +
      (1 / S ^ 2) * (dirt c a * dirt c b)) v = _
    exact quadForm_rank1_add (dirn c) (dirt c) v (1 / S ^ 2)
  rw [hq]
  have hlam : 0 < (1 : ℝ) / S ^ 2 := by positivity
  have hs1 : 0 ≤ (dot2 (dirn c) v) ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ (1 / S ^ 2) * (dot2 (dirt c) v) ^ 2 :=
    mul_nonneg (le_of_lt hlam) (sq_nonneg _)
  by_contra hle
  have hle' : (dot2 (dirn c) v) ^ 2 + (1 / S ^ 2) * (dot2 (dirt c) v) ^ 2 ≤ 0 :=
    le_of_not_gt hle
  have h1sq : (dot2 (dirn c) v) ^ 2 = 0 := by nlinarith
  have h2prod : (1 / S ^ 2) * (dot2 (dirt c) v) ^ 2 = 0 := by nlinarith
  have h1 : dot2 (dirn c) v = 0 := by
    nlinarith [sq_nonneg (dot2 (dirn c) v)]
  have hlam_ne : (1 : ℝ) / S ^ 2 ≠ 0 := by positivity
  have h2sq : (dot2 (dirt c) v) ^ 2 = 0 := (mul_eq_zero.mp h2prod).resolve_left hlam_ne
  have h2 : dot2 (dirt c) v = 0 := by
    nlinarith [sq_nonneg (dot2 (dirt c) v)]
  have hvzero : v = 0 := dirn_dirt_indep c v h1 h2
  obtain ⟨i, hi⟩ := hv
  exact hi (by rw [hvzero]; rfl)

theorem ridge_gaussian_term_exists (S : ℝ) (hS : 0 < S) (c : Fin 3) (i : ℤ) :
    ∃ g : GaussianTerm 2,
      g.mean = (fun j => ridgeOff c i * dirn c j + S * dirt c j) ∧
      (∀ x : Vec 2, g.eval x = Real.exp (-(1 / 2 : ℝ) *
        ((dot2 (dirn c) x - ridgeOff c i) ^ 2 + (dot2 (dirt c) x - S) ^ 2 / S ^ 2))) := by
  let P : PosDefMat 2 :=
    ⟨gaussPrecMat S c, gaussPrecMat_symm S c, gaussPrecMat_pos S hS c⟩
  let mean : Vec 2 := fun j => ridgeOff c i * dirn c j + S * dirt c j
  refine ⟨⟨mean, P, 1, by norm_num⟩, rfl, ?_⟩
  intro x
  have hdir : dot2 (dirn c) (fun j => x j - mean j) = dot2 (dirn c) x - ridgeOff c i := by
    change dot2 (dirn c) (fun j => x j - (ridgeOff c i * dirn c j + S * dirt c j)) = _
    rw [dot2_sub_lin (dirn c) (dirn c) (dirt c) x (ridgeOff c i) S]
    simp only [dirn_norm c, dirn_dot_dirt c]
    ring
  have hdirt : dot2 (dirt c) (fun j => x j - mean j) = dot2 (dirt c) x - S := by
    change dot2 (dirt c) (fun j => x j - (ridgeOff c i * dirn c j + S * dirt c j)) = _
    rw [dot2_sub_lin (dirt c) (dirn c) (dirt c) x (ridgeOff c i) S]
    simp only [dirt_dot_dirn' c, dirt_norm c]
    ring
  have hquad : quadForm P.mat (fun j => x j - mean j) =
      (dot2 (dirn c) x - ridgeOff c i) ^ 2 + (dot2 (dirt c) x - S) ^ 2 / S ^ 2 := by
    change quadForm (fun a b : Fin 2 => dirn c a * dirn c b +
      (1 / S ^ 2) * (dirt c a * dirt c b)) (fun j => x j - mean j) = _
    rw [quadForm_rank1_add]
    rw [hdir, hdirt]
    ring
  simp only [GaussianTerm.eval]
  change (1 : ℝ) * Real.exp (-(1 / 2 : ℝ) * quadForm P.mat (fun j => x j - mean j)) = _
  rw [hquad]
  simp

end GmmUniversal
