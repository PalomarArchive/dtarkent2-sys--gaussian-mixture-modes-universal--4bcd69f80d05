module

public import Lemmas.Defs

@[expose] public section

set_option autoImplicit false

namespace GmmUniversal

noncomputable def gf (s : ℝ) : ℝ := Real.exp (-(s ^ 2) / 2)
noncomputable def L0 : ℝ := 27 / 5
noncomputable def D0 : ℝ := 22 / 5

noncomputable def dirn (c : Fin 3) : Vec 2 :=
  fun i => if c = 0 then (if i = 0 then 1 else 0)
    else if c = 1 then (if i = 0 then -(1 / 2) else Real.sqrt 3 / 2)
    else (if i = 0 then -(1 / 2) else -(Real.sqrt 3 / 2))

noncomputable def dirt (c : Fin 3) : Vec 2 :=
  fun i => if c = 0 then (if i = 0 then 0 else 1)
    else if c = 1 then (if i = 0 then -(Real.sqrt 3 / 2) else -(1 / 2))
    else (if i = 0 then Real.sqrt 3 / 2 else -(1 / 2))

noncomputable def dot2 (u v : Vec 2) : ℝ := ∑ i : Fin 2, u i * v i

theorem frame_sum_zero : (∑ c : Fin 3, dirn c) = 0 := by
  funext i
  fin_cases i <;> simp [dirn, Fin.sum_univ_three] <;> ring

theorem frame_sqsum (v : Vec 2) :
    (∑ c : Fin 3, (dot2 (dirn c) v) ^ 2) = (3 / 2) * (v 0 ^ 2 + v 1 ^ 2) := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : dot2 (dirn 0) v = v 0 := by simp [dot2, dirn]
  have h1 : dot2 (dirn 1) v = -(1 / 2) * v 0 + (Real.sqrt 3 / 2) * v 1 := by
    simp [dot2, dirn]
  have h2 : dot2 (dirn 2) v = -(1 / 2) * v 0 + (-(Real.sqrt 3 / 2)) * v 1 := by
    simp [dot2, dirn]
  rw [Fin.sum_univ_three, h0, h1, h2]
  nlinarith [h3, sq_nonneg (v 0), sq_nonneg (v 1)]

theorem dirn_norm (c : Fin 3) : dot2 (dirn c) (dirn c) = 1 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases c <;> simp [dot2, dirn] <;> nlinarith [h3]

theorem dirt_norm (c : Fin 3) : dot2 (dirt c) (dirt c) = 1 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases c <;> simp [dot2, dirt] <;> nlinarith [h3]

theorem dirt_dot_dirn (c : Fin 3) : dot2 (dirt c) (dirn c) = 0 := by
  fin_cases c <;> simp [dot2, dirn, dirt] <;> ring

theorem planar_frame :
    (∑ c : Fin 3, dirn c) = 0 ∧
    (∀ v : Vec 2, (∑ c : Fin 3, (dot2 (dirn c) v) ^ 2) = (3 / 2) * (v 0 ^ 2 + v 1 ^ 2)) ∧
    (∀ c : Fin 3, dot2 (dirn c) (dirn c) = 1) ∧
    (∀ c : Fin 3, dot2 (dirt c) (dirt c) = 1) ∧
    (∀ c : Fin 3, dot2 (dirt c) (dirn c) = 0) :=
  ⟨frame_sum_zero, frame_sqsum, dirn_norm, dirt_norm, dirt_dot_dirn⟩

end GmmUniversal
