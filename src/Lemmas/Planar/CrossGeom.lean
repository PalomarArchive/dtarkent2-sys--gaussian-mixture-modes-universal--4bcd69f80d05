module

public import Lemmas.Defs
public import Lemmas.Planar.Defs
public import Lemmas.Planar.RidgeDefs
public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

namespace GmmUniversal

theorem cross_pt (c c' c'' : Fin 3) (hc : c ≠ c') (h1 : c'' ≠ c) (h2 : c'' ≠ c') (i j : ℤ) :
    ∃ p : Vec 2, dot2 (dirn c) p = ridgeOff c i ∧ dot2 (dirn c') p = ridgeOff c' j ∧
      ∀ l : ℤ, ridgeRes c'' l p = -L0 * (((i + j + l : ℤ) : ℝ) + 1 / 2) := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  fin_cases c <;> fin_cases c' <;> fin_cases c'' <;> simp at hc h1 h2
  · refine ⟨![L0 * (i : ℝ), (L0 / Real.sqrt 3) * (2 * (j : ℝ) + (i : ℝ))], ?_, ?_, ?_⟩
    · simp [dot2, dirn, ridgeOff, Fin.sum_univ_two] <;> field_simp [hs] <;> ring_nf
    · simp [dot2, dirn, ridgeOff, Fin.sum_univ_two] <;> field_simp [hs] <;> ring_nf
    · intro l
      simp [dot2, dirn, ridgeOff, ridgeRes, Fin.sum_univ_two] <;> field_simp [hs] <;> push_cast <;> ring_nf
  · refine ⟨![L0 * (i : ℝ), -(L0 / Real.sqrt 3) * (2 * (j : ℝ) + 1 + (i : ℝ))], ?_, ?_, ?_⟩
    · simp [dot2, dirn, ridgeOff, Fin.sum_univ_two] <;> field_simp [hs] <;> ring_nf
    · simp [dot2, dirn, ridgeOff, Fin.sum_univ_two] <;> field_simp [hs] <;> ring_nf
    · intro l
      simp [dot2, dirn, ridgeOff, ridgeRes, Fin.sum_univ_two] <;> field_simp [hs] <;> push_cast <;> ring_nf
  · refine ⟨![L0 * (j : ℝ), (L0 / Real.sqrt 3) * (2 * (i : ℝ) + (j : ℝ))], ?_, ?_, ?_⟩
    · simp [dot2, dirn, ridgeOff, Fin.sum_univ_two] <;> field_simp [hs] <;> ring_nf
    · simp [dot2, dirn, ridgeOff, Fin.sum_univ_two] <;> field_simp [hs] <;> ring_nf
    · intro l
      simp [dot2, dirn, ridgeOff, ridgeRes, Fin.sum_univ_two] <;> field_simp [hs] <;> push_cast <;> ring_nf
  · refine ⟨![-(L0 * ((i : ℝ) + (j : ℝ) + 1 / 2)), (L0 / Real.sqrt 3) * ((i : ℝ) - (j : ℝ) - 1 / 2)], ?_, ?_, ?_⟩
    · simp [dot2, dirn, ridgeOff, Fin.sum_univ_two] <;> field_simp [hs] <;> ring_nf
    · simp [dot2, dirn, ridgeOff, Fin.sum_univ_two] <;> field_simp [hs] <;> ring_nf
    · intro l
      simp [dot2, dirn, ridgeOff, ridgeRes, Fin.sum_univ_two] <;> field_simp [hs] <;> push_cast <;> ring_nf
  · refine ⟨![L0 * (j : ℝ), -(L0 / Real.sqrt 3) * (2 * (i : ℝ) + 1 + (j : ℝ))], ?_, ?_, ?_⟩
    · simp [dot2, dirn, ridgeOff, Fin.sum_univ_two] <;> field_simp [hs] <;> ring_nf
    · simp [dot2, dirn, ridgeOff, Fin.sum_univ_two] <;> field_simp [hs] <;> ring_nf
    · intro l
      simp [dot2, dirn, ridgeOff, ridgeRes, Fin.sum_univ_two] <;> field_simp [hs] <;> push_cast <;> ring_nf
  · refine ⟨![-(L0 * ((i : ℝ) + (j : ℝ) + 1 / 2)), (L0 / Real.sqrt 3) * ((j : ℝ) - (i : ℝ) - 1 / 2)], ?_, ?_, ?_⟩
    · simp [dot2, dirn, ridgeOff, Fin.sum_univ_two] <;> field_simp [hs] <;> ring_nf
    · simp [dot2, dirn, ridgeOff, Fin.sum_univ_two] <;> field_simp [hs] <;> ring_nf
    · intro l
      simp [dot2, dirn, ridgeOff, ridgeRes, Fin.sum_univ_two] <;> field_simp [hs] <;> push_cast <;> ring_nf

theorem chart_bij (c c' : Fin 3) (hc : c ≠ c') (i j : ℤ) :
    ∀ u v : ℝ, ∃! x : Vec 2, ridgeRes c i x = u ∧ ridgeRes c' j x = v := by
  intro u v
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  fin_cases c <;> fin_cases c' <;> simp at hc
  · refine ⟨![u + L0 * (i : ℝ),
      (1 / Real.sqrt 3) * (2 * (v + L0 * (j : ℝ)) + (u + L0 * (i : ℝ)))], ?_, ?_⟩
    · constructor
      · simp [ridgeRes, ridgeOff, dot2, dirn, Fin.sum_univ_two] <;> field_simp [hs] <;> ring_nf
      · simp [ridgeRes, ridgeOff, dot2, dirn, Fin.sum_univ_two] <;> field_simp [hs] <;> ring_nf
    · intro y hy
      rcases hy with ⟨hy1, hy2⟩
      funext k
      fin_cases k <;>
        (simp [ridgeRes, ridgeOff, dot2, dirn, Fin.sum_univ_two] at hy1 hy2 ⊢
         field_simp [hs] at hy1 hy2 ⊢
         nlinarith [hy1, hy2, h3, hp])
  · refine ⟨![u + L0 * (i : ℝ),
      -(1 / Real.sqrt 3) * (2 * (v + L0 * ((j : ℝ) + 1 / 2)) + (u + L0 * (i : ℝ)))], ?_, ?_⟩
    · constructor
      · simp [ridgeRes, ridgeOff, dot2, dirn, Fin.sum_univ_two] <;> field_simp [hs] <;> ring_nf
      · simp [ridgeRes, ridgeOff, dot2, dirn, Fin.sum_univ_two] <;> field_simp [hs] <;> ring_nf
    · intro y hy
      rcases hy with ⟨hy1, hy2⟩
      funext k
      fin_cases k <;>
        (simp [ridgeRes, ridgeOff, dot2, dirn, Fin.sum_univ_two] at hy1 hy2 ⊢
         field_simp [hs] at hy1 hy2 ⊢
         nlinarith [hy1, hy2, h3, hp])
  · refine ⟨![v + L0 * (j : ℝ),
      (1 / Real.sqrt 3) * (2 * (u + L0 * (i : ℝ)) + (v + L0 * (j : ℝ)))], ?_, ?_⟩
    · constructor
      · simp [ridgeRes, ridgeOff, dot2, dirn, Fin.sum_univ_two] <;> field_simp [hs] <;> ring_nf
      · simp [ridgeRes, ridgeOff, dot2, dirn, Fin.sum_univ_two] <;> field_simp [hs] <;> ring_nf
    · intro y hy
      rcases hy with ⟨hy1, hy2⟩
      funext k
      fin_cases k <;>
        (simp [ridgeRes, ridgeOff, dot2, dirn, Fin.sum_univ_two] at hy1 hy2 ⊢
         field_simp [hs] at hy1 hy2 ⊢
         nlinarith [hy1, hy2, h3, hp])
  · refine ⟨![-( (u + L0 * (i : ℝ)) + (v + L0 * ((j : ℝ) + 1 / 2))),
      (1 / Real.sqrt 3) * ((u + L0 * (i : ℝ)) - (v + L0 * ((j : ℝ) + 1 / 2)))], ?_, ?_⟩
    · constructor
      · simp [ridgeRes, ridgeOff, dot2, dirn, Fin.sum_univ_two] <;> field_simp [hs] <;> ring_nf
      · simp [ridgeRes, ridgeOff, dot2, dirn, Fin.sum_univ_two] <;> field_simp [hs] <;> ring_nf
    · intro y hy
      rcases hy with ⟨hy1, hy2⟩
      funext k
      fin_cases k <;>
        (simp [ridgeRes, ridgeOff, dot2, dirn, Fin.sum_univ_two] at hy1 hy2 ⊢
         field_simp [hs] at hy1 hy2 ⊢
         nlinarith [hy1, hy2, h3, hp])
  · refine ⟨![v + L0 * (j : ℝ),
      -(1 / Real.sqrt 3) * (2 * (u + L0 * ((i : ℝ) + 1 / 2)) + (v + L0 * (j : ℝ)))], ?_, ?_⟩
    · constructor
      · simp [ridgeRes, ridgeOff, dot2, dirn, Fin.sum_univ_two] <;> field_simp [hs] <;> ring_nf
      · simp [ridgeRes, ridgeOff, dot2, dirn, Fin.sum_univ_two] <;> field_simp [hs] <;> ring_nf
    · intro y hy
      rcases hy with ⟨hy1, hy2⟩
      funext k
      fin_cases k <;>
        (simp [ridgeRes, ridgeOff, dot2, dirn, Fin.sum_univ_two] at hy1 hy2 ⊢
         field_simp [hs] at hy1 hy2 ⊢
         nlinarith [hy1, hy2, h3, hp])
  · refine ⟨![-( (u + L0 * ((i : ℝ) + 1 / 2)) + (v + L0 * (j : ℝ))),
      (1 / Real.sqrt 3) * ((v + L0 * (j : ℝ)) - (u + L0 * ((i : ℝ) + 1 / 2)))], ?_, ?_⟩
    · constructor
      · simp [ridgeRes, ridgeOff, dot2, dirn, Fin.sum_univ_two] <;> field_simp [hs] <;> ring_nf
      · simp [ridgeRes, ridgeOff, dot2, dirn, Fin.sum_univ_two] <;> field_simp [hs] <;> ring_nf
    · intro y hy
      rcases hy with ⟨hy1, hy2⟩
      funext k
      fin_cases k <;>
        (simp [ridgeRes, ridgeOff, dot2, dirn, Fin.sum_univ_two] at hy1 hy2 ⊢
         field_simp [hs] at hy1 hy2 ⊢
         nlinarith [hy1, hy2, h3, hp])

theorem cross_third_abs_ge (c c' c'' : Fin 3) (hc : c ≠ c') (h1 : c'' ≠ c) (h2 : c'' ≠ c')
    (i j l : ℤ) (p : Vec 2)
    (hp1 : dot2 (dirn c) p = ridgeOff c i) (hp2 : dot2 (dirn c') p = ridgeOff c' j) :
    L0 / 2 ≤ |ridgeRes c'' l p| := by
  have key_abs : ∀ k : ℤ, L0 / 2 ≤ |-(L0 * (((k : ℤ) : ℝ) + 1 / 2))| := by
    intro k
    have hL0 : 0 < L0 := by norm_num [L0]
    have hk : (1 / 2 : ℝ) ≤ |(k : ℝ) + 1 / 2| := by
      by_cases h : (0 : ℤ) ≤ k
      · have hkr : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1 / 2)]
        linarith
      · have hk1 : k ≤ -1 := by omega
        have hkr : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
        rw [abs_of_nonpos (by linarith : (k : ℝ) + 1 / 2 ≤ 0)]
        linarith
    rw [abs_neg, abs_mul, abs_of_pos hL0]
    calc L0 / 2 = L0 * (1 / 2) := by ring
      _ ≤ L0 * |(k : ℝ) + 1 / 2| := by
          exact mul_le_mul_of_nonneg_left hk (le_of_lt hL0)
  fin_cases c <;> fin_cases c' <;> fin_cases c'' <;> simp at hc h1 h2
  · change L0 / 2 ≤ |ridgeRes 2 l p|
    have hres : ridgeRes 2 l p = -(L0 * (((i + j + l : ℤ) : ℝ) + 1 / 2)) := by
      simp [ridgeRes, ridgeOff, dot2, dirn, Fin.sum_univ_two] at hp1 hp2 ⊢
      linarith [hp1, hp2]
    rw [hres]
    exact key_abs (i + j + l)
  · change L0 / 2 ≤ |ridgeRes 1 l p|
    have hres : ridgeRes 1 l p = -(L0 * (((i + j + l : ℤ) : ℝ) + 1 / 2)) := by
      simp [ridgeRes, ridgeOff, dot2, dirn, Fin.sum_univ_two] at hp1 hp2 ⊢
      linarith [hp1, hp2]
    rw [hres]
    exact key_abs (i + j + l)
  · change L0 / 2 ≤ |ridgeRes 2 l p|
    have hres : ridgeRes 2 l p = -(L0 * (((i + j + l : ℤ) : ℝ) + 1 / 2)) := by
      simp [ridgeRes, ridgeOff, dot2, dirn, Fin.sum_univ_two] at hp1 hp2 ⊢
      linarith [hp1, hp2]
    rw [hres]
    exact key_abs (i + j + l)
  · change L0 / 2 ≤ |ridgeRes 0 l p|
    have hres : ridgeRes 0 l p = -(L0 * (((i + j + l : ℤ) : ℝ) + 1 / 2)) := by
      simp [ridgeRes, ridgeOff, dot2, dirn, Fin.sum_univ_two] at hp1 hp2 ⊢
      linarith [hp1, hp2]
    rw [hres]
    exact key_abs (i + j + l)
  · change L0 / 2 ≤ |ridgeRes 1 l p|
    have hres : ridgeRes 1 l p = -(L0 * (((i + j + l : ℤ) : ℝ) + 1 / 2)) := by
      simp [ridgeRes, ridgeOff, dot2, dirn, Fin.sum_univ_two] at hp1 hp2 ⊢
      linarith [hp1, hp2]
    rw [hres]
    exact key_abs (i + j + l)
  · change L0 / 2 ≤ |ridgeRes 0 l p|
    have hres : ridgeRes 0 l p = -(L0 * (((i + j + l : ℤ) : ℝ) + 1 / 2)) := by
      simp [ridgeRes, ridgeOff, dot2, dirn, Fin.sum_univ_two] at hp1 hp2 ⊢
      linarith [hp1, hp2]
    rw [hres]
    exact key_abs (i + j + l)

end GmmUniversal
