module

public import Lemmas.Planar.ToGaussian
public import Lemmas.Planar.TgAltSlab
public import Mathlib

@[expose] public section

set_option autoImplicit false
open Filter
open scoped Topology

namespace GmmUniversal

noncomputable def tgAngle (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) : ℝ :=
  Complex.arg (Complex.mk (tgN K δ c i 0) (tgN K δ c i 1))

noncomputable def tgSlab (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) : TgAltSlab.Slab2D :=
  { angle := tgAngle K δ c i, offset := tgOff K δ c i }

def ptOf (x : Vec 2) : TgAltSlab.Pt2 := (x 0, x 1)

lemma tgT_zero_eq (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) :
    tgT K δ c i 0 = -tgN K δ c i 1 := by
  fin_cases c <;>
    simp [dirn, dirt, tgD, tgSlope, tgN, tgT] <;>
    field_simp [tgD_ne K δ _ i] <;> ring

lemma tgT_one_eq (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) :
    tgT K δ c i 1 = tgN K δ c i 0 := by
  fin_cases c <;>
    simp [dirn, dirt, tgD, tgSlope, tgN, tgT] <;>
    field_simp [tgD_ne K δ _ i] <;> ring

lemma tgN_eq_cos_sin (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) :
    Real.cos (tgAngle K δ c i) = tgN K δ c i 0 ∧
    Real.sin (tgAngle K δ c i) = tgN K δ c i 1 := by
  let n := tgN K δ c i
  let z : ℂ := Complex.mk (n 0) (n 1)
  have hnorm : dot2 n n = 1 := tgN_dotN K δ c i
  have hsq : (n 0) ^ 2 + (n 1) ^ 2 = 1 := by
    have h := hnorm
    simp only [dot2, Fin.sum_univ_two] at h
    nlinarith
  have hz : z ≠ 0 := by
    intro hzero
    have h0 : n 0 = 0 := by
      have := congrArg Complex.re hzero
      simpa [z] using this
    have h1 : n 1 = 0 := by
      have := congrArg Complex.im hzero
      simpa [z] using this
    rw [h0, h1] at hsq
    norm_num at hsq
  have hnormz : ‖z‖ = 1 := by
    have hns : Complex.normSq z = 1 := by
      rw [Complex.normSq_apply]
      simp only [z]
      nlinarith [hsq]
    have h2 : ‖z‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      exact hns
    have hn0 : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith only [h2, hn0]
  constructor
  · unfold tgAngle
    have hcos := Complex.cos_arg hz
    rw [hnormz, div_one] at hcos
    simpa [z] using hcos
  · unfold tgAngle
    have hsin := Complex.sin_arg z
    rw [hnormz, div_one] at hsin
    simpa [z] using hsin

lemma tgT_eq_trig (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) :
    tgT K δ c i 0 = -Real.sin (tgAngle K δ c i) ∧
    tgT K δ c i 1 = Real.cos (tgAngle K δ c i) := by
  rw [tgT_zero_eq, tgT_one_eq, ← (tgN_eq_cos_sin K δ c i).1, ← (tgN_eq_cos_sin K δ c i).2]
  constructor <;> rfl

lemma normProj_tgSlab (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (x : Vec 2) :
    TgAltSlab.normProj (tgSlab K δ c i) (ptOf x) =
      dot2 (tgN K δ c i) x - tgOff K δ c i := by
  have h := (tgN_eq_cos_sin K δ c i)
  unfold TgAltSlab.normProj tgSlab ptOf tgOff
  simp only [dot2, Fin.sum_univ_two]
  rw [h.1, h.2]

lemma tangProj_tgSlab (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (x : Vec 2) :
    TgAltSlab.tangProj (tgSlab K δ c i) (ptOf x) =
      dot2 (tgT K δ c i) x := by
  have h := (tgT_eq_trig K δ c i)
  unfold TgAltSlab.tangProj tgSlab ptOf
  simp only [dot2, Fin.sum_univ_two]
  rw [h.1, h.2]

lemma tgPhi_eq_exp_quad (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (u : ℝ) (hu : u ≠ 0) (x : Vec 2) :
    tgPhi K δ c i u x =
      Real.exp (-(TgAltSlab.quadLifted (tgSlab K δ c i) (1 / u) (ptOf x))) := by
  unfold tgPhi Phi TgAltSlab.quadLifted
  rw [normProj_tgSlab, tangProj_tgSlab]
  congr 1
  field_simp [hu]

lemma tgSlab_angle_sin_diff (K : ℕ) (δ : ℝ) (c c' : Fin 3) (i j : ℤ) :
    Real.sin (tgAngle K δ c' j - tgAngle K δ c i) =
      (tgN K δ c i 0 * tgN K δ c' j 1 - tgN K δ c' j 0 * tgN K δ c i 1) := by
  rw [Real.sin_sub]
  rw [(tgN_eq_cos_sin K δ c i).1, (tgN_eq_cos_sin K δ c i).2,
    (tgN_eq_cos_sin K δ c' j).1, (tgN_eq_cos_sin K δ c' j).2]
  ring

end GmmUniversal
