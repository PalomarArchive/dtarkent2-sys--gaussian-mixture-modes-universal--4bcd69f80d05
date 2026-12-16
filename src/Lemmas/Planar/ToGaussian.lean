module

public import Lemmas.Planar.Defs
public import Lemmas.Planar.RidgeDefs
public import Lemmas.Planar.List
public import Lemmas.Planar.Enum
public import Lemmas.Planar.GaussTerms
public import Lemmas.Planar.GaussLimit
public import Lemmas.Planar.FanConv
public import Lemmas.Planar.TriMode
public import Lemmas.Analysis.ModePersist
public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter
open scoped Topology

namespace GmmUniversal

noncomputable def linV (v : Vec 2) : Vec 2 →L[ℝ] ℝ :=
  ∑ j : Fin 2, v j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j

theorem linV_apply (v x : Vec 2) : dot2 v x = linV v x := by
  simp [linV, dot2]

theorem linV_eq_dot2 (v x : Vec 2) : linV v x = dot2 v x := (linV_apply v x).symm

theorem dot2_comb (u v : Vec 2) (hu : dot2 u u = 1) (hv : dot2 v v = 1) (huv : dot2 u v = 0)
    (a b c d : ℝ) :
    dot2 (fun j => a * u j + b * v j) (fun j => c * u j + d * v j) = a * c + b * d := by
  have hgoal : dot2 (fun j => a * u j + b * v j) (fun j => c * u j + d * v j) =
      a * c * (dot2 u u) + b * d * (dot2 v v) + (a * d + b * c) * (dot2 u v) := by
    simp only [dot2, Fin.sum_univ_two]
    ring
  rw [hgoal, hu, hv, huv]
  ring

theorem dot2_lin_left (u v w : Vec 2) (a b : ℝ) :
    dot2 (fun j => a * u j + b * v j) w = a * dot2 u w + b * dot2 v w := by
  simp only [dot2, Fin.sum_univ_two]
  ring

theorem dot2_lin_right (u v w : Vec 2) (a b : ℝ) :
    dot2 w (fun j => a * u j + b * v j) = a * dot2 w u + b * dot2 w v := by
  rw [dot2_comm, dot2_lin_left, dot2_comm w u, dot2_comm w v]

noncomputable def tgSlope (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) : ℝ :=
  δ * fanAlpha K c i

noncomputable def tgD (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) : ℝ :=
  Real.sqrt (1 + (tgSlope K δ c i) ^ 2)

theorem tgD_sq (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) :
    (tgD K δ c i) ^ 2 = 1 + (tgSlope K δ c i) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem tgD_pos (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) : 0 < tgD K δ c i :=
  Real.sqrt_pos.mpr (by positivity)

theorem tgD_ne (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) : tgD K δ c i ≠ 0 :=
  ne_of_gt (tgD_pos K δ c i)

noncomputable def tgN (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) : Vec 2 :=
  fun j => (dirn c j + tgSlope K δ c i * dirt c j) / tgD K δ c i

noncomputable def tgT (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) : Vec 2 :=
  fun j => (dirt c j - tgSlope K δ c i * dirn c j) / tgD K δ c i

noncomputable def tgOff (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) : ℝ :=
  ridgeOff c i / tgD K δ c i

theorem tgN_form (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) :
    tgN K δ c i = fun j => (1 / tgD K δ c i) * dirn c j +
      (tgSlope K δ c i / tgD K δ c i) * dirt c j := by
  funext j; simp [tgN]; ring

theorem tgT_form (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) :
    tgT K δ c i = fun j => (-(tgSlope K δ c i) / tgD K δ c i) * dirn c j +
      (1 / tgD K δ c i) * dirt c j := by
  funext j; simp [tgT]; ring

theorem tgN_dotN (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) :
    dot2 (tgN K δ c i) (tgN K δ c i) = 1 := by
  rw [tgN_form, dot2_comb (dirn c) (dirt c) (dirn_norm c) (dirt_norm c) (dirn_dot_dirt c)]
  have hD := tgD_sq K δ c i
  have hDne : tgD K δ c i ≠ 0 := tgD_ne K δ c i
  field_simp
  rw [show (tgSlope K δ c i) ^ 2 = (tgD K δ c i) ^ 2 - 1 by linarith [hD]]
  field_simp
  ring

theorem tgT_dotT (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) :
    dot2 (tgT K δ c i) (tgT K δ c i) = 1 := by
  rw [tgT_form, dot2_comb (dirn c) (dirt c) (dirn_norm c) (dirt_norm c) (dirn_dot_dirt c)]
  have hD := tgD_sq K δ c i
  have hDne : tgD K δ c i ≠ 0 := tgD_ne K δ c i
  field_simp
  ring_nf
  nlinarith [hD]

theorem tgN_dotT (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) :
    dot2 (tgN K δ c i) (tgT K δ c i) = 0 := by
  rw [tgN_form, tgT_form, dot2_comb (dirn c) (dirt c) (dirn_norm c) (dirt_norm c) (dirn_dot_dirt c)]
  ring

theorem tgT_dotN (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) :
    dot2 (tgT K δ c i) (tgN K δ c i) = 0 := by
  rw [dot2_comm, tgN_dotT]

theorem tgN_dot_apply (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (v : Vec 2) :
    dot2 (tgN K δ c i) v = (dot2 (dirn c) v + tgSlope K δ c i * dot2 (dirt c) v) / tgD K δ c i := by
  rw [tgN_form, dot2_lin_left]
  ring

theorem tgT_dot_apply (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (v : Vec 2) :
    dot2 (tgT K δ c i) v = (dot2 (dirt c) v - tgSlope K δ c i * dot2 (dirn c) v) / tgD K δ c i := by
  rw [tgT_form, dot2_lin_left]
  ring

theorem tg_dirn_dot (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (v : Vec 2) :
    dot2 (dirn c) v =
      (dot2 (tgN K δ c i) v - tgSlope K δ c i * dot2 (tgT K δ c i) v) / tgD K δ c i := by
  set D := tgD K δ c i
  set s := tgSlope K δ c i
  set u := dot2 (dirn c) v
  set w := dot2 (dirt c) v
  have hD : D ^ 2 = 1 + s ^ 2 := by dsimp [D, s]; exact tgD_sq K δ c i
  have hDne : D ≠ 0 := by dsimp [D]; exact tgD_ne K δ c i
  have h1 : (u + s * w) / D - s * ((w - s * u) / D) = D * u := by
    field_simp [hDne]
    rw [hD]
    ring
  rw [tgN_dot_apply, tgT_dot_apply]
  change u = ((u + s * w) / D - s * ((w - s * u) / D)) / D
  rw [h1]
  field_simp [hDne]

theorem tg_dirt_dot (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (v : Vec 2) :
    dot2 (dirt c) v =
      (tgSlope K δ c i * dot2 (tgN K δ c i) v + dot2 (tgT K δ c i) v) / tgD K δ c i := by
  set D := tgD K δ c i
  set s := tgSlope K δ c i
  set u := dot2 (dirn c) v
  set w := dot2 (dirt c) v
  have hD : D ^ 2 = 1 + s ^ 2 := by dsimp [D, s]; exact tgD_sq K δ c i
  have hDne : D ≠ 0 := by dsimp [D]; exact tgD_ne K δ c i
  have h1 : s * ((u + s * w) / D) + (w - s * u) / D = D * w := by
    field_simp [hDne]
    rw [hD]
    ring
  rw [tgN_dot_apply, tgT_dot_apply]
  change w = (s * ((u + s * w) / D) + (w - s * u) / D) / D
  rw [h1]
  field_simp [hDne]

theorem tg_span (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (v : Vec 2)
    (h1 : dot2 (tgN K δ c i) v = 0) (h2 : dot2 (tgT K δ c i) v = 0) : v = 0 := by
  apply dirn_dirt_indep c v
  · have hn0 : dot2 (tgN K δ c i) v - tgSlope K δ c i * dot2 (tgT K δ c i) v = 0 := by
      rw [h1, h2]; ring
    rw [tg_dirn_dot, hn0, zero_div]
  · have hd0 : tgSlope K δ c i * dot2 (tgN K δ c i) v + dot2 (tgT K δ c i) v = 0 := by
      rw [h1, h2]; ring
    rw [tg_dirt_dot, hd0, zero_div]

theorem dirn_dirt_sqsum (c : Fin 3) (v : Vec 2) :
    (dot2 (dirn c) v) ^ 2 + (dot2 (dirt c) v) ^ 2 = eucSq v := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases c <;> simp [dot2, dirn, dirt, eucSq, Fin.sum_univ_two] <;> nlinarith [h3]

theorem tg_nt_sqsum (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (v : Vec 2) :
    (dot2 (tgN K δ c i) v) ^ 2 + (dot2 (tgT K δ c i) v) ^ 2 = eucSq v := by
  rw [tgN_dot_apply, tgT_dot_apply]
  set u := dot2 (dirn c) v
  set w := dot2 (dirt c) v
  set s := tgSlope K δ c i
  set D := tgD K δ c i
  have hD' : D ^ 2 = 1 + s ^ 2 := by dsimp [D, s]; exact tgD_sq K δ c i
  have hDne : D ≠ 0 := by dsimp [D]; exact tgD_ne K δ c i
  have hsq' : u ^ 2 + w ^ 2 = eucSq v := by dsimp [u, w]; exact dirn_dirt_sqsum c v
  have hgoal : ((u + s * w) / D) ^ 2 + ((w - s * u) / D) ^ 2 =
      ((u ^ 2 + w ^ 2) * (1 + s ^ 2)) / D ^ 2 := by
    field_simp; ring
  rw [hgoal, hD', hsq']
  have hsne : (1 + s ^ 2) ≠ 0 := by positivity
  field_simp

noncomputable def tgMat (K : ℕ) (δ : ℝ) (S : ℝ) (c : Fin 3) (i : ℤ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun a b => tgN K δ c i a * tgN K δ c i b + (1 / S ^ 2) * (tgT K δ c i a * tgT K δ c i b)

theorem tgMat_symm (K : ℕ) (δ : ℝ) (S : ℝ) (c : Fin 3) (i : ℤ) :
    ∀ a b, tgMat K δ S c i a b = tgMat K δ S c i b a := by
  intro a b
  simp [tgMat]
  ring

theorem tgMat_pos (K : ℕ) (δ : ℝ) (S : ℝ) (hS : 0 < S) (c : Fin 3) (i : ℤ) :
    ∀ v : Vec 2, (∃ a, v a ≠ 0) → 0 < quadForm (tgMat K δ S c i) v := by
  intro v hv
  have hq : quadForm (tgMat K δ S c i) v =
      (dot2 (tgN K δ c i) v) ^ 2 + (1 / S ^ 2) * (dot2 (tgT K δ c i) v) ^ 2 := by
    change quadForm (fun a b : Fin 2 => tgN K δ c i a * tgN K δ c i b +
      (1 / S ^ 2) * (tgT K δ c i a * tgT K δ c i b)) v = _
    exact quadForm_rank1_add (tgN K δ c i) (tgT K δ c i) v (1 / S ^ 2)
  rw [hq]
  have hlam : 0 < (1 : ℝ) / S ^ 2 := by positivity
  have hs1 : 0 ≤ (dot2 (tgN K δ c i) v) ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ (1 / S ^ 2) * (dot2 (tgT K δ c i) v) ^ 2 :=
    mul_nonneg (le_of_lt hlam) (sq_nonneg _)
  by_contra hle
  have hle' : (dot2 (tgN K δ c i) v) ^ 2 + (1 / S ^ 2) * (dot2 (tgT K δ c i) v) ^ 2 ≤ 0 :=
    le_of_not_gt hle
  have h1sq : (dot2 (tgN K δ c i) v) ^ 2 = 0 := by nlinarith
  have h2prod : (1 / S ^ 2) * (dot2 (tgT K δ c i) v) ^ 2 = 0 := by nlinarith
  have h1 : dot2 (tgN K δ c i) v = 0 := by
    nlinarith [sq_nonneg (dot2 (tgN K δ c i) v)]
  have hlam_ne : (1 : ℝ) / S ^ 2 ≠ 0 := by positivity
  have h2sq : (dot2 (tgT K δ c i) v) ^ 2 = 0 := (mul_eq_zero.mp h2prod).resolve_left hlam_ne
  have h2 : dot2 (tgT K δ c i) v = 0 := by
    nlinarith [sq_nonneg (dot2 (tgT K δ c i) v)]
  have hvzero : v = 0 := tg_span K δ c i v h1 h2
  obtain ⟨a, ha⟩ := hv
  exact ha (by rw [hvzero]; rfl)

noncomputable def tgPrec (K : ℕ) (δ : ℝ) (S : ℝ) (hS : 0 < S) (c : Fin 3) (i : ℤ) :
    PosDefMat 2 :=
  ⟨tgMat K δ S c i, tgMat_symm K δ S c i, tgMat_pos K δ S hS c i⟩

noncomputable def tgMean (K : ℕ) (δ : ℝ) (S : ℝ) (c : Fin 3) (i : ℤ) : Vec 2 :=
  fun j => tgOff K δ c i * tgN K δ c i j + S * tgT K δ c i j

noncomputable def tgTerm (K : ℕ) (δ : ℝ) (S : ℝ) (hS : 0 < S) (c : Fin 3) (i : ℤ) :
    GaussianTerm 2 :=
  ⟨tgMean K δ S c i, tgPrec K δ S hS c i, 1, by norm_num⟩

theorem tgTerm_eval (K : ℕ) (δ : ℝ) (S : ℝ) (hS : 0 < S) (c : Fin 3) (i : ℤ) (x : Vec 2) :
    (tgTerm K δ S hS c i).eval x =
      Real.exp (-(1 / 2 : ℝ) * ((dot2 (tgN K δ c i) x - tgOff K δ c i) ^ 2 +
        (dot2 (tgT K δ c i) x - S) ^ 2 / S ^ 2)) := by
  have hN : dot2 (tgN K δ c i) (fun j => x j - tgMean K δ S c i j) =
      dot2 (tgN K δ c i) x - tgOff K δ c i := by
    change dot2 (tgN K δ c i) (fun j => x j -
      (tgOff K δ c i * tgN K δ c i j + S * tgT K δ c i j)) = _
    rw [dot2_sub_lin (tgN K δ c i) (tgN K δ c i) (tgT K δ c i) x (tgOff K δ c i) S]
    simp only [tgN_dotN, tgN_dotT]
    ring
  have hT : dot2 (tgT K δ c i) (fun j => x j - tgMean K δ S c i j) =
      dot2 (tgT K δ c i) x - S := by
    change dot2 (tgT K δ c i) (fun j => x j -
      (tgOff K δ c i * tgN K δ c i j + S * tgT K δ c i j)) = _
    rw [dot2_sub_lin (tgT K δ c i) (tgN K δ c i) (tgT K δ c i) x (tgOff K δ c i) S]
    simp only [tgT_dotN, tgT_dotT]
    ring
  have hquad : quadForm (tgPrec K δ S hS c i).mat
      (fun j => x j - tgMean K δ S c i j) =
      (dot2 (tgN K δ c i) x - tgOff K δ c i) ^ 2 +
        (dot2 (tgT K δ c i) x - S) ^ 2 / S ^ 2 := by
    change quadForm (fun a b : Fin 2 => tgN K δ c i a * tgN K δ c i b +
      (1 / S ^ 2) * (tgT K δ c i a * tgT K δ c i b))
      (fun j => x j - tgMean K δ S c i j) = _
    rw [quadForm_rank1_add]
    rw [hN, hT]
    ring
  simp only [GaussianTerm.eval]
  change (1 : ℝ) * Real.exp (-(1 / 2 : ℝ) * quadForm (tgPrec K δ S hS c i).mat
    (fun j => x j - tgMean K δ S c i j)) = _
  rw [hquad]
  simp

theorem fanRes_eq_tg (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (x : Vec 2) :
    fanRes K δ c i x = dot2 (tgN K δ c i) x - tgOff K δ c i := by
  rw [fanRes, tgN_dot_apply, tgOff, tgSlope]
  simp only [tgD, tgSlope]
  ring

noncomputable def Phi (n t : Vec 2) (off u : ℝ) (x : Vec 2) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * ((dot2 n x - off) ^ 2 + (u * dot2 t x - 1) ^ 2))

noncomputable def Lvec (n t : Vec 2) (off u : ℝ) (x : Vec 2) : Vec 2 →L[ℝ] ℝ :=
  (-(dot2 n x - off)) • linV n + (-(u * (u * dot2 t x - 1))) • linV t

noncomputable def D1vec (n t : Vec 2) (off u : ℝ) (x : Vec 2) : Vec 2 →L[ℝ] ℝ :=
  Phi n t off u x • Lvec n t off u x

noncomputable def DLvec (n t : Vec 2) (u : ℝ) : Vec 2 →L[ℝ] (Vec 2 →L[ℝ] ℝ) :=
  (-(linV n)).smulRight (linV n) + ((-(u ^ 2)) • linV t).smulRight (linV t)

noncomputable def D2vec (n t : Vec 2) (off u : ℝ) (x : Vec 2) :
    Vec 2 →L[ℝ] (Vec 2 →L[ℝ] ℝ) :=
  Phi n t off u x • DLvec n t u +
    (Phi n t off u x • Lvec n t off u x).smulRight (Lvec n t off u x)

theorem hasFDerivAt_exp_comp {E : Vec 2 → ℝ} {E' : Vec 2 →L[ℝ] ℝ} {x : Vec 2}
    (hE : HasFDerivAt E E' x) :
    HasFDerivAt (fun y => Real.exp (E y)) ((Real.exp (E x)) • E') x := by
  have hexp : HasFDerivAt Real.exp ((Real.exp (E x)) • ContinuousLinearMap.id ℝ ℝ) (E x) := by
    have h := (Real.hasDerivAt_exp (E x)).hasFDerivAt
    have h1 : ContinuousLinearMap.toSpanSingleton ℝ (Real.exp (E x)) =
        (Real.exp (E x)) • ContinuousLinearMap.id ℝ ℝ := by
      ext v
      simp
    rw [← h1]
    exact h
  have hcomp := hexp.comp x hE
  have hfun : (Real.exp ∘ E) = fun y => Real.exp (E y) := rfl
  rw [hfun] at hcomp
  have hder : ((Real.exp (E x)) • ContinuousLinearMap.id ℝ ℝ).comp E' =
      (Real.exp (E x)) • E' := by
    ext v
    simp
  rw [hder] at hcomp
  exact hcomp

theorem phi_hasFDerivAt (n t : Vec 2) (off u : ℝ) (x : Vec 2) :
    HasFDerivAt (Phi n t off u) (D1vec n t off u x) x := by
  have hA : HasFDerivAt (fun y : Vec 2 => dot2 n y - off) (linV n) x := by
    have h := (ContinuousLinearMap.hasFDerivAt (linV n) (x := x)).sub_const off
    simpa [linV_apply] using h
  have hC : HasFDerivAt (fun y : Vec 2 => u * dot2 t y - 1) (u • linV t) x := by
    have h := (ContinuousLinearMap.hasFDerivAt (linV t) (x := x)).const_mul u
    have h2 := h.sub_const (1 : ℝ)
    simpa [linV_apply] using h2
  have hA2 : HasFDerivAt (fun y : Vec 2 => (dot2 n y - off) ^ 2)
      ((2 * (dot2 n x - off)) • linV n) x := by
    have h := hA.pow 2
    have hy : ((2 : ℕ) • (dot2 n x - off) ^ (2 - 1)) • linV n =
        (2 * (dot2 n x - off)) • linV n := by
      ext v
      simp [pow_one]
    rw [← hy]
    exact h
  have hC2 : HasFDerivAt (fun y : Vec 2 => (u * dot2 t y - 1) ^ 2)
      ((2 * (u * dot2 t x - 1) * u) • linV t) x := by
    have h := hC.pow 2
    have hy : ((2 : ℕ) • (u * dot2 t x - 1) ^ (2 - 1)) • (u • linV t) =
        (2 * (u * dot2 t x - 1) * u) • linV t := by
      ext v
      simp [pow_one]
      ring
    rw [← hy]
    exact h
  have hsum := hA2.add hC2
  have hE : HasFDerivAt
      (fun y : Vec 2 => -(1 / 2 : ℝ) * ((dot2 n y - off) ^ 2 + (u * dot2 t y - 1) ^ 2))
      ((-(1 / 2 : ℝ)) • ((2 * (dot2 n x - off)) • linV n +
        (2 * (u * dot2 t x - 1) * u) • linV t)) x := by
    have h := hsum.const_mul (-(1 / 2 : ℝ))
    simpa [Pi.add_apply] using h
  have hexp := hasFDerivAt_exp_comp hE
  have hL : ((-(1 / 2 : ℝ)) • ((2 * (dot2 n x - off)) • linV n +
        (2 * (u * dot2 t x - 1) * u) • linV t)) =
      (-(dot2 n x - off)) • linV n + (-(u * (u * dot2 t x - 1))) • linV t := by
    ext v
    simp only [add_apply, smul_apply, linV_apply, smul_eq_mul]
    ring
  rw [hL] at hexp
  unfold Phi D1vec Lvec
  exact hexp

theorem phi_fderiv (n t : Vec 2) (off u : ℝ) (x : Vec 2) :
    fderiv ℝ (Phi n t off u) x = D1vec n t off u x :=
  (phi_hasFDerivAt n t off u x).fderiv

theorem phi_fderiv_hasFDerivAt (n t : Vec 2) (off u : ℝ) (x : Vec 2) :
    HasFDerivAt (fderiv ℝ (Phi n t off u)) (D2vec n t off u x) x := by
  have hA : HasFDerivAt (fun y : Vec 2 => dot2 n y - off) (linV n) x := by
    have h := (ContinuousLinearMap.hasFDerivAt (linV n) (x := x)).sub_const off
    simpa [linV_apply] using h
  have hC : HasFDerivAt (fun y : Vec 2 => u * dot2 t y - 1) (u • linV t) x := by
    have h := (ContinuousLinearMap.hasFDerivAt (linV t) (x := x)).const_mul u
    have h2 := h.sub_const (1 : ℝ)
    simpa [linV_apply] using h2
  have hc1 : HasFDerivAt (fun y : Vec 2 => -(dot2 n y - off)) (-(linV n)) x := hA.neg
  have hc2 : HasFDerivAt (fun y : Vec 2 => -(u * (u * dot2 t y - 1))) ((-(u ^ 2)) • linV t) x := by
    have h1 := hC.const_mul u
    have h2 := h1.neg
    have hfun : (fun y : Vec 2 => -(u * (u * dot2 t y - 1))) =
        -(fun y : Vec 2 => u * (u * dot2 t y - 1)) := rfl
    rw [hfun]
    convert h2 using 1
    ext v
    simp [linV_apply]
    ring
  have hL1 := hc1.smul_const (linV n)
  have hL2 := hc2.smul_const (linV t)
  have hL : HasFDerivAt (fun y : Vec 2 => Lvec n t off u y) (DLvec n t u) x := by
    have h := hL1.add hL2
    have hfun : ((fun y : Vec 2 => (-(dot2 n y - off)) • linV n) +
        fun y : Vec 2 => (-(u * (u * dot2 t y - 1))) • linV t) =
        fun y : Vec 2 => Lvec n t off u y := by
      funext y
      rfl
    rw [hfun] at h
    simpa [DLvec, Pi.add_apply] using h
  have hM := phi_hasFDerivAt n t off u x
  have hprod := hM.smul hL
  have hmain : HasFDerivAt (fun y : Vec 2 => D1vec n t off u y) (D2vec n t off u x) x := by
    have hfun : (Phi n t off u • fun y : Vec 2 => Lvec n t off u y) =
        fun y : Vec 2 => D1vec n t off u y := by
      funext y
      simp [D1vec]
    rw [hfun] at hprod
    simpa [D2vec, D1vec] using hprod
  have hfderiv_fun : fderiv ℝ (Phi n t off u) = fun y => D1vec n t off u y := by
    funext y
    exact phi_fderiv n t off u y
  rw [hfderiv_fun]
  exact hmain

noncomputable def tgPhi (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (u : ℝ) : Vec 2 → ℝ :=
  Phi (tgN K δ c i) (tgT K δ c i) (tgOff K δ c i) u

noncomputable def tgLim (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (x : Vec 2) : ℝ :=
  tgPhi K δ c i 0 x

theorem tgTerm_eval_phi (K : ℕ) (δ : ℝ) (S : ℝ) (hS : 0 < S) (c : Fin 3) (i : ℤ) (x : Vec 2) :
    (tgTerm K δ S hS c i).eval x =
      tgPhi K δ c i (1 / S) x := by
  rw [tgTerm_eval]
  unfold tgPhi Phi
  congr 2
  have hSne : S ≠ 0 := ne_of_gt hS
  field_simp [hSne]

theorem tgLim_eq (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (x : Vec 2) :
    tgLim K δ c i x = Real.exp (-(1 / 2 : ℝ)) * gf (fanRes K δ c i x) := by
  unfold tgLim tgPhi Phi gf
  rw [fanRes_eq_tg]
  rw [← Real.exp_add]
  congr 1
  ring

theorem phi_contDiff (n t : Vec 2) (off u : ℝ) : ContDiff ℝ 2 (Phi n t off u) := by
  unfold Phi
  apply ContDiff.exp
  have hA : ContDiff ℝ 2 (fun x : Vec 2 => dot2 n x - off) := by
    have hlin : ContDiff ℝ 2 (linV n) := (linV n).contDiff
    have h := hlin.sub (contDiff_const (c := off))
    simpa [linV_apply] using h
  have hC : ContDiff ℝ 2 (fun x : Vec 2 => u * dot2 t x - 1) := by
    have hlin : ContDiff ℝ 2 (linV t) := (linV t).contDiff
    have h1 : ContDiff ℝ 2 (fun x : Vec 2 => u * linV t x) :=
      (contDiff_const (c := u)).mul hlin
    have h2 : ContDiff ℝ 2 (fun x : Vec 2 => u * linV t x - 1) :=
      h1.sub (contDiff_const (c := (1 : ℝ)))
    simpa [linV_apply] using h2
  have hsum : ContDiff ℝ 2 (fun x : Vec 2 => (dot2 n x - off) ^ 2 + (u * dot2 t x - 1) ^ 2) :=
    (hA.pow 2).add (hC.pow 2)
  have hE : ContDiff ℝ 2 (fun x : Vec 2 =>
      -(1 / 2 : ℝ) * ((dot2 n x - off) ^ 2 + (u * dot2 t x - 1) ^ 2)) :=
    (contDiff_const (c := -(1 / 2 : ℝ))).mul hsum
  simpa using hE

theorem continuous_Phi (n t : Vec 2) (off : ℝ) :
    Continuous (fun z : ℝ × Vec 2 => Phi n t off z.1 z.2) := by
  unfold Phi
  have hlinN : Continuous (fun z : ℝ × Vec 2 => dot2 n z.2) :=
    (linV n).continuous.comp continuous_snd
  have hlinT : Continuous (fun z : ℝ × Vec 2 => dot2 t z.2) :=
    (linV t).continuous.comp continuous_snd
  have hA : Continuous (fun z : ℝ × Vec 2 => dot2 n z.2 - off) := hlinN.sub continuous_const
  have hC : Continuous (fun z : ℝ × Vec 2 => z.1 * dot2 t z.2 - 1) :=
    (continuous_fst.mul hlinT).sub continuous_const
  have hE : Continuous (fun z : ℝ × Vec 2 =>
      -(1 / 2 : ℝ) * ((dot2 n z.2 - off) ^ 2 + (z.1 * dot2 t z.2 - 1) ^ 2)) :=
    continuous_const.mul ((hA.pow 2).add (hC.pow 2))
  exact Real.continuous_exp.comp hE

theorem continuous_Lvec (n t : Vec 2) (off : ℝ) :
    Continuous (fun z : ℝ × Vec 2 => Lvec n t off z.1 z.2) := by
  unfold Lvec
  have hlinN : Continuous (fun z : ℝ × Vec 2 => dot2 n z.2) :=
    (linV n).continuous.comp continuous_snd
  have hlinT : Continuous (fun z : ℝ × Vec 2 => dot2 t z.2) :=
    (linV t).continuous.comp continuous_snd
  have h1 : Continuous (fun z : ℝ × Vec 2 => (-(dot2 n z.2 - off)) • linV n) :=
    (hlinN.sub continuous_const).neg.smul continuous_const
  have h2 : Continuous (fun z : ℝ × Vec 2 =>
      (-(z.1 * (z.1 * dot2 t z.2 - 1))) • linV t) :=
    (continuous_fst.mul ((continuous_fst.mul hlinT).sub continuous_const)).neg.smul continuous_const
  exact h1.add h2

theorem continuous_D1vec (n t : Vec 2) (off : ℝ) :
    Continuous (fun z : ℝ × Vec 2 => D1vec n t off z.1 z.2) := by
  unfold D1vec
  exact (continuous_Phi n t off).smul (continuous_Lvec n t off)

noncomputable def tgPhif (K : ℕ) (δ : ℝ) (p : Fin 3 × ℤ) (u : ℝ) : Vec 2 → ℝ :=
  tgPhi K δ p.1 p.2 u

noncomputable def tgLimf (K : ℕ) (δ : ℝ) (p : Fin 3 × ℤ) (x : Vec 2) : ℝ :=
  tgLim K δ p.1 p.2 x

noncomputable def tgD1f (K : ℕ) (δ : ℝ) (p : Fin 3 × ℤ) (u : ℝ) (x : Vec 2) : Vec 2 →L[ℝ] ℝ :=
  D1vec (tgN K δ p.1 p.2) (tgT K δ p.1 p.2) (tgOff K δ p.1 p.2) u x

noncomputable def tgD2f (K : ℕ) (δ : ℝ) (p : Fin 3 × ℤ) (u : ℝ) (x : Vec 2) :
    Vec 2 →L[ℝ] (Vec 2 →L[ℝ] ℝ) :=
  D2vec (tgN K δ p.1 p.2) (tgT K δ p.1 p.2) (tgOff K δ p.1 p.2) u x

noncomputable def tgSumU (K : ℕ) (δ : ℝ) (k : ℕ) (u : ℝ) (x : Vec 2) : ℝ :=
  ∑ p ∈ pref k, tgPhif K δ p u x

noncomputable def tgLimitSum (K : ℕ) (δ : ℝ) (k : ℕ) (x : Vec 2) : ℝ :=
  ∑ p ∈ pref k, tgLimf K δ p x

theorem D1vec_hasFDerivAt (n t : Vec 2) (off u : ℝ) (x : Vec 2) :
    HasFDerivAt (fun y : Vec 2 => D1vec n t off u y) (D2vec n t off u x) x := by
  have h := phi_fderiv_hasFDerivAt n t off u x
  have hfun : fderiv ℝ (Phi n t off u) = fun y : Vec 2 => D1vec n t off u y := by
    funext y; exact phi_fderiv n t off u y
  rwa [hfun] at h

theorem tgPhi_contDiff (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (u : ℝ) :
    ContDiff ℝ 2 (tgPhi K δ c i u) := by
  simpa [tgPhi] using phi_contDiff (tgN K δ c i) (tgT K δ c i) (tgOff K δ c i) u

theorem tgPhi_hasFDerivAt (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (u : ℝ) (x : Vec 2) :
    HasFDerivAt (tgPhi K δ c i u) (tgD1f K δ (c, i) u x) x := by
  simpa [tgPhi, tgD1f] using phi_hasFDerivAt (tgN K δ c i) (tgT K δ c i) (tgOff K δ c i) u x

theorem tgPhi_fderiv (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (u : ℝ) (x : Vec 2) :
    fderiv ℝ (tgPhi K δ c i u) x = tgD1f K δ (c, i) u x := by
  simpa [tgPhi, tgD1f] using phi_fderiv (tgN K δ c i) (tgT K δ c i) (tgOff K δ c i) u x

theorem tgPhi_fderiv_hasFDerivAt (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (u : ℝ) (x : Vec 2) :
    HasFDerivAt (fderiv ℝ (tgPhi K δ c i u)) (tgD2f K δ (c, i) u x) x := by
  simpa [tgPhi, tgD2f] using phi_fderiv_hasFDerivAt (tgN K δ c i) (tgT K δ c i) (tgOff K δ c i) u x

theorem tgD1f_hasFDerivAt (K : ℕ) (δ : ℝ) (p : Fin 3 × ℤ) (u : ℝ) (x : Vec 2) :
    HasFDerivAt (fun y : Vec 2 => tgD1f K δ p u y) (tgD2f K δ p u x) x := by
  obtain ⟨c, i⟩ := p
  simpa [tgD1f, tgD2f] using
    D1vec_hasFDerivAt (tgN K δ c i) (tgT K δ c i) (tgOff K δ c i) u x

theorem tgSumU_fderiv (K : ℕ) (δ : ℝ) (k : ℕ) (u : ℝ) (x : Vec 2) :
    fderiv ℝ (tgSumU K δ k u) x = ∑ p ∈ pref k, tgD1f K δ p u x := by
  have hfun : tgSumU K δ k u = fun y : Vec 2 => ∑ p ∈ pref k, tgPhif K δ p u y := rfl
  rw [hfun]
  have hdiff : ∀ p ∈ pref k, DifferentiableAt ℝ (tgPhif K δ p u) x := by
    rintro ⟨c, i⟩ hp
    exact (tgPhi_hasFDerivAt K δ c i u x).differentiableAt
  rw [fderiv_fun_sum hdiff]
  refine Finset.sum_congr rfl ?_
  rintro ⟨c, i⟩ hp
  simpa [tgPhif] using tgPhi_fderiv K δ c i u x

theorem tgSumU_hessian (K : ℕ) (δ : ℝ) (k : ℕ) (u : ℝ) (x : Vec 2) :
    fderiv ℝ (fderiv ℝ (tgSumU K δ k u)) x =
      ∑ p ∈ pref k, tgD2f K δ p u x := by
  have hfun : fderiv ℝ (tgSumU K δ k u) =
      fun y : Vec 2 => ∑ p ∈ pref k, tgD1f K δ p u y := by
    funext y
    exact tgSumU_fderiv K δ k u y
  rw [hfun]
  have hdiff : ∀ p ∈ pref k, DifferentiableAt ℝ (fun y : Vec 2 => tgD1f K δ p u y) x := by
    rintro ⟨c, i⟩ hp
    exact (tgD1f_hasFDerivAt K δ (c, i) u x).differentiableAt
  rw [fderiv_fun_sum hdiff]
  refine Finset.sum_congr rfl ?_
  rintro ⟨c, i⟩ hp
  exact (tgD1f_hasFDerivAt K δ (c, i) u x).fderiv

theorem tgSumU_contDiff (K : ℕ) (δ : ℝ) (k : ℕ) (u : ℝ) :
    ContDiff ℝ 2 (tgSumU K δ k u) := by
  have hfun : tgSumU K δ k u = fun x : Vec 2 => ∑ p ∈ pref k, tgPhif K δ p u x := rfl
  rw [hfun]
  exact ContDiff.sum (fun p hp => tgPhi_contDiff K δ p.1 p.2 u)

theorem tgLimitSum_eq (K : ℕ) (δ : ℝ) (k : ℕ) (x : Vec 2) :
    tgLimitSum K δ k x = Real.exp (-(1 / 2 : ℝ)) * fanSum K δ k x := by
  unfold tgLimitSum tgLimf fanSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  rintro ⟨c, i⟩ hp
  exact tgLim_eq K δ c i x

theorem tgLimitSum_contDiff (K : ℕ) (δ : ℝ) (k : ℕ) :
    ContDiff ℝ 2 (tgLimitSum K δ k) := by
  have hfun : tgLimitSum K δ k = fun x : Vec 2 => Real.exp (-(1 / 2 : ℝ)) * fanSum K δ k x := by
    funext x
    exact tgLimitSum_eq K δ k x
  rw [hfun]
  exact (contDiff_const (c := Real.exp (-(1 / 2 : ℝ)))).mul (fanSum_contDiff K δ k)

theorem DLvec_apply (n t : Vec 2) (u : ℝ) (h : Vec 2) :
    DLvec n t u h = (-(dot2 n h)) • linV n + ((-(u ^ 2)) * dot2 t h) • linV t := by
  unfold DLvec
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, linV_eq_dot2, smul_eq_mul]

theorem D2vec_apply_apply (n t : Vec 2) (off u : ℝ) (x h k : Vec 2) :
    ((D2vec n t off u x) h) k =
      Phi n t off u x * ((DLvec n t u h) k) +
        (Phi n t off u x * (Lvec n t off u x h)) * (Lvec n t off u x k) := by
  unfold D2vec
  simp [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply]

theorem continuous_DL_entry (n t : Vec 2) (a b : Fin 2) :
    Continuous (fun z : ℝ × Vec 2 =>
      (DLvec n t z.1 (Pi.single a (1 : ℝ))) (Pi.single b (1 : ℝ))) := by
  have hfun : (fun z : ℝ × Vec 2 =>
      (DLvec n t z.1 (Pi.single a (1 : ℝ))) (Pi.single b (1 : ℝ))) =
      fun z => (-(dot2 n (Pi.single a (1 : ℝ)))) * dot2 n (Pi.single b (1 : ℝ)) +
        ((-(z.1 ^ 2)) * dot2 t (Pi.single a (1 : ℝ))) * dot2 t (Pi.single b (1 : ℝ)) := by
    funext z
    rw [DLvec_apply]
    simp [linV_eq_dot2]
  rw [hfun]
  have h1 : Continuous (fun z : ℝ × Vec 2 =>
      (-(dot2 n (Pi.single a (1 : ℝ)))) * dot2 n (Pi.single b (1 : ℝ))) := continuous_const
  have h2 : Continuous (fun z : ℝ × Vec 2 =>
      ((-(z.1 ^ 2)) * dot2 t (Pi.single a (1 : ℝ))) * dot2 t (Pi.single b (1 : ℝ))) :=
    ((continuous_fst.pow 2).neg.mul continuous_const).mul continuous_const
  exact h1.add h2

theorem continuous_D2_entry (n t : Vec 2) (off : ℝ) (a b : Fin 2) :
    Continuous (fun z : ℝ × Vec 2 =>
      ((D2vec n t off z.1 z.2) (Pi.single a (1 : ℝ))) (Pi.single b (1 : ℝ))) := by
  have hfun : (fun z : ℝ × Vec 2 =>
      ((D2vec n t off z.1 z.2) (Pi.single a (1 : ℝ))) (Pi.single b (1 : ℝ))) =
      fun z => Phi n t off z.1 z.2 *
          ((DLvec n t z.1 (Pi.single a (1 : ℝ))) (Pi.single b (1 : ℝ))) +
        (Phi n t off z.1 z.2 * (Lvec n t off z.1 z.2 (Pi.single a (1 : ℝ)))) *
          (Lvec n t off z.1 z.2 (Pi.single b (1 : ℝ))) := by
    funext z
    exact D2vec_apply_apply n t off z.1 z.2 _ _
  rw [hfun]
  have hPhi := continuous_Phi n t off
  have hDL := continuous_DL_entry n t a b
  have hL1 : Continuous (fun z : ℝ × Vec 2 => Lvec n t off z.1 z.2 (Pi.single a (1 : ℝ))) :=
    (continuous_Lvec n t off).clm_apply continuous_const
  have hL2 : Continuous (fun z : ℝ × Vec 2 => Lvec n t off z.1 z.2 (Pi.single b (1 : ℝ))) :=
    (continuous_Lvec n t off).clm_apply continuous_const
  exact (hPhi.mul hDL).add ((hPhi.mul hL1).mul hL2)

theorem continuous_D2_entry_diff (n t : Vec 2) (off : ℝ) (a b : Fin 2) :
    Continuous (fun z : ℝ × Vec 2 =>
      ((D2vec n t off z.1 z.2) (Pi.single a (1 : ℝ))) (Pi.single b (1 : ℝ)) -
      ((D2vec n t off 0 z.2) (Pi.single a (1 : ℝ))) (Pi.single b (1 : ℝ))) := by
  have hpt : Continuous (fun z : ℝ × Vec 2 => ((0 : ℝ), z.2)) :=
    Continuous.prodMk continuous_const continuous_snd
  have h0 : Continuous (fun z : ℝ × Vec 2 =>
      ((D2vec n t off 0 z.2) (Pi.single a (1 : ℝ))) (Pi.single b (1 : ℝ))) := by
    have hh := (continuous_D2_entry n t off a b).comp hpt
    simpa [Function.comp_def] using hh
  exact (continuous_D2_entry n t off a b).sub h0

theorem uniform_D1_diff (n t : Vec 2) (off : ℝ) (x0 : Vec 2) (R : ℝ) :
    ∀ η > 0, ∀ᶠ u in nhds (0 : ℝ), ∀ x : Vec 2, dist x x0 ≤ R →
      ‖D1vec n t off u x - D1vec n t off 0 x‖ ≤ η := by
  intro η hη
  have hcont : Continuous (fun z : ℝ × Vec 2 =>
      D1vec n t off z.1 z.2 - D1vec n t off 0 z.2) := by
    have h0 : Continuous (fun z : ℝ × Vec 2 => D1vec n t off 0 z.2) :=
      (continuous_D1vec n t off).comp
        (Continuous.prodMk (continuous_const : Continuous (fun _ : ℝ × Vec 2 => (0 : ℝ))) continuous_snd)
    exact (continuous_D1vec n t off).sub h0
  have hzero : ∀ x : Vec 2, dist x x0 ≤ R →
      D1vec n t off (0 : ℝ) x - D1vec n t off (0 : ℝ) x = 0 := by
    intro x hx; simp
  exact fan_uniform_zero (fun u x => D1vec n t off u x - D1vec n t off 0 x)
    hcont x0 R hzero η hη

theorem uniform_D2_entry_diff (n t : Vec 2) (off : ℝ) (a b : Fin 2) (x0 : Vec 2) (R : ℝ) :
    ∀ η > 0, ∀ᶠ u in nhds (0 : ℝ), ∀ x : Vec 2, dist x x0 ≤ R →
      |((D2vec n t off u x) (Pi.single a (1 : ℝ))) (Pi.single b (1 : ℝ)) -
       ((D2vec n t off 0 x) (Pi.single a (1 : ℝ))) (Pi.single b (1 : ℝ))| ≤ η := by
  intro η hη
  let G : ℝ → Vec 2 → ℝ := fun u x =>
    ((D2vec n t off u x) (Pi.single a (1 : ℝ))) (Pi.single b (1 : ℝ)) -
    ((D2vec n t off 0 x) (Pi.single a (1 : ℝ))) (Pi.single b (1 : ℝ))
  have hzero : ∀ x : Vec 2, dist x x0 ≤ R → G 0 x = 0 := by
    intro x hx; simp [G]
  have h := fan_uniform_zero G (continuous_D2_entry_diff n t off a b) x0 R hzero η hη
  simpa [G, Real.norm_eq_abs] using h

theorem clm2_norm_le_basis (L : Vec 2 →L[ℝ] ℝ) :
    ‖L‖ ≤ |L (Pi.single (0 : Fin 2) (1 : ℝ))| + |L (Pi.single (1 : Fin 2) (1 : ℝ))| := by
  have hM : 0 ≤ |L (Pi.single (0 : Fin 2) (1 : ℝ))| + |L (Pi.single (1 : Fin 2) (1 : ℝ))| := by positivity
  apply ContinuousLinearMap.opNorm_le_bound L hM
  intro v
  have hvec : v = v 0 • (Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2) +
      v 1 • (Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2) := by
    funext j; fin_cases j <;> simp
  have hv0 : ‖v 0‖ ≤ ‖v‖ := norm_le_pi_norm v 0
  have hv1 : ‖v 1‖ ≤ ‖v‖ := norm_le_pi_norm v 1
  have hLv : L v = v 0 • L (Pi.single (0 : Fin 2) (1 : ℝ)) +
      v 1 • L (Pi.single (1 : Fin 2) (1 : ℝ)) := by
    conv_lhs => rw [hvec]
    rw [map_add, map_smul, map_smul]
  rw [hLv]
  calc ‖v 0 • L (Pi.single (0 : Fin 2) (1 : ℝ)) +
        v 1 • L (Pi.single (1 : Fin 2) (1 : ℝ))‖
      ≤ ‖v 0 • L (Pi.single (0 : Fin 2) (1 : ℝ))‖ +
          ‖v 1 • L (Pi.single (1 : Fin 2) (1 : ℝ))‖ := norm_add_le _ _
    _ = ‖v 0‖ * ‖L (Pi.single (0 : Fin 2) (1 : ℝ))‖ +
          ‖v 1‖ * ‖L (Pi.single (1 : Fin 2) (1 : ℝ))‖ := by rw [norm_smul, norm_smul]
    _ ≤ ‖v‖ * ‖L (Pi.single (0 : Fin 2) (1 : ℝ))‖ +
          ‖v‖ * ‖L (Pi.single (1 : Fin 2) (1 : ℝ))‖ := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hv0 (norm_nonneg _)
        · exact mul_le_mul_of_nonneg_right hv1 (norm_nonneg _)
    _ = (‖L (Pi.single (0 : Fin 2) (1 : ℝ))‖ +
          ‖L (Pi.single (1 : Fin 2) (1 : ℝ))‖) * ‖v‖ := by ring
    _ = (|L (Pi.single (0 : Fin 2) (1 : ℝ))| +
          |L (Pi.single (1 : Fin 2) (1 : ℝ))|) * ‖v‖ := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]

theorem hessian_norm_le_entries (H : Vec 2 →L[ℝ] (Vec 2 →L[ℝ] ℝ)) :
    ‖H‖ ≤ |(H (Pi.single (0 : Fin 2) (1 : ℝ))) (Pi.single (0 : Fin 2) (1 : ℝ))| +
      |(H (Pi.single (0 : Fin 2) (1 : ℝ))) (Pi.single (1 : Fin 2) (1 : ℝ))| +
      |(H (Pi.single (1 : Fin 2) (1 : ℝ))) (Pi.single (0 : Fin 2) (1 : ℝ))| +
      |(H (Pi.single (1 : Fin 2) (1 : ℝ))) (Pi.single (1 : Fin 2) (1 : ℝ))| := by
  have h1 := hessian_norm_le_basis H
  have h2 := clm2_norm_le_basis (H (Pi.single (0 : Fin 2) (1 : ℝ)))
  have h3 := clm2_norm_le_basis (H (Pi.single (1 : Fin 2) (1 : ℝ)))
  linarith

theorem tgSumU_uniform_fderiv (K : ℕ) (δ : ℝ) (k : ℕ) (x0 : Vec 2) (R : ℝ) :
    ∀ η > 0, ∀ᶠ u in nhds (0 : ℝ), ∀ x : Vec 2, dist x x0 ≤ R →
      ‖fderiv ℝ (tgSumU K δ k u) x - fderiv ℝ (tgSumU K δ k 0) x‖ ≤ η := by
  intro η hη
  let ε : ℝ := η / ((pref k).card + 1)
  have hεpos : 0 < ε := by
    dsimp [ε]
    apply div_pos hη
    have hcard : (0 : ℝ) ≤ (pref k).card := Nat.cast_nonneg _
    linarith
  have hev : ∀ᶠ u in nhds (0 : ℝ), ∀ p ∈ pref k, ∀ x : Vec 2, dist x x0 ≤ R →
      ‖tgD1f K δ p u x - tgD1f K δ p 0 x‖ ≤ ε := by
    rw [eventually_all_finset]
    rintro ⟨c, i⟩ hp
    simpa [tgD1f] using
      uniform_D1_diff (tgN K δ c i) (tgT K δ c i) (tgOff K δ c i) x0 R ε hεpos
  filter_upwards [hev] with u hu
  intro x hx
  have hdiff : fderiv ℝ (tgSumU K δ k u) x - fderiv ℝ (tgSumU K δ k 0) x =
      ∑ p ∈ pref k, (tgD1f K δ p u x - tgD1f K δ p 0 x) := by
    rw [tgSumU_fderiv K δ k u x, tgSumU_fderiv K δ k 0 x]
    exact (Finset.sum_sub_distrib
      (fun p : Fin 3 × ℤ => tgD1f K δ p u x)
      (fun p => tgD1f K δ p 0 x)).symm
  rw [hdiff]
  calc ‖∑ p ∈ pref k, (tgD1f K δ p u x - tgD1f K δ p 0 x)‖
      ≤ ∑ p ∈ pref k, ‖tgD1f K δ p u x - tgD1f K δ p 0 x‖ :=
        norm_sum_le (pref k) (fun p => tgD1f K δ p u x - tgD1f K δ p 0 x)
    _ ≤ ∑ p ∈ pref k, ε := Finset.sum_le_sum (fun p hp => hu p hp x hx)
    _ = ((pref k).card : ℝ) * ε := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ η := by
        have hcard : (0 : ℝ) ≤ (pref k).card := Nat.cast_nonneg _
        have hpos : (0 : ℝ) < (pref k).card + 1 := by linarith
        calc ((pref k).card : ℝ) * ε
            = η * (((pref k).card : ℝ) / ((pref k).card + 1)) := by
              dsimp [ε]
              field_simp
          _ ≤ η * 1 := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hη)
              rw [div_le_one hpos]
              linarith
          _ = η := by ring

theorem tgSumU_uniform_hessian (K : ℕ) (δ : ℝ) (k : ℕ) (x0 : Vec 2) (R : ℝ) :
    ∀ η > 0, ∀ᶠ u in nhds (0 : ℝ), ∀ x : Vec 2, dist x x0 ≤ R →
      ‖fderiv ℝ (fderiv ℝ (tgSumU K δ k u)) x -
        fderiv ℝ (fderiv ℝ (tgSumU K δ k 0)) x‖ ≤ η := by
  intro η hη
  let ε : ℝ := η / (4 * ((pref k).card + 1))
  have hεpos : 0 < ε := by
    dsimp [ε]
    apply div_pos hη
    have hcard : (0 : ℝ) ≤ (pref k).card := Nat.cast_nonneg _
    linarith
  have hev : ∀ᶠ u in nhds (0 : ℝ), ∀ p ∈ pref k, ∀ a b : Fin 2, ∀ x : Vec 2,
      dist x x0 ≤ R →
      |((tgD2f K δ p u x) (Pi.single a (1 : ℝ))) (Pi.single b (1 : ℝ)) -
       ((tgD2f K δ p 0 x) (Pi.single a (1 : ℝ))) (Pi.single b (1 : ℝ))| ≤ ε := by
    rw [eventually_all_finset]
    rintro ⟨c, i⟩ hp
    have h00 := uniform_D2_entry_diff (tgN K δ c i) (tgT K δ c i) (tgOff K δ c i) 0 0 x0 R ε hεpos
    have h01 := uniform_D2_entry_diff (tgN K δ c i) (tgT K δ c i) (tgOff K δ c i) 0 1 x0 R ε hεpos
    have h10 := uniform_D2_entry_diff (tgN K δ c i) (tgT K δ c i) (tgOff K δ c i) 1 0 x0 R ε hεpos
    have h11 := uniform_D2_entry_diff (tgN K δ c i) (tgT K δ c i) (tgOff K δ c i) 1 1 x0 R ε hεpos
    filter_upwards [h00, h01, h10, h11] with u h00 h01 h10 h11
    intro a b x hx
    fin_cases a <;> fin_cases b
    · simpa [tgD2f] using h00 x hx
    · simpa [tgD2f] using h01 x hx
    · simpa [tgD2f] using h10 x hx
    · simpa [tgD2f] using h11 x hx
  filter_upwards [hev] with u hu
  intro x hx
  have hdiff : fderiv ℝ (fderiv ℝ (tgSumU K δ k u)) x -
      fderiv ℝ (fderiv ℝ (tgSumU K δ k 0)) x =
      ∑ p ∈ pref k, (tgD2f K δ p u x - tgD2f K δ p 0 x) := by
    rw [tgSumU_hessian K δ k u x, tgSumU_hessian K δ k 0 x]
    exact (Finset.sum_sub_distrib
      (fun p : Fin 3 × ℤ => tgD2f K δ p u x)
      (fun p => tgD2f K δ p 0 x)).symm
  rw [hdiff]
  have hrew : ∀ (p : Fin 3 × ℤ), ∀ a b : Fin 2,
      (((tgD2f K δ p u x - tgD2f K δ p 0 x) (Pi.single a (1 : ℝ))) (Pi.single b (1 : ℝ))) =
      (((tgD2f K δ p u x) (Pi.single a (1 : ℝ))) (Pi.single b (1 : ℝ))) -
      (((tgD2f K δ p 0 x) (Pi.single a (1 : ℝ))) (Pi.single b (1 : ℝ))) := by
    intro p a b
    simp
  calc ‖∑ p ∈ pref k, (tgD2f K δ p u x - tgD2f K δ p 0 x)‖
      ≤ ∑ p ∈ pref k, ‖tgD2f K δ p u x - tgD2f K δ p 0 x‖ :=
        norm_sum_le (pref k) (fun p => tgD2f K δ p u x - tgD2f K δ p 0 x)
    _ ≤ ∑ p ∈ pref k, 4 * ε := by
        apply Finset.sum_le_sum
        intro p hp
        have hb := hessian_norm_le_entries (tgD2f K δ p u x - tgD2f K δ p 0 x)
        have e00 := hu p hp 0 0 x hx
        have e01 := hu p hp 0 1 x hx
        have e10 := hu p hp 1 0 x hx
        have e11 := hu p hp 1 1 x hx
        calc ‖tgD2f K δ p u x - tgD2f K δ p 0 x‖
            ≤ |(((tgD2f K δ p u x - tgD2f K δ p 0 x) (Pi.single 0 (1 : ℝ))) (Pi.single 0 (1 : ℝ)))| +
              |(((tgD2f K δ p u x - tgD2f K δ p 0 x) (Pi.single 0 (1 : ℝ))) (Pi.single 1 (1 : ℝ)))| +
              |(((tgD2f K δ p u x - tgD2f K δ p 0 x) (Pi.single 1 (1 : ℝ))) (Pi.single 0 (1 : ℝ)))| +
              |(((tgD2f K δ p u x - tgD2f K δ p 0 x) (Pi.single 1 (1 : ℝ))) (Pi.single 1 (1 : ℝ)))| := hb
          _ = |(((tgD2f K δ p u x) (Pi.single 0 (1 : ℝ))) (Pi.single 0 (1 : ℝ))) -
                (((tgD2f K δ p 0 x) (Pi.single 0 (1 : ℝ))) (Pi.single 0 (1 : ℝ)))| +
              |(((tgD2f K δ p u x) (Pi.single 0 (1 : ℝ))) (Pi.single 1 (1 : ℝ))) -
                (((tgD2f K δ p 0 x) (Pi.single 0 (1 : ℝ))) (Pi.single 1 (1 : ℝ)))| +
              |(((tgD2f K δ p u x) (Pi.single 1 (1 : ℝ))) (Pi.single 0 (1 : ℝ))) -
                (((tgD2f K δ p 0 x) (Pi.single 1 (1 : ℝ))) (Pi.single 0 (1 : ℝ)))| +
              |(((tgD2f K δ p u x) (Pi.single 1 (1 : ℝ))) (Pi.single 1 (1 : ℝ))) -
                (((tgD2f K δ p 0 x) (Pi.single 1 (1 : ℝ))) (Pi.single 1 (1 : ℝ)))| :=
            by rw [hrew p 0 0, hrew p 0 1, hrew p 1 0, hrew p 1 1]
          _ ≤ ε + ε + ε + ε := by
              have e00' : |(((tgD2f K δ p u x) (Pi.single 0 (1 : ℝ))) (Pi.single 0 (1 : ℝ))) -
                  (((tgD2f K δ p 0 x) (Pi.single 0 (1 : ℝ))) (Pi.single 0 (1 : ℝ)))| ≤ ε :=
                by simpa using e00
              have e01' : |(((tgD2f K δ p u x) (Pi.single 0 (1 : ℝ))) (Pi.single 1 (1 : ℝ))) -
                  (((tgD2f K δ p 0 x) (Pi.single 0 (1 : ℝ))) (Pi.single 1 (1 : ℝ)))| ≤ ε :=
                by simpa using e01
              have e10' : |(((tgD2f K δ p u x) (Pi.single 1 (1 : ℝ))) (Pi.single 0 (1 : ℝ))) -
                  (((tgD2f K δ p 0 x) (Pi.single 1 (1 : ℝ))) (Pi.single 0 (1 : ℝ)))| ≤ ε :=
                by simpa using e10
              have e11' : |(((tgD2f K δ p u x) (Pi.single 1 (1 : ℝ))) (Pi.single 1 (1 : ℝ))) -
                  (((tgD2f K δ p 0 x) (Pi.single 1 (1 : ℝ))) (Pi.single 1 (1 : ℝ)))| ≤ ε :=
                by simpa using e11
              linarith
          _ = 4 * ε := by ring
    _ = ((pref k).card : ℝ) * (4 * ε) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ η := by
        have hcard : (0 : ℝ) ≤ (pref k).card := Nat.cast_nonneg _
        have hpos : (0 : ℝ) < (pref k).card + 1 := by linarith
        calc ((pref k).card : ℝ) * (4 * ε)
            = η * (((pref k).card : ℝ) / ((pref k).card + 1)) := by
              dsimp [ε]
              field_simp
          _ ≤ η * 1 := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hη)
              rw [div_le_one hpos]
              linarith
          _ = η := by ring

theorem tgSumU_persist (K : ℕ) (δ : ℝ) (k : ℕ) (x0 : Vec 2) (R : ℝ) (hR : 0 < R)
    (h0 : IsNondegMode (tgLimitSum K δ k) x0) :
    ∀ r > 0, ∀ᶠ u in nhds (0 : ℝ), ∃ p : Vec 2,
      IsNondegMode (tgSumU K δ k u) p ∧ dist p x0 < r := by
  apply mode_persists_of_c2_uniform (l := nhds (0 : ℝ)) (f := fun u => tgSumU K δ k u)
    (f0 := tgLimitSum K δ k) (x0 := x0) (R := R) hR
  · exact tgLimitSum_contDiff K δ k
  · intro u
    exact tgSumU_contDiff K δ k u
  · exact h0
  · exact tgSumU_uniform_fderiv K δ k x0 R
  · exact tgSumU_uniform_hessian K δ k x0 R

end GmmUniversal
