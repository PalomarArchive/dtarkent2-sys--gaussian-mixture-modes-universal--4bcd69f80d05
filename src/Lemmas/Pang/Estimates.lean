module

public import Lemmas.Pang.Factors
public import Mathlib

@[expose] public section

set_option autoImplicit false
open Set Filter
open scoped Topology

namespace GmmUniversal

noncomputable def uFac (eps : ℝ) (r i : ℕ) (u : ℝ) : ℝ :=
  hfac eps i (eps ^ (3 * r + 1) * (1 + u))

lemma uFac_def (eps : ℝ) (r i : ℕ) (u : ℝ) :
    uFac eps r i u = Real.exp (-(1 / 2 : ℝ) *
      (((eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * i + 1)) /
        (eps ^ (3 * i))) ^ 2)) := by
  simp [uFac, hfac]

lemma abs_exp_neg_sub_one_le {t : ℝ} (ht0 : 0 ≤ t) :
    |Real.exp (-t) - 1| ≤ t := by
  have hle : Real.exp (-t) ≤ 1 := (Real.exp_le_one_iff).2 (by linarith)
  have hge : 1 - t ≤ Real.exp (-t) := by
    have := Real.add_one_le_exp (-t)
    linarith
  rw [abs_of_nonpos (by linarith)]
  linarith

lemma uFac_deriv_eq (eps : ℝ) (heps : 0 < eps) (r i : ℕ) :
    deriv (uFac eps r i) = fun u =>
      -(eps ^ (3 * r + 1)) *
        ((eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * i + 1)) /
          (eps ^ (3 * i)) ^ 2) * uFac eps r i u := by
  funext u
  have hlin : HasDerivAt (fun u : ℝ => eps ^ (3 * r + 1) * (1 + u)) (eps ^ (3 * r + 1)) u := by
    have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 u := by
      simpa using (hasDerivAt_id u).const_add 1
    simpa using h1.const_mul (eps ^ (3 * r + 1))
  have hf := hfac_hasDerivAt eps heps i (eps ^ (3 * r + 1) * (1 + u))
  have hcomp := hf.comp u hlin
  have hfun : (hfac eps i ∘ fun u : ℝ => eps ^ (3 * r + 1) * (1 + u)) = uFac eps r i := by
    funext v; simp [uFac]
  rw [hfun] at hcomp
  have hd := hcomp.deriv
  convert hd using 1
  simp [uFac]
  ring

lemma uFac_hasDerivAt_deriv (eps : ℝ) (heps : 0 < eps) (r i : ℕ) (u : ℝ) :
    HasDerivAt (deriv (uFac eps r i))
      ((eps ^ (3 * r + 1)) ^ 2 *
        (((eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * i + 1)) ^ 2 /
          (eps ^ (3 * i)) ^ 4 - 1 / (eps ^ (3 * i)) ^ 2) * uFac eps r i u)) u := by
  let a : ℝ := eps ^ (3 * r + 1)
  let z : ℝ := a * (1 + u)
  have hlin : HasDerivAt (fun v : ℝ => a * (1 + v)) a u := by
    have h1 : HasDerivAt (fun v : ℝ => 1 + v) 1 u := by
      simpa using (hasDerivAt_id u).const_add 1
    simpa using h1.const_mul a
  have hd := hfac_hasDerivAt_deriv eps heps i z
  have hcomp := hd.comp u hlin
  have hmul : HasDerivAt (fun v : ℝ => a * deriv (hfac eps i) (a * (1 + v)))
      (a * ((((z - eps ^ (3 * i + 1)) ^ 2 / (eps ^ (3 * i)) ^ 4 -
          1 / (eps ^ (3 * i)) ^ 2) * hfac eps i z) * a)) u := by
    exact hcomp.const_mul a
  have hfun : deriv (uFac eps r i) = fun v => a * deriv (hfac eps i) (a * (1 + v)) := by
    funext v
    rw [uFac_deriv_eq eps heps r i, hfac_deriv eps heps i]
    simp [a, uFac]
    ring
  rw [hfun]
  convert hmul using 1
  simp [a, z, uFac]
  ring

lemma uFac_second_deriv_eq (eps : ℝ) (heps : 0 < eps) (r i : ℕ) :
    deriv (deriv (uFac eps r i)) = fun u =>
      (eps ^ (3 * r + 1) / eps ^ (3 * i)) ^ 2 *
        ((((eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * i + 1)) / eps ^ (3 * i)) ^ 2) - 1) *
        uFac eps r i u := by
  funext u
  have h := (uFac_hasDerivAt_deriv eps heps r i u).deriv
  have hpos : eps ^ (3 * i) ≠ 0 := (pow_pos heps _).ne'
  rw [h]
  field_simp [hpos]

lemma uFac_differentiable (eps : ℝ) (r i : ℕ) :
    Differentiable ℝ (uFac eps r i) := by
  have h : uFac eps r i = fun u => Real.exp (-(1 / 2 : ℝ) *
      (((eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * i + 1)) /
        (eps ^ (3 * i))) ^ 2)) := by
    funext u; exact uFac_def eps r i u
  rw [h]
  fun_prop

lemma uFac_deriv_differentiable (eps : ℝ) (heps : 0 < eps) (r i : ℕ) :
    Differentiable ℝ (deriv (uFac eps r i)) := fun u =>
  (uFac_hasDerivAt_deriv eps heps r i u).differentiableAt

lemma uFac_eq_r (eps : ℝ) (heps : 0 < eps) (r : ℕ) (u : ℝ) :
    uFac eps r r u = Real.exp (-(1 / 2 : ℝ) * (eps * u) ^ 2) := by
  simp only [uFac, hfac]
  congr 1
  have hpos : eps ^ (3 * r) ≠ 0 := (pow_pos heps _).ne'
  field_simp [hpos]
  ring

lemma uFac_lt_form (eps : ℝ) (heps : 0 < eps) (r i : ℕ) (hir : i < r) (u : ℝ) :
    (eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * i + 1)) / eps ^ (3 * i) =
      eps * (eps ^ (3 * (r - i)) * (1 + u) - 1) := by
  have hirle : i ≤ r := le_of_lt hir
  have hr : r = i + (r - i) := (Nat.add_sub_of_le hirle).symm
  conv_lhs => rw [hr]
  have hpos : eps ^ (3 * i) ≠ 0 := (pow_pos heps _).ne'
  rw [show 3 * (i + (r - i)) + 1 = (3 * i) + (3 * (r - i) + 1) by ring]
  rw [pow_add, pow_add]
  field_simp [hpos]
  ring

lemma uFac_lt_factor_eq (eps : ℝ) (heps : 0 < eps) (r i : ℕ) (hir : i < r) :
    eps ^ (3 * r + 1) / eps ^ (3 * i) = eps ^ (3 * (r - i) + 1) := by
  have hirle : i ≤ r := le_of_lt hir
  have hr : r = i + (r - i) := (Nat.add_sub_of_le hirle).symm
  conv_lhs => rw [hr]
  have hpos : eps ^ (3 * i) ≠ 0 := (pow_pos heps _).ne'
  rw [show 3 * (i + (r - i)) + 1 = (3 * i) + (3 * (r - i) + 1) by ring]
  rw [pow_add]
  field_simp [hpos]

lemma uFac_lt_ratio_abs (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1 / 2)
    (r i : ℕ) (hir : i < r) (u : ℝ) (hu : |u| ≤ 1 / 4) :
    |(eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * i + 1)) / eps ^ (3 * i)| ≤ 2 * eps := by
  have heps1' : eps ≤ 1 := by linarith
  rw [uFac_lt_form eps heps r i hir u]
  have hpow_le : eps ^ (3 * (r - i)) ≤ eps ^ 3 := by
    apply pow_le_pow_of_le_one (le_of_lt heps) heps1'
    have := Nat.sub_pos_of_lt hir; omega
  have hpow_nonneg : 0 ≤ eps ^ (3 * (r - i)) := pow_nonneg (le_of_lt heps) _
  have h1u : |1 + u| ≤ 5 / 4 := by
    have h := abs_le.mp hu
    have hpos : 0 ≤ 1 + u := by linarith
    rw [abs_of_nonneg hpos]; linarith
  have hpow8 : eps ^ (3 * (r - i)) ≤ 1 / 8 := by
    have hp := pow_le_pow_left₀ (le_of_lt heps) heps1 3
    norm_num at hp ⊢
    linarith
  have hprod : |eps ^ (3 * (r - i)) * (1 + u)| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_nonneg hpow_nonneg]
    nlinarith [abs_nonneg (1 + u)]
  have hinner : |eps ^ (3 * (r - i)) * (1 + u) - 1| ≤ 2 := by
    have hle := abs_le.mp hprod
    rw [abs_le]; constructor <;> linarith
  rw [abs_mul, abs_of_nonneg (le_of_lt heps)]
  have := mul_le_mul_of_nonneg_left hinner (le_of_lt heps)
  nlinarith

lemma uFac_lt_close_one (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1 / 2)
    (r i : ℕ) (hir : i < r) (u : ℝ) (hu : |u| ≤ 1 / 4) :
    |uFac eps r i u - 1| ≤ 2 * eps ^ 2 := by
  have hfac_eq : uFac eps r i u = Real.exp (-(1 / 2 : ℝ) *
      ((eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * i + 1)) / eps ^ (3 * i)) ^ 2) := by
    simp [uFac, hfac]
  have hratio_abs := uFac_lt_ratio_abs eps heps heps1 r i hir u hu
  have hsq_le : ((eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * i + 1)) / eps ^ (3 * i)) ^ 2 ≤ 4 * eps ^ 2 := by
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hratio_abs 2
    rw [sq_abs] at hpow
    have hrhs : (2 * eps) ^ 2 = 4 * eps ^ 2 := by ring
    linarith
  rw [hfac_eq]
  let t : ℝ := (1 / 2 : ℝ) *
      ((eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * i + 1)) / eps ^ (3 * i)) ^ 2
  have ht0 : 0 ≤ t := by positivity
  have ht_le : t ≤ 2 * eps ^ 2 := by dsimp [t]; nlinarith [hsq_le]
  have habs := abs_exp_neg_sub_one_le ht0
  have hrewrite : Real.exp (-(1 / 2 : ℝ) *
      ((eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * i + 1)) / eps ^ (3 * i)) ^ 2) = Real.exp (-t) := by
    dsimp [t]; ring_nf
  rw [hrewrite]
  linarith

lemma uFac_lt_deriv_bound (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1 / 2)
    (r i : ℕ) (hir : i < r) (u : ℝ) (hu : |u| ≤ 1 / 4) :
    |deriv (uFac eps r i) u| ≤ 2 * eps ^ 5 := by
  have heps1' : eps ≤ 1 := by linarith
  have hratio_abs := uFac_lt_ratio_abs eps heps heps1 r i hir u hu
  have hfac_le : |uFac eps r i u| ≤ 1 := by
    rw [uFac_def, abs_of_pos (Real.exp_pos _)]
    apply (Real.exp_le_one_iff).2
    have hsq : 0 ≤ ((eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * i + 1)) /
        eps ^ (3 * i)) ^ 2 := sq_nonneg _
    nlinarith
  have hfactor_le : |eps ^ (3 * r + 1) / eps ^ (3 * i)| ≤ eps ^ 4 := by
    rw [uFac_lt_factor_eq eps heps r i hir]
    rw [abs_of_pos (pow_pos heps _)]
    have hge4 : 4 ≤ 3 * (r - i) + 1 := by have := Nat.sub_pos_of_lt hir; omega
    exact pow_le_pow_of_le_one (le_of_lt heps) heps1' hge4
  have hder := congr_fun (uFac_deriv_eq eps heps r i) u
  rw [hder]
  have hrew : -(eps ^ (3 * r + 1)) *
      ((eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * i + 1)) / (eps ^ (3 * i)) ^ 2) *
        uFac eps r i u =
      -((eps ^ (3 * r + 1) / eps ^ (3 * i)) *
        (((eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * i + 1)) / eps ^ (3 * i))) *
        uFac eps r i u) := by
    have hpos : eps ^ (3 * i) ≠ 0 := (pow_pos heps _).ne'
    field_simp [hpos]
  rw [hrew, abs_neg, abs_mul, abs_mul]
  have h1 := mul_le_mul hfactor_le hratio_abs (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul h1 hfac_le (abs_nonneg _) (by positivity)
  have hcalc : eps ^ 4 * (2 * eps) * 1 = 2 * eps ^ 5 := by ring
  rw [hcalc] at h2
  exact h2

lemma uFac_lt_second_bound (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1 / 2)
    (r i : ℕ) (hir : i < r) (u : ℝ) (hu : |u| ≤ 1 / 4) :
    |deriv (deriv (uFac eps r i)) u| ≤ 2 * eps ^ 8 := by
  have heps1' : eps ≤ 1 := by linarith
  have hratio_abs := uFac_lt_ratio_abs eps heps heps1 r i hir u hu
  have hfac_le : |uFac eps r i u| ≤ 1 := by
    rw [uFac_def, abs_of_pos (Real.exp_pos _)]
    apply (Real.exp_le_one_iff).2
    have hsq : 0 ≤ ((eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * i + 1)) /
        eps ^ (3 * i)) ^ 2 := sq_nonneg _
    nlinarith
  have hfactor_le : |eps ^ (3 * r + 1) / eps ^ (3 * i)| ≤ eps ^ 4 := by
    rw [uFac_lt_factor_eq eps heps r i hir]
    rw [abs_of_pos (pow_pos heps _)]
    have hge4 : 4 ≤ 3 * (r - i) + 1 := by have := Nat.sub_pos_of_lt hir; omega
    exact pow_le_pow_of_le_one (le_of_lt heps) heps1' hge4
  have hsq_abs : |(eps ^ (3 * r + 1) / eps ^ (3 * i)) ^ 2| ≤ eps ^ 8 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    have hthis := pow_le_pow_left₀ (abs_nonneg _) hfactor_le 2
    rw [sq_abs] at hthis
    have he : (eps ^ 4) ^ 2 = eps ^ 8 := by ring
    nlinarith [hthis]
  have hratio_sq_le : ((eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * i + 1)) /
        eps ^ (3 * i)) ^ 2 ≤ 4 * eps ^ 2 := by
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hratio_abs 2
    rw [sq_abs] at hpow
    have hrhs : (2 * eps) ^ 2 = 4 * eps ^ 2 := by ring
    linarith
  have hinner_abs : |((eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * i + 1)) /
        eps ^ (3 * i)) ^ 2 - 1| ≤ 2 := by
    rw [abs_le]; constructor <;> nlinarith [hratio_sq_le, sq_nonneg eps]
  have hsec := congr_fun (uFac_second_deriv_eq eps heps r i) u
  rw [hsec, abs_mul, abs_mul]
  have h1 := mul_le_mul hsq_abs hinner_abs (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul h1 hfac_le (abs_nonneg _) (by positivity)
  have hcalc : eps ^ 8 * 2 * 1 = 2 * eps ^ 8 := by ring
  rw [hcalc] at h2
  exact h2

lemma uFac_gt_form (eps : ℝ) (heps : 0 < eps) (r i : ℕ) (hri : r < i) (u : ℝ) :
    (eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * i + 1)) / eps ^ (3 * i) =
      eps * ((1 + u) / eps ^ (3 * (i - r)) - 1) := by
  have hirle : r ≤ i := le_of_lt hri
  have hi : i = r + (i - r) := (Nat.add_sub_of_le hirle).symm
  conv_lhs => rw [hi]
  have hpos : eps ^ (3 * r) ≠ 0 := (pow_pos heps _).ne'
  have hposi : eps ^ (3 * (r + (i - r))) ≠ 0 := (pow_pos heps _).ne'
  rw [show 3 * (r + (i - r)) + 1 = (3 * r) + (3 * (i - r) + 1) by ring]
  rw [pow_add, pow_add]
  rw [show 3 * (r + (i - r)) = 3 * r + 3 * (i - r) by ring, pow_add]
  field_simp [hpos, hposi]
  ring

lemma uFac_gt_bound (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1 / 2)
    (r i : ℕ) (hri : r < i) (u : ℝ) (hu : |u| ≤ 1 / 4) :
    uFac eps r i u ≤ Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) := by
  have heps1' : eps ≤ 1 := by linarith
  have hform := uFac_gt_form eps heps r i hri u
  have hdpos : 0 < i - r := Nat.sub_pos_of_lt hri
  have hpowpos : 0 < eps ^ (3 * (i - r)) := pow_pos heps _
  have hpow_le : eps ^ (3 * (i - r)) ≤ eps ^ 3 := by
    apply pow_le_pow_of_le_one (le_of_lt heps) heps1'
    have := hdpos; omega
  have hinv_ge : (eps ^ 3)⁻¹ ≤ (eps ^ (3 * (i - r)))⁻¹ :=
    (inv_le_inv₀ (pow_pos heps 3) hpowpos).2 hpow_le
  have hu_ge : (3 / 4 : ℝ) ≤ 1 + u := by
    have h := abs_le.mp hu
    linarith
  have hterm : (3 / 4 : ℝ) * (eps ^ 3)⁻¹ ≤ (1 + u) / eps ^ (3 * (i - r)) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hu_ge hinv_ge (by positivity) (by linarith)
  have hratio_ge : (1 / 2 : ℝ) * (eps ^ 2)⁻¹ ≤
      eps * ((1 + u) / eps ^ (3 * (i - r)) - 1) := by
    have hstep : eps * ((1 + u) / eps ^ (3 * (i - r)) - 1) >=
        eps * ((3 / 4 : ℝ) * (eps ^ 3)⁻¹ - 1) := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt heps)
      linarith
    have hcalc : eps * ((3 / 4 : ℝ) * (eps ^ 3)⁻¹ - 1) =
        (3 / 4 : ℝ) * (eps ^ 2)⁻¹ - eps := by
      have hne : eps ≠ 0 := heps.ne'
      field_simp [hne]
    rw [hcalc] at hstep
    have hrhs : (3 / 4 : ℝ) * (eps ^ 2)⁻¹ - eps ≥ (1 / 2 : ℝ) * (eps ^ 2)⁻¹ := by
      have hcube : eps ^ 3 ≤ 1 / 8 := by
        have := pow_le_pow_left₀ (le_of_lt heps) heps1 3
        norm_num at this; linarith
      have hpos2 : 0 < eps ^ 2 := pow_pos heps 2
      have heq : (3 / 4 : ℝ) * (eps ^ 2)⁻¹ - eps -
          (1 / 2 : ℝ) * (eps ^ 2)⁻¹ = (1 / 4 - eps ^ 3) * (eps ^ 2)⁻¹ := by
        have hne2 : eps ^ 2 ≠ 0 := hpos2.ne'
        field_simp [hne2]
        ring
      have hnonneg : 0 ≤ (1 / 4 - eps ^ 3) * (eps ^ 2)⁻¹ := by
        have h1 : 0 ≤ 1 / 4 - eps ^ 3 := by linarith
        positivity
      linarith
    linarith
  have hratio_sq : ((1 / 2 : ℝ) * (eps ^ 2)⁻¹) ^ 2 ≤
      ((eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * i + 1)) / eps ^ (3 * i)) ^ 2 := by
    rw [hform]
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * (eps ^ 2)⁻¹ := by positivity
    exact pow_le_pow_left₀ hnonneg hratio_ge 2
  have hexp_arg : -(1 / 2 : ℝ) *
      ((eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * i + 1)) / eps ^ (3 * i)) ^ 2 ≤
      -(1 / 8 : ℝ) * (eps ^ 4)⁻¹ := by
    have hsq : ((1 / 2 : ℝ) * (eps ^ 2)⁻¹) ^ 2 = (1 / 4 : ℝ) * (eps ^ 4)⁻¹ := by
      have hne : eps ≠ 0 := heps.ne'
      field_simp [hne]
      ring
    nlinarith [hratio_sq]
  rw [uFac_def]
  exact Real.exp_le_exp.mpr hexp_arg

lemma uFac_gt_ratio_abs (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1 / 2)
    (r i : ℕ) (hri : r < i) (u : ℝ) (hu : |u| ≤ 1 / 4) :
    |(eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * i + 1)) / eps ^ (3 * i)| ≤
      3 * (eps ^ (3 * i))⁻¹ := by
  have heps1' : eps ≤ 1 := by linarith
  have hform := uFac_gt_form eps heps r i hri u
  have hdpos : 0 < i - r := Nat.sub_pos_of_lt hri
  have hpowpos : 0 < eps ^ (3 * (i - r)) := pow_pos heps _
  have hpow_ge : eps ^ (3 * i) ≤ eps ^ (3 * (i - r)) := by
    apply pow_le_pow_of_le_one (le_of_lt heps) heps1'
    have := hdpos; omega
  have hinv_le : (eps ^ (3 * (i - r)))⁻¹ ≤ (eps ^ (3 * i))⁻¹ :=
    (inv_le_inv₀ hpowpos (pow_pos heps _)).2 hpow_ge
  have hu_le : |1 + u| ≤ 5 / 4 := by
    have h := abs_le.mp hu
    have hpos : 0 ≤ 1 + u := by linarith
    rw [abs_of_nonneg hpos]; linarith
  have hterm_le : |(1 + u) / eps ^ (3 * (i - r))| ≤ (5 / 4) * (eps ^ (3 * i))⁻¹ := by
    rw [abs_div, abs_of_pos hpowpos]
    calc |1 + u| / eps ^ (3 * (i - r))
        = |1 + u| * (eps ^ (3 * (i - r)))⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ (5 / 4) * (eps ^ (3 * (i - r)))⁻¹ :=
          mul_le_mul hu_le (le_refl _) (by positivity) (by norm_num)
      _ ≤ (5 / 4) * (eps ^ (3 * i))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_le (by norm_num)
  have hratio_le : |eps * ((1 + u) / eps ^ (3 * (i - r)) - 1)| ≤
      3 * (eps ^ (3 * i))⁻¹ := by
    rw [abs_mul, abs_of_nonneg (le_of_lt heps)]
    have hle1 : |(1 + u) / eps ^ (3 * (i - r)) - 1| ≤
        |(1 + u) / eps ^ (3 * (i - r))| + 1 := by
      have := abs_sub ((1 + u) / eps ^ (3 * (i - r))) 1; simpa using this
    have hge1 : 1 ≤ (eps ^ (3 * i))⁻¹ := by
      have : eps ^ (3 * i) ≤ 1 := pow_le_one₀ (le_of_lt heps) heps1'
      exact (one_le_inv₀ (pow_pos heps _)).2 this
    have hinner : |(1 + u) / eps ^ (3 * (i - r)) - 1| ≤
        (9 / 4) * (eps ^ (3 * i))⁻¹ := by
      have hsum := add_le_add hterm_le hge1
      linarith [hle1]
    have hcalc := mul_le_mul_of_nonneg_left hinner (le_of_lt heps)
    have hrhs : eps * ((9 / 4) * (eps ^ (3 * i))⁻¹) ≤ 3 * (eps ^ (3 * i))⁻¹ := by
      have h1 : 0 ≤ (eps ^ (3 * i))⁻¹ := by positivity
      have hepsle : eps * (9 / 4) ≤ 3 := by linarith
      have := mul_le_mul_of_nonneg_right hepsle h1
      nlinarith
    linarith
  rw [hform]
  exact hratio_le

lemma inv_pair_eq (a : ℝ) : a⁻¹ * a⁻¹ = (a^2)⁻¹ := by
  rw [← mul_inv]
  ring_nf

lemma uFac_factor_bound (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1 / 2)
    (r i : ℕ) :
    |eps ^ (3 * r + 1) / eps ^ (3 * i)| ≤ (eps ^ (3 * i))⁻¹ := by
  have heps1' : eps ≤ 1 := by linarith
  have hpos : 0 < eps ^ (3 * r + 1) / eps ^ (3 * i) :=
    div_pos (pow_pos heps _) (pow_pos heps _)
  rw [abs_of_pos hpos, div_eq_mul_inv]
  calc eps ^ (3 * r + 1) * (eps ^ (3 * i))⁻¹
      ≤ 1 * (eps ^ (3 * i))⁻¹ :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (le_of_lt heps) heps1') (by positivity)
    _ = (eps ^ (3 * i))⁻¹ := one_mul _

lemma uFac_gt_deriv_bound (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1 / 2)
    (r i : ℕ) (hri : r < i) (u : ℝ) (hu : |u| ≤ 1 / 4) :
    |deriv (uFac eps r i) u| ≤
      3 * (eps ^ (8 * i))⁻¹ * Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) := by
  set E : ℝ := Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹)
  have hE0 : 0 ≤ E := le_of_lt (Real.exp_pos _)
  have hfac_le : |uFac eps r i u| ≤ E := by
    have hpos : 0 ≤ uFac eps r i u := le_of_lt (by rw [uFac_def]; exact Real.exp_pos _)
    rw [abs_of_nonneg hpos]
    exact uFac_gt_bound eps heps heps1 r i hri u hu
  have hratio := uFac_gt_ratio_abs eps heps heps1 r i hri u hu
  have hfactor := uFac_factor_bound eps heps heps1 r i
  have hder := congr_fun (uFac_deriv_eq eps heps r i) u
  rw [hder]
  have hrew : -(eps ^ (3 * r + 1)) *
      ((eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * i + 1)) / (eps ^ (3 * i)) ^ 2) *
        uFac eps r i u =
      -((eps ^ (3 * r + 1) / eps ^ (3 * i)) *
        (((eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * i + 1)) / eps ^ (3 * i))) *
        uFac eps r i u) := by
    have hpos : eps ^ (3 * i) ≠ 0 := (pow_pos heps _).ne'
    field_simp [hpos]
  rw [hrew, abs_neg, abs_mul, abs_mul]
  have h1 := mul_le_mul hfactor hratio (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul h1 hfac_le (abs_nonneg _) (by positivity)
  have hsqle : (eps ^ (3 * i))⁻¹ * (3 * (eps ^ (3 * i))⁻¹) ≤
      3 * (eps ^ (8 * i))⁻¹ := by
    have hle : (eps ^ (6 * i))⁻¹ ≤ (eps ^ (8 * i))⁻¹ := by
      apply (inv_le_inv₀ (pow_pos heps _) (pow_pos heps _)).2
      apply pow_le_pow_of_le_one (le_of_lt heps) (by linarith)
      omega
    have heq : (eps ^ (3 * i))⁻¹ * (eps ^ (3 * i))⁻¹ = (eps ^ (6 * i))⁻¹ := by
      have h := inv_pair_eq (eps ^ (3 * i))
      rw [h]
      congr 1
      rw [pow_mul]
      ring_nf
    calc (eps ^ (3 * i))⁻¹ * (3 * (eps ^ (3 * i))⁻¹)
        = 3 * ((eps ^ (3 * i))⁻¹ * (eps ^ (3 * i))⁻¹) := by ring
      _ = 3 * (eps ^ (6 * i))⁻¹ := by rw [heq]
      _ ≤ 3 * (eps ^ (8 * i))⁻¹ :=
          mul_le_mul_of_nonneg_left hle (by norm_num)
  exact le_trans h2 (mul_le_mul_of_nonneg_right hsqle hE0)

lemma uFac_gt_second_bound (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1 / 2)
    (r i : ℕ) (hri : r < i) (u : ℝ) (hu : |u| ≤ 1 / 4) :
    |deriv (deriv (uFac eps r i)) u| ≤
      10 * (eps ^ (12 * i))⁻¹ * Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹) := by
  set E : ℝ := Real.exp (-(1 / 8 : ℝ) * (eps ^ 4)⁻¹)
  have hE0 : 0 ≤ E := le_of_lt (Real.exp_pos _)
  have hfac_le : |uFac eps r i u| ≤ E := by
    have hpos : 0 ≤ uFac eps r i u := le_of_lt (by rw [uFac_def]; exact Real.exp_pos _)
    rw [abs_of_nonneg hpos]
    exact uFac_gt_bound eps heps heps1 r i hri u hu
  have hratio := uFac_gt_ratio_abs eps heps heps1 r i hri u hu
  have hfactor := uFac_factor_bound eps heps heps1 r i
  have hfactor_sq : |(eps ^ (3 * r + 1) / eps ^ (3 * i)) ^ 2| ≤ (eps ^ (6 * i))⁻¹ := by
    rw [abs_of_nonneg (sq_nonneg _)]
    have hthis := pow_le_pow_left₀ (abs_nonneg _) hfactor 2
    rw [sq_abs] at hthis
    have hsq : ((eps ^ (3 * i))⁻¹) ^ 2 = (eps ^ (6 * i))⁻¹ := by
      rw [inv_pow]
      congr 1
      rw [pow_mul]
      ring_nf
    calc (eps ^ (3 * r + 1) / eps ^ (3 * i)) ^ 2
        ≤ ((eps ^ (3 * i))⁻¹) ^ 2 := hthis
      _ = (eps ^ (6 * i))⁻¹ := hsq
  have hratio_sq : |((eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * i + 1)) /
      eps ^ (3 * i)) ^ 2| ≤ 9 * (eps ^ (6 * i))⁻¹ := by
    rw [abs_of_nonneg (sq_nonneg _)]
    have hthis := pow_le_pow_left₀ (abs_nonneg _) hratio 2
    rw [sq_abs] at hthis
    have hsqcalc : (3 * (eps ^ (3 * i))⁻¹) ^ 2 = 9 * (eps ^ (6 * i))⁻¹ := by
      have h1' : (eps ^ (3 * i))⁻¹ * (eps ^ (3 * i))⁻¹ = (eps ^ (6 * i))⁻¹ := by
        have h := inv_pair_eq (eps ^ (3 * i))
        rw [h]
        congr 1
        rw [pow_mul]
        ring_nf
      nlinarith
    calc ((eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * i + 1)) /
          eps ^ (3 * i)) ^ 2
        ≤ (3 * (eps ^ (3 * i))⁻¹) ^ 2 := hthis
      _ = 9 * (eps ^ (6 * i))⁻¹ := hsqcalc
  have hinner_abs : |((eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * i + 1)) /
      eps ^ (3 * i)) ^ 2 - 1| ≤ 10 * (eps ^ (6 * i))⁻¹ := by
    have h1 : 1 ≤ (eps ^ (6 * i))⁻¹ := by
      have : eps ^ (6 * i) ≤ 1 := pow_le_one₀ (le_of_lt heps) (by linarith)
      exact (one_le_inv₀ (pow_pos heps _)).2 this
    have htri : |((eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * i + 1)) /
        eps ^ (3 * i)) ^ 2 - 1| ≤
        |((eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * i + 1)) /
          eps ^ (3 * i)) ^ 2| + 1 := by
      have := abs_sub (((eps ^ (3 * r + 1) * (1 + u) - eps ^ (3 * i + 1)) /
        eps ^ (3 * i)) ^ 2) 1; simpa using this
    linarith
  have hsec := congr_fun (uFac_second_deriv_eq eps heps r i) u
  rw [hsec, abs_mul, abs_mul]
  have h1 := mul_le_mul hfactor_sq hinner_abs (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul h1 hfac_le (abs_nonneg _) (by positivity)
  have hsqle : (eps ^ (6 * i))⁻¹ * (10 * (eps ^ (6 * i))⁻¹) ≤
      10 * (eps ^ (12 * i))⁻¹ := by
    have h1' : (eps ^ (6 * i))⁻¹ * (eps ^ (6 * i))⁻¹ = (eps ^ (12 * i))⁻¹ := by
      have h := inv_pair_eq (eps ^ (6 * i))
      rw [h]
      congr 1
      rw [pow_mul]
      ring_nf
    rw [show (eps ^ (6 * i))⁻¹ * (10 * (eps ^ (6 * i))⁻¹) =
        10 * ((eps ^ (6 * i))⁻¹ * (eps ^ (6 * i))⁻¹) by ring, h1']
  exact le_trans h2 (mul_le_mul_of_nonneg_right hsqle hE0)

lemma eventually_poly_inv_exp_lt {k : ℕ} {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      (eps ^ (4 * k))⁻¹ * Real.exp (-c * (eps ^ 4)⁻¹) < δ := by
  have hbase : Tendsto (fun eps : ℝ => (eps ^ 4)⁻¹) (𝓝[>] (0 : ℝ)) atTop := by
    have h := (Filter.tendsto_pow_atTop (α := ℝ) (by norm_num : 4 ≠ 0)).comp
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
    have hfun : (fun x : ℝ => x ^ 4) ∘ (fun eps : ℝ => eps⁻¹) =
        fun eps : ℝ => (eps ^ 4)⁻¹ := by
      funext eps
      rw [Function.comp_apply, ← inv_pow]
    rw [hfun] at h
    exact h
  have hlim0 : Tendsto (fun u : ℝ => u ^ k * Real.exp (-u)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have hu : Tendsto (fun t : ℝ => c * t) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc tendsto_id
  have hcomp := hlim0.comp hu
  have hlim2 : Tendsto (fun t : ℝ => t ^ k * Real.exp (-c * t)) atTop (𝓝 0) := by
    have hmul := hcomp.const_mul ((c⁻¹) ^ k)
    have hmul' : Tendsto (fun t : ℝ => (c⁻¹) ^ k * ((c * t) ^ k * Real.exp (-(c * t))))
        atTop (𝓝 0) := by
      have hzero : (c⁻¹) ^ k * (0 : ℝ) = 0 := mul_zero _
      simpa [hzero] using hmul
    have heq : (fun t : ℝ => (c⁻¹) ^ k * ((c * t) ^ k * Real.exp (-(c * t)))) =
        fun t : ℝ => t ^ k * Real.exp (-c * t) := by
      funext t
      have hcne : c ≠ 0 := hc.ne'
      rw [mul_pow, inv_pow]
      have hck : c ^ k ≠ 0 := pow_ne_zero k hcne
      field_simp [hck]
    rwa [heq] at hmul'
  have hbasecomp := hlim2.comp hbase
  change Tendsto (fun eps : ℝ => ((eps ^ 4)⁻¹) ^ k * Real.exp (-c * (eps ^ 4)⁻¹))
    (𝓝[>] (0 : ℝ)) (𝓝 0) at hbasecomp
  have hrewrite : (fun eps : ℝ => (((eps ^ 4)⁻¹) ^ k) * Real.exp (-c * (eps ^ 4)⁻¹)) =
      fun eps : ℝ => (eps ^ (4 * k))⁻¹ * Real.exp (-c * (eps ^ 4)⁻¹) := by
    funext eps
    have hpow : ((eps ^ 4)⁻¹) ^ k = (eps ^ (4 * k))⁻¹ := by
      rw [inv_pow]
      congr 1
      rw [pow_mul]
    rw [hpow]
  rw [hrewrite] at hbasecomp
  exact hbasecomp.eventually (Iio_mem_nhds hδ)

end GmmUniversal
