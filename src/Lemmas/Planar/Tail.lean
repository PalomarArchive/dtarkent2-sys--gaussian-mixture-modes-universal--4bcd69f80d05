module

public import Lemmas.Planar.Defs

@[expose] public section

set_option autoImplicit false

namespace GmmUniversal

private lemma exp_neg_le_inv_psum {x S : ℝ} (hx : 0 ≤ x) {n : ℕ}
    (hS : S ≤ ∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ)) (hSpos : 0 < S) :
    Real.exp (-x) ≤ S⁻¹ := by
  have hexp : S ≤ Real.exp x := le_trans hS (Real.sum_le_exp_of_nonneg hx n)
  rw [Real.exp_neg]
  exact inv_anti₀ hSpos hexp

private lemma exp_neg_242_25_le_inv : Real.exp (-(242 / 25 : ℝ)) ≤ (15488 : ℝ)⁻¹ := by
  exact exp_neg_le_inv_psum (x := 242 / 25) (S := 15488) (n := 17) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)

private lemma sq_gf_le_of_sq_le {x y : ℝ} (hx2 : 2 ≤ x ^ 2) (hxy : x ^ 2 ≤ y ^ 2) :
    y ^ 2 * Real.exp (-(y ^ 2) / 2) ≤ x ^ 2 * Real.exp (-(x ^ 2) / 2) := by
  have hdiff : 0 ≤ y ^ 2 - x ^ 2 := by linarith
  have hkey : y ^ 2 ≤ x ^ 2 * (1 + (y ^ 2 - x ^ 2) / 2) := by
    have hfac : 0 ≤ (x ^ 2 - 2) * (y ^ 2 - x ^ 2) / 2 := by
      have : 0 ≤ x ^ 2 - 2 := by linarith
      positivity
    have hrel : x ^ 2 * (1 + (y ^ 2 - x ^ 2) / 2) - y ^ 2 =
        (x ^ 2 - 2) * (y ^ 2 - x ^ 2) / 2 := by ring
    linarith
  have hpos : 0 ≤ Real.exp (-(y ^ 2) / 2) := (Real.exp_pos _).le
  have hexp := Real.add_one_le_exp ((y ^ 2 - x ^ 2) / 2)
  have hstep : (1 + (y ^ 2 - x ^ 2) / 2) * Real.exp (-(y ^ 2) / 2) ≤
      Real.exp (-(x ^ 2) / 2) := by
    calc (1 + (y ^ 2 - x ^ 2) / 2) * Real.exp (-(y ^ 2) / 2)
        ≤ Real.exp ((y ^ 2 - x ^ 2) / 2) * Real.exp (-(y ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos
      _ = Real.exp (-(x ^ 2) / 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
  calc y ^ 2 * Real.exp (-(y ^ 2) / 2)
      ≤ x ^ 2 * (1 + (y ^ 2 - x ^ 2) / 2) * Real.exp (-(y ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right hkey hpos
    _ = x ^ 2 * ((1 + (y ^ 2 - x ^ 2) / 2) * Real.exp (-(y ^ 2) / 2)) := by ring
    _ ≤ x ^ 2 * Real.exp (-(x ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hstep (sq_nonneg x)

private lemma nat_sq_le_four_pow (n : ℕ) : n ^ 2 ≤ 4 ^ n := by
  have h := Nat.two_mul_sq_add_one_le_two_pow_two_mul n
  have h2 : (4 : ℕ) ^ n = 2 ^ (2 * n) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, pow_mul]
  rw [h2]
  omega

private lemma exp_neg_242_25_mul_sq_le {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (-(242 / 25 : ℝ) * ((n : ℝ) ^ 2)) ≤ (1 / 15000 : ℝ) ^ n := by
  set q : ℝ := Real.exp (-(242 / 25 : ℝ)) with hqdef
  have hq_le : q ≤ 1 / 15000 := by
    have h1 := exp_neg_242_25_le_inv
    have h2 : (15488 : ℝ)⁻¹ ≤ (1 / 15000 : ℝ) := by norm_num
    linarith
  have hq0 : 0 ≤ q := by rw [hqdef]; exact (Real.exp_pos _).le
  have hq1 : q ≤ 1 := by
    rw [hqdef]
    have := Real.exp_le_exp.mpr (show -(242 / 25 : ℝ) ≤ 0 by norm_num)
    simpa using this
  have hre : Real.exp (-(242 / 25 : ℝ) * ((n : ℝ) ^ 2)) = q ^ (n * n) := by
    have hcast : ((n * n : ℕ) : ℝ) = (n : ℝ) ^ 2 := by push_cast; ring
    have harg : -(242 / 25 : ℝ) * ((n : ℝ) ^ 2) =
        ((n * n : ℕ) : ℝ) * (-(242 / 25 : ℝ)) := by
      rw [hcast]; ring
    rw [harg, Real.exp_nat_mul, hqdef]
  rw [hre]
  have hn_le : n ≤ n * n := by
    have h1 : 1 ≤ n := le_trans (by norm_num) hn
    have h := Nat.mul_le_mul_left n h1
    simpa using h
  have hle1 : q ^ (n * n) ≤ q ^ n :=
    pow_le_pow_of_le_one hq0 hq1 hn_le
  have hle2 : q ^ n ≤ (1 / 15000 : ℝ) ^ n := pow_le_pow_left₀ hq0 hq_le n
  linarith

private lemma reduced_bound_one :
    (484 / 25 : ℝ) * (1 : ℝ) ^ 2 * Real.exp (-(242 / 25 : ℝ) * (1 : ℝ) ^ 2) ≤
      (1 / 800 : ℝ) ^ 1 := by
  have h1 := exp_neg_242_25_le_inv
  have hmul : (484 / 25 : ℝ) * Real.exp (-(242 / 25 : ℝ)) ≤
      (484 / 25 : ℝ) * (15488 : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_left h1 (by norm_num)
  have harg : -(242 / 25 : ℝ) * (1 : ℝ) ^ 2 = -(242 / 25 : ℝ) := by norm_num
  rw [harg]
  norm_num
  have heq : (484 / 25 : ℝ) * (15488 : ℝ)⁻¹ = 1 / 800 := by norm_num
  linarith [hmul, heq]

private lemma reduced_bound_ge2 {n : ℕ} (hn : 2 ≤ n) :
    (484 / 25 : ℝ) * (n : ℝ) ^ 2 * Real.exp (-(242 / 25 : ℝ) * (n : ℝ) ^ 2) ≤
      (1 / 800 : ℝ) ^ n := by
  have hexp := exp_neg_242_25_mul_sq_le hn
  have hnsq : (n : ℝ) ^ 2 ≤ (4 : ℝ) ^ n := by
    have hnat := nat_sq_le_four_pow n
    have hnatR : ((n ^ 2 : ℕ) : ℝ) ≤ ((4 ^ n : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa using hnatR
  have hstep1 : (484 / 25 : ℝ) * (n : ℝ) ^ 2 * Real.exp (-(242 / 25 : ℝ) * (n : ℝ) ^ 2)
      ≤ (484 / 25 : ℝ) * (4 : ℝ) ^ n * (1 / 15000 : ℝ) ^ n := by
    have hcoef : 0 ≤ (484 / 25 : ℝ) * (n : ℝ) ^ 2 := by positivity
    have ha := mul_le_mul_of_nonneg_left hexp hcoef
    have hb : (484 / 25 : ℝ) * (n : ℝ) ^ 2 ≤ (484 / 25 : ℝ) * (4 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left hnsq (by norm_num)
    have hc := mul_le_mul_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ (1 / 15000 : ℝ) ^ n)
    calc (484 / 25 : ℝ) * (n : ℝ) ^ 2 * Real.exp (-(242 / 25 : ℝ) * (n : ℝ) ^ 2)
        ≤ (484 / 25 : ℝ) * (n : ℝ) ^ 2 * (1 / 15000 : ℝ) ^ n := ha
      _ ≤ (484 / 25 : ℝ) * (4 : ℝ) ^ n * (1 / 15000 : ℝ) ^ n := hc
  have hbase : (4 : ℝ) * (1 / 15000 : ℝ) = (16 / 75 : ℝ) * (1 / 800 : ℝ) := by norm_num
  have hrw : (484 / 25 : ℝ) * (4 : ℝ) ^ n * (1 / 15000 : ℝ) ^ n =
      (484 / 25 : ℝ) * (16 / 75 : ℝ) ^ n * (1 / 800 : ℝ) ^ n := by
    calc (484 / 25 : ℝ) * (4 : ℝ) ^ n * (1 / 15000 : ℝ) ^ n
        = (484 / 25 : ℝ) * ((4 : ℝ) * (1 / 15000 : ℝ)) ^ n := by rw [mul_pow]; ring
      _ = (484 / 25 : ℝ) * ((16 / 75 : ℝ) * (1 / 800 : ℝ)) ^ n := by rw [hbase]
      _ = (484 / 25 : ℝ) * (16 / 75 : ℝ) ^ n * (1 / 800 : ℝ) ^ n := by rw [mul_pow]; ring
  have hpow : (16 / 75 : ℝ) ^ n ≤ (16 / 75 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have hcoef_le : (484 / 25 : ℝ) * (16 / 75 : ℝ) ^ n ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 484 / 25)
    have h2 : (484 / 25 : ℝ) * (16 / 75 : ℝ) ^ 2 ≤ 1 := by norm_num
    linarith
  have hfinal : (484 / 25 : ℝ) * (16 / 75 : ℝ) ^ n * (1 / 800 : ℝ) ^ n ≤
      (1 / 800 : ℝ) ^ n := by
    have hp : 0 ≤ (1 / 800 : ℝ) ^ n := by positivity
    have := mul_le_mul_of_nonneg_right hcoef_le hp
    simpa using this
  calc (484 / 25 : ℝ) * (n : ℝ) ^ 2 * Real.exp (-(242 / 25 : ℝ) * (n : ℝ) ^ 2)
      ≤ (484 / 25 : ℝ) * (4 : ℝ) ^ n * (1 / 15000 : ℝ) ^ n := hstep1
    _ = (484 / 25 : ℝ) * (16 / 75 : ℝ) ^ n * (1 / 800 : ℝ) ^ n := hrw
    _ ≤ (1 / 800 : ℝ) ^ n := hfinal

private lemma tail_term_bound {n : ℕ} (hn : 1 ≤ n) :
    (D0 * (n : ℝ)) ^ 2 * Real.exp (-((D0 * (n : ℝ)) ^ 2) / 2) ≤ (1 / 800 : ℝ) ^ n := by
  have hcoef : (D0 * (n : ℝ)) ^ 2 = (484 / 25 : ℝ) * (n : ℝ) ^ 2 := by
    unfold D0; ring
  have harg : -((D0 * (n : ℝ)) ^ 2) / 2 = -(242 / 25 : ℝ) * (n : ℝ) ^ 2 := by
    unfold D0; ring
  rw [harg, hcoef]
  by_cases h1 : n = 1
  · subst n
    simpa using reduced_bound_one
  · have h2 : 2 ≤ n := by omega
    exact reduced_bound_ge2 h2

private lemma s_sq_gf_bound (n : ℕ) (hn : 1 ≤ n) (s : ℝ)
    (hs : (D0 * n : ℝ) ≤ |s|) :
    s ^ 2 * gf s ≤ (1 / 800 : ℝ) ^ n := by
  have hx2 : 2 ≤ (D0 * (n : ℝ)) ^ 2 := by
    have hcoef : (D0 * (n : ℝ)) ^ 2 = (484 / 25 : ℝ) * (n : ℝ) ^ 2 := by
      unfold D0; ring
    rw [hcoef]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hn1) (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)]
    nlinarith
  have hxy : (D0 * (n : ℝ)) ^ 2 ≤ s ^ 2 := by
    have hD0n_nonneg : 0 ≤ D0 * (n : ℝ) := by unfold D0; positivity
    have h1 := pow_le_pow_left₀ hD0n_nonneg hs 2
    rwa [sq_abs] at h1
  have hmono := sq_gf_le_of_sq_le hx2 hxy
  have hgf : gf s = Real.exp (-(s ^ 2) / 2) := rfl
  rw [hgf]
  exact le_trans hmono (tail_term_bound hn)

theorem planar_tail_bound :
    D0 ^ 2 * Real.exp (-(D0 ^ 2) / 2) ≤ 1 / 800 ∧
    (∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, (D0 * n : ℝ) ≤ |s| → s ^ 2 * gf s ≤ (1 / 800 : ℝ) ^ n) := by
  constructor
  · have h1 := exp_neg_242_25_le_inv
    have hcoef : D0 ^ 2 = (484 / 25 : ℝ) := by unfold D0; norm_num
    have harg : -(D0 ^ 2) / 2 = -(242 / 25 : ℝ) := by rw [hcoef]; norm_num
    rw [harg, hcoef]
    have hmul := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 484 / 25)
    have heq : (484 / 25 : ℝ) * (15488 : ℝ)⁻¹ = 1 / 800 := by norm_num
    calc (484 / 25 : ℝ) * Real.exp (-(242 / 25 : ℝ))
        ≤ (484 / 25 : ℝ) * (15488 : ℝ)⁻¹ := hmul
      _ = 1 / 800 := heq
  · intro n hn s hs
    exact s_sq_gf_bound n hn s hs

end GmmUniversal
