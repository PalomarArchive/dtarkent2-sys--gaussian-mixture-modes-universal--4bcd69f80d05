module

public import Lemmas.Planar.Defs
public import Lemmas.Planar.RidgeDefs
public import Lemmas.Planar.List
public import Lemmas.Planar.RidgeDeriv
public import Lemmas.Planar.FanConv
public import Lemmas.Planar.CrossAux
public import Lemmas.Pang.Persist
public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
open Filter
open scoped Topology

namespace GmmUniversal

lemma fan_dot2_add_right (u v w : Vec 2) : dot2 u (v + w) = dot2 u v + dot2 u w := by
  simp [dot2, mul_add, Finset.sum_add_distrib]

lemma fan_dot2_smul_right (u : Vec 2) (a : ℝ) (v : Vec 2) :
    dot2 u (a • v) = a * dot2 u v := by
  simp [dot2]
  ring

lemma fan_dot2_symm (u v : Vec 2) : dot2 u v = dot2 v u := by
  simp [dot2, mul_comm]

lemma fan_dot2_dirn_dirt (c : Fin 3) : dot2 (dirn c) (dirt c) = 0 := by
  rw [fan_dot2_symm]
  exact dirt_dot_dirn c

lemma fan_dot2_recon_dirn (c : Fin 3) (w z : ℝ) :
    dot2 (dirn c) (w • dirn c + z • dirt c) = w := by
  rw [fan_dot2_add_right, fan_dot2_smul_right, fan_dot2_smul_right, dirn_norm,
    fan_dot2_dirn_dirt]
  ring

lemma fan_dot2_recon_dirt (c : Fin 3) (w z : ℝ) :
    dot2 (dirt c) (w • dirn c + z • dirt c) = z := by
  rw [fan_dot2_add_right, fan_dot2_smul_right, fan_dot2_smul_right, dirt_dot_dirn,
    dirt_norm]
  ring

lemma fan_frame_recon (c : Fin 3) (x : Vec 2) :
    dot2 (dirn c) x • dirn c + dot2 (dirt c) x • dirt c = x := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  funext i
  fin_cases c <;> fin_cases i <;> simp [dot2, dirn, dirt]
  all_goals
    ring_nf
    rw [h3]
    ring

lemma fan_pref_mono {k K : ℕ} (h : k ≤ K) : pref k ⊆ pref K := by
  induction K, h using Nat.le_induction with
  | base => exact subset_rfl
  | succ K hk ih => exact subset_trans ih (pref_subset K)

lemma fanAlpha_lt (K : ℕ) (hK : 1 ≤ K) (c : Fin 3) (i j : ℤ)
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hij : i < j) :
    fanAlpha K c i < fanAlpha K c j := by
  have hB : 1 < 20 * (K : ℝ) := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hi' : (iv K c).1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hj' : (iv K c).1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hnat : (i - (iv K c).1).toNat < (j - (iv K c).1).toNat := by
    have h1 : ((i - (iv K c).1).toNat : ℤ) = i - (iv K c).1 :=
      Int.toNat_of_nonneg (by omega)
    have h2 : ((j - (iv K c).1).toNat : ℤ) = j - (iv K c).1 :=
      Int.toNat_of_nonneg (by omega)
    omega
  exact pow_lt_pow_right₀ hB hnat

lemma fan_ivStep_diff_le (k : ℕ) (c : Fin 3) :
    (ivStep k (iv k) c).2 - (ivStep k (iv k) c).1 ≤
      (iv k c).2 - (iv k c).1 + 1 := by
  unfold ivStep
  split_ifs with hcond
  · by_cases hc : c = (⟨k % 3, Nat.mod_lt k (by decide)⟩ : Fin 3)
    · subst hc
      simp [Function.update]
    · simp [Function.update, hc]
  · by_cases hc : c = (⟨k % 3, Nat.mod_lt k (by decide)⟩ : Fin 3)
    · subst hc
      simp [Function.update]
      omega
    · simp [Function.update, hc]

lemma fan_iv_diff_le (k : ℕ) (c : Fin 3) :
    (iv k c).2 - (iv k c).1 ≤ (k : ℤ) := by
  induction k with
  | zero => fin_cases c <;> simp [iv]
  | succ k ih =>
    have hstep := fan_ivStep_diff_le k c
    have hiv : iv (k + 1) = ivStep k (iv k) := rfl
    rw [hiv]
    push_cast
    omega

lemma fanAlpha_pos (K : ℕ) (hK : 1 ≤ K) (c : Fin 3) (i : ℤ) : 0 < fanAlpha K c i := by
  unfold fanAlpha
  have hK0 : (0 : ℝ) < 20 * (K : ℝ) := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  positivity

lemma fanAlpha_mul_pow (K : ℕ) (c : Fin 3) {x y : ℤ}
    (hx : x ∈ ivs K c) (hy : y ∈ ivs K c) (hxy : x < y) :
    fanAlpha K c y = fanAlpha K c x * (20 * (K : ℝ)) ^ ((y - x).toNat) := by
  simp only [ivs, Finset.mem_Icc] at hx hy
  unfold fanAlpha
  have h1 : (y - (iv K c).1).toNat = (x - (iv K c).1).toNat + (y - x).toNat := by
    have hx' : (((x - (iv K c).1).toNat : ℤ)) = x - (iv K c).1 :=
      Int.toNat_of_nonneg (by omega)
    have hy' : (((y - (iv K c).1).toNat : ℤ)) = y - (iv K c).1 :=
      Int.toNat_of_nonneg (by omega)
    have hd' : (((y - x).toNat : ℤ)) = y - x :=
      Int.toNat_of_nonneg (by omega)
    have hcast : ((y - (iv K c).1).toNat : ℤ) =
        (((x - (iv K c).1).toNat + (y - x).toNat : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast hcast
  rw [h1, pow_add]

lemma fan_pow_sub_one_ge (B : ℝ) (hB : 1 ≤ B) (m : ℕ) :
    (m : ℝ) * (B - 1) ≤ B ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hBm : 1 ≤ B ^ m := one_le_pow₀ hB
    have hm0 : (0 : ℝ) ≤ (m : ℝ) * (B - 1) := by
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    have hprod : (m : ℝ) * (B - 1) ≤ B * ((m : ℝ) * (B - 1)) := by nlinarith
    have hmul : B * ((m : ℝ) * (B - 1)) ≤ B * (B ^ m - 1) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    have hrec : B ^ (m + 1) - 1 = B * (B ^ m - 1) + (B - 1) := by ring
    push_cast
    rw [hrec]
    linarith

lemma fan_cast_toNat_le {K : ℕ} {c : Fin 3} {i j : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hij : i < j) :
    ((j - i).toNat) ≤ K := by
  have hi' : (iv K c).1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hj' : j ≤ (iv K c).2 := (Finset.mem_Icc.mp hj).2
  have hle : (j - i) ≤ (iv K c).2 - (iv K c).1 := by omega
  have hnat : (((j - i).toNat : ℤ)) = j - i := Int.toNat_of_nonneg (by omega)
  have hK := fan_iv_diff_le K c
  omega

noncomputable def fanBeta (K : ℕ) (c : Fin 3) (i j l : ℤ) : ℝ :=
  (fanAlpha K c l - fanAlpha K c i) / (fanAlpha K c j - fanAlpha K c i)

lemma fanBeta_left {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j l : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hl : l ∈ ivs K c)
    (hij : i < j) (hli : l < i) :
    |fanBeta K c i j l| ≤ 1 / (20 * (K : ℝ) - 1) ∧
      ((j - i).toNat : ℝ) * |fanBeta K c i j l| ≤ 1 / (20 * (K : ℝ) - 1) := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hBgt : (1 : ℝ) < 20 * (K : ℝ) := by linarith
  have hB : (1 : ℝ) ≤ 20 * (K : ℝ) := le_of_lt hBgt
  have hBpos : (0 : ℝ) < 20 * (K : ℝ) := by linarith
  have hαl : 0 < fanAlpha K c l := fanAlpha_pos K hK c l
  have hαi : 0 < fanAlpha K c i := fanAlpha_pos K hK c i
  have h1 : fanAlpha K c i = fanAlpha K c l * (20 * (K : ℝ)) ^ ((i - l).toNat) :=
    fanAlpha_mul_pow K c hl hi hli
  have h2 : fanAlpha K c j = fanAlpha K c i * (20 * (K : ℝ)) ^ ((j - i).toNat) :=
    fanAlpha_mul_pow K c hi hj hij
  have hmpos : 0 < (j - i).toNat := by
    have hc : (((j - i).toNat : ℤ)) = j - i := Int.toNat_of_nonneg (by omega)
    omega
  have hmRpos : (0 : ℝ) < ((j - i).toNat : ℝ) := by exact_mod_cast hmpos
  have hBd : 0 < (20 * (K : ℝ)) ^ ((i - l).toNat) := pow_pos hBpos _
  have hBm : 0 < (20 * (K : ℝ)) ^ ((j - i).toNat) := pow_pos hBpos _
  have hBm1 : 0 < (20 * (K : ℝ)) ^ ((j - i).toNat) - 1 := by
    have hge := fan_pow_sub_one_ge (20 * (K : ℝ)) hB (j - i).toNat
    have hmul : 0 < ((j - i).toNat : ℝ) * (20 * (K : ℝ) - 1) :=
      mul_pos hmRpos (by linarith)
    linarith
  have hbeta : fanBeta K c i j l =
      (1 - (20 * (K : ℝ)) ^ ((i - l).toNat)) /
        ((20 * (K : ℝ)) ^ ((i - l).toNat) * ((20 * (K : ℝ)) ^ ((j - i).toNat) - 1)) := by
    unfold fanBeta
    rw [h2, h1]
    have hden : fanAlpha K c l * (20 * (K : ℝ)) ^ ((i - l).toNat) *
          (20 * (K : ℝ)) ^ ((j - i).toNat) -
        fanAlpha K c l * (20 * (K : ℝ)) ^ ((i - l).toNat) =
        fanAlpha K c l * (20 * (K : ℝ)) ^ ((i - l).toNat) *
          ((20 * (K : ℝ)) ^ ((j - i).toNat) - 1) := by ring
    rw [hden]
    have hnz : fanAlpha K c l * (20 * (K : ℝ)) ^ ((i - l).toNat) *
        ((20 * (K : ℝ)) ^ ((j - i).toNat) - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (ne_of_gt hαl) (ne_of_gt hBd)) (ne_of_gt hBm1)
    field_simp [hnz, ne_of_gt hBm1, ne_of_gt hBd]
  have hBd1 : 1 ≤ (20 * (K : ℝ)) ^ ((i - l).toNat) := one_le_pow₀ hB
  have hBm_ge : 20 * (K : ℝ) ≤ (20 * (K : ℝ)) ^ ((j - i).toNat) := by
    have hsub : (j - i).toNat = ((j - i).toNat - 1) + 1 :=
      (Nat.sub_add_cancel (show 1 ≤ (j - i).toNat by omega)).symm
    rw [hsub, pow_succ]
    have hge1 : 1 ≤ (20 * (K : ℝ)) ^ ((j - i).toNat - 1) := one_le_pow₀ hB
    nlinarith
  have habs : |fanBeta K c i j l| =
      ((20 * (K : ℝ)) ^ ((i - l).toNat) - 1) /
        ((20 * (K : ℝ)) ^ ((i - l).toNat) * ((20 * (K : ℝ)) ^ ((j - i).toNat) - 1)) := by
    rw [hbeta]
    have hnum : 1 - (20 * (K : ℝ)) ^ ((i - l).toNat) ≤ 0 := by linarith
    rw [abs_div, abs_mul, abs_of_pos hBd, abs_of_pos hBm1, abs_of_nonpos hnum]
    ring
  have hle1 : ((20 * (K : ℝ)) ^ ((i - l).toNat) - 1) /
        ((20 * (K : ℝ)) ^ ((i - l).toNat) * ((20 * (K : ℝ)) ^ ((j - i).toNat) - 1)) ≤
      1 / ((20 * (K : ℝ)) ^ ((j - i).toNat) - 1) := by
    rw [div_le_div_iff₀ (by positivity) hBm1]
    nlinarith [hBd1]
  have hle2 : 1 / ((20 * (K : ℝ)) ^ ((j - i).toNat) - 1) ≤ 1 / (20 * (K : ℝ) - 1) := by
    apply one_div_le_one_div_of_le (by linarith)
    linarith [hBm_ge]
  refine ⟨?_, ?_⟩
  · rw [habs]
    exact le_trans hle1 hle2
  · rw [habs]
    have h3 : ((j - i).toNat : ℝ) *
        (((20 * (K : ℝ)) ^ ((i - l).toNat) - 1) /
          ((20 * (K : ℝ)) ^ ((i - l).toNat) * ((20 * (K : ℝ)) ^ ((j - i).toNat) - 1))) ≤
        ((j - i).toNat : ℝ) * (1 / ((20 * (K : ℝ)) ^ ((j - i).toNat) - 1)) :=
      mul_le_mul_of_nonneg_left hle1 (le_of_lt hmRpos)
    have h4 : ((j - i).toNat : ℝ) * (1 / ((20 * (K : ℝ)) ^ ((j - i).toNat) - 1)) ≤
        1 / (20 * (K : ℝ) - 1) := by
      rw [mul_one_div, div_le_div_iff₀ hBm1 (by linarith)]
      have hge := fan_pow_sub_one_ge (20 * (K : ℝ)) hB (j - i).toNat
      nlinarith
    exact le_trans h3 h4

lemma fanBeta_mid {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j l : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hl : l ∈ ivs K c)
    (hij : i < j) (hil : i < l) (hlj : l < j) :
    0 ≤ fanBeta K c i j l ∧ fanBeta K c i j l ≤ 1 ∧
      ((j - i).toNat : ℝ) * fanBeta K c i j l ≤ 1 / 10 := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hBgt : (1 : ℝ) < 20 * (K : ℝ) := by linarith
  have hB : (1 : ℝ) ≤ 20 * (K : ℝ) := le_of_lt hBgt
  have hBpos : (0 : ℝ) < 20 * (K : ℝ) := by linarith
  have hltij := fanAlpha_lt K hK c i j hi hj hij
  have hltil := fanAlpha_lt K hK c i l hi hl hil
  have hltlj := fanAlpha_lt K hK c l j hl hj hlj
  have hden : 0 < fanAlpha K c j - fanAlpha K c i := by linarith
  have hnn : 0 ≤ fanBeta K c i j l := by
    unfold fanBeta
    have hnum : 0 ≤ fanAlpha K c l - fanAlpha K c i := by linarith
    exact div_nonneg hnum (le_of_lt hden)
  have hle1 : fanBeta K c i j l ≤ 1 := by
    unfold fanBeta
    rw [div_le_one hden]
    linarith
  refine ⟨hnn, hle1, ?_⟩
  have hmpos : 0 < (j - i).toNat := by
    have hc : (((j - i).toNat : ℤ)) = j - i := Int.toNat_of_nonneg (by omega)
    omega
  have hmRpos : (0 : ℝ) < ((j - i).toNat : ℝ) := by exact_mod_cast hmpos
  have h1 : fanAlpha K c l = fanAlpha K c i * (20 * (K : ℝ)) ^ ((l - i).toNat) :=
    fanAlpha_mul_pow K c hi hl hil
  have h2 : fanAlpha K c j = fanAlpha K c i * (20 * (K : ℝ)) ^ ((j - i).toNat) :=
    fanAlpha_mul_pow K c hi hj hij
  have hαi : 0 < fanAlpha K c i := fanAlpha_pos K hK c i
  have hBm1 : 0 < (20 * (K : ℝ)) ^ ((j - i).toNat) - 1 := by
    have hge := fan_pow_sub_one_ge (20 * (K : ℝ)) hB (j - i).toNat
    have hmul : 0 < ((j - i).toNat : ℝ) * (20 * (K : ℝ) - 1) :=
      mul_pos hmRpos (by linarith)
    linarith
  have hbeta : fanBeta K c i j l =
      ((20 * (K : ℝ)) ^ ((l - i).toNat) - 1) /
        ((20 * (K : ℝ)) ^ ((j - i).toNat) - 1) := by
    unfold fanBeta
    rw [h2, h1]
    have hden2 : fanAlpha K c i * (20 * (K : ℝ)) ^ ((j - i).toNat) - fanAlpha K c i =
        fanAlpha K c i * ((20 * (K : ℝ)) ^ ((j - i).toNat) - 1) := by ring
    rw [hden2]
    have hnz : fanAlpha K c i * ((20 * (K : ℝ)) ^ ((j - i).toNat) - 1) ≠ 0 :=
      mul_ne_zero (ne_of_gt hαi) (ne_of_gt hBm1)
    field_simp [hnz, ne_of_gt hBm1]
  have ha_le : (l - i).toNat ≤ (j - i).toNat - 1 := by
    have hc1 : (((l - i).toNat : ℤ)) = l - i := Int.toNat_of_nonneg (by omega)
    have hc2 : (((j - i).toNat : ℤ)) = j - i := Int.toNat_of_nonneg (by omega)
    omega
  have hBa_le : (20 * (K : ℝ)) ^ ((l - i).toNat) ≤ (20 * (K : ℝ)) ^ ((j - i).toNat - 1) :=
    pow_le_pow_right₀ hB ha_le
  have hBm_ge : 2 ≤ (20 * (K : ℝ)) ^ ((j - i).toNat) := by
    have hsub : (j - i).toNat = ((j - i).toNat - 1) + 1 :=
      (Nat.sub_add_cancel (show 1 ≤ (j - i).toNat by omega)).symm
    rw [hsub, pow_succ]
    have hge1 : 1 ≤ (20 * (K : ℝ)) ^ ((j - i).toNat - 1) := one_le_pow₀ hB
    nlinarith
  have hbeta_le : fanBeta K c i j l ≤ 2 / (20 * (K : ℝ)) := by
    rw [hbeta]
    have hstep : ((20 * (K : ℝ)) ^ ((l - i).toNat) - 1) /
        ((20 * (K : ℝ)) ^ ((j - i).toNat) - 1) ≤
        (20 * (K : ℝ)) ^ ((j - i).toNat - 1) /
          ((20 * (K : ℝ)) ^ ((j - i).toNat) - 1) := by
      rw [div_le_div_iff₀ hBm1 hBm1]
      have h' : (20 * (K : ℝ)) ^ ((l - i).toNat) - 1 ≤
          (20 * (K : ℝ)) ^ ((j - i).toNat - 1) := by
        have h1' := one_le_pow₀ hB (n := (l - i).toNat)
        linarith
      nlinarith [hBm1, h']
    refine le_trans hstep ?_
    rw [div_le_div_iff₀ hBm1 hBpos]
    have hpow : (20 * (K : ℝ)) ^ ((j - i).toNat - 1) * (20 * (K : ℝ)) =
        (20 * (K : ℝ)) ^ ((j - i).toNat) := by
      have hsub : (j - i).toNat = ((j - i).toNat - 1) + 1 :=
        (Nat.sub_add_cancel (show 1 ≤ (j - i).toNat by omega)).symm
      rw [hsub]
      exact (pow_succ (20 * (K : ℝ)) ((j - i).toNat - 1)).symm
    rw [hpow]
    nlinarith [hBm_ge, hBm1]
  have hmK : ((j - i).toNat : ℝ) ≤ (K : ℝ) := by
    have := fan_cast_toNat_le (K := K) (c := c) hi hj hij
    exact_mod_cast this
  have hfinal : ((j - i).toNat : ℝ) * fanBeta K c i j l ≤
      ((j - i).toNat : ℝ) * (2 / (20 * (K : ℝ))) :=
    mul_le_mul_of_nonneg_left hbeta_le (le_of_lt hmRpos)
  have hval : ((j - i).toNat : ℝ) * (2 / (20 * (K : ℝ))) ≤ 1 / 10 := by
    have hKpos : 0 < (K : ℝ) := by linarith
    have hcoef : (0 : ℝ) ≤ 2 / (20 * (K : ℝ)) := by positivity
    have hstep : ((j - i).toNat : ℝ) * (2 / (20 * (K : ℝ))) ≤
        (K : ℝ) * (2 / (20 * (K : ℝ))) :=
      mul_le_mul_of_nonneg_right hmK hcoef
    have heq : (K : ℝ) * (2 / (20 * (K : ℝ))) = 1 / 10 := by
      have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
      field_simp [hKne] <;> ring
    linarith
  exact le_trans hfinal hval

lemma fanBeta_right {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j l : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hl : l ∈ ivs K c)
    (hij : i < j) (hjl : j < l) :
    0 < (l - j).toNat ∧
      (20 * (K : ℝ)) ^ ((l - j).toNat) ≤ fanBeta K c i j l ∧
      fanBeta K c i j l ≤ 2 * (20 * (K : ℝ)) ^ ((l - j).toNat) := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hBgt : (1 : ℝ) < 20 * (K : ℝ) := by linarith
  have hB : (1 : ℝ) ≤ 20 * (K : ℝ) := le_of_lt hBgt
  have hBpos : (0 : ℝ) < 20 * (K : ℝ) := by linarith
  have hltij := fanAlpha_lt K hK c i j hi hj hij
  have hltjl := fanAlpha_lt K hK c j l hj hl hjl
  have hαi : 0 < fanAlpha K c i := fanAlpha_pos K hK c i
  have hαj : 0 < fanAlpha K c j := fanAlpha_pos K hK c j
  have hden : 0 < fanAlpha K c j - fanAlpha K c i := by linarith
  have h2 : fanAlpha K c j = fanAlpha K c i * (20 * (K : ℝ)) ^ ((j - i).toNat) :=
    fanAlpha_mul_pow K c hi hj hij
  have hq : fanAlpha K c l = fanAlpha K c j * (20 * (K : ℝ)) ^ ((l - j).toNat) :=
    fanAlpha_mul_pow K c hj hl hjl
  have hqpos : 0 < (l - j).toNat := by
    have hc : (((l - j).toNat : ℤ)) = l - j := Int.toNat_of_nonneg (by omega)
    omega
  have hmpos : 0 < (j - i).toNat := by
    have hc : (((j - i).toNat : ℤ)) = j - i := Int.toNat_of_nonneg (by omega)
    omega
  have hBq1 : 1 ≤ (20 * (K : ℝ)) ^ ((l - j).toNat) := one_le_pow₀ hB
  have hBqpos : 0 < (20 * (K : ℝ)) ^ ((l - j).toNat) := pow_pos hBpos _
  refine ⟨hqpos, ?_, ?_⟩
  · unfold fanBeta
    rw [le_div_iff₀ hden]
    have hnum : (20 * (K : ℝ)) ^ ((l - j).toNat) * (fanAlpha K c j - fanAlpha K c i) ≤
        fanAlpha K c l - fanAlpha K c i := by
      rw [hq]
      have hstep : (20 * (K : ℝ)) ^ ((l - j).toNat) * fanAlpha K c i ≥ fanAlpha K c i := by
        nlinarith [hαi, hBq1]
      nlinarith [hstep]
    exact hnum
  · unfold fanBeta
    rw [div_le_iff₀ hden]
    have hBm_ge2 : 2 ≤ (20 * (K : ℝ)) ^ ((j - i).toNat) := by
      have hsub : (j - i).toNat = ((j - i).toNat - 1) + 1 :=
        (Nat.sub_add_cancel (show 1 ≤ (j - i).toNat by omega)).symm
      rw [hsub, pow_succ]
      have hge1 : 1 ≤ (20 * (K : ℝ)) ^ ((j - i).toNat - 1) := one_le_pow₀ hB
      nlinarith
    have hden_ge : fanAlpha K c j / 2 ≤ fanAlpha K c j - fanAlpha K c i := by
      have : 2 * fanAlpha K c i ≤ fanAlpha K c j := by
        rw [h2]
        have h2le : 2 ≤ (20 * (K : ℝ)) ^ ((j - i).toNat) := hBm_ge2
        nlinarith [hαi, h2le]
      linarith
    rw [hq]
    have hprod : (fanAlpha K c j * (20 * (K : ℝ)) ^ ((l - j).toNat) - fanAlpha K c i) ≤
        2 * (20 * (K : ℝ)) ^ ((l - j).toNat) * (fanAlpha K c j - fanAlpha K c i) := by
      have h1' : fanAlpha K c j * (20 * (K : ℝ)) ^ ((l - j).toNat) - fanAlpha K c i ≤
          fanAlpha K c j * (20 * (K : ℝ)) ^ ((l - j).toNat) := by linarith [hαi]
      have h2' : (20 * (K : ℝ)) ^ ((l - j).toNat) * (fanAlpha K c j / 2) ≤
          (20 * (K : ℝ)) ^ ((l - j).toNat) * (fanAlpha K c j - fanAlpha K c i) :=
        mul_le_mul_of_nonneg_left hden_ge (le_of_lt hBqpos)
      nlinarith [h1', h2', hBqpos, hαj]
    exact hprod

noncomputable def fanChart (K : ℕ) (δ : ℝ) (c : Fin 3) (i j : ℤ) (u v : ℝ) : Vec 2 :=
  let αi := fanAlpha K c i
  let αj := fanAlpha K c j
  let Di := Real.sqrt (1 + (δ * αi) ^ 2)
  let Dj := Real.sqrt (1 + (δ * αj) ^ 2)
  let z := ((ridgeOff c j - ridgeOff c i) + v * Dj - u * Di) / (δ * (αj - αi))
  let w := ridgeOff c i + u * Di - δ * αi * z
  w • dirn c + z • dirt c

lemma fanChart_res_i (K : ℕ) (δ : ℝ) (c : Fin 3) (i j : ℤ) (u v : ℝ)
    (hδ : δ ≠ 0) (hα : fanAlpha K c j - fanAlpha K c i ≠ 0) :
    fanRes K δ c i (fanChart K δ c i j u v) = u := by
  unfold fanChart fanRes
  rw [fan_dot2_recon_dirn, fan_dot2_recon_dirt]
  have hDi_pos : 0 < Real.sqrt (1 + (δ * fanAlpha K c i) ^ 2) := by positivity
  have hDi_ne : Real.sqrt (1 + (δ * fanAlpha K c i) ^ 2) ≠ 0 := ne_of_gt hDi_pos
  have hden : δ * (fanAlpha K c j - fanAlpha K c i) ≠ 0 := mul_ne_zero hδ hα
  field_simp [hDi_ne, hden]
  ring

lemma fanChart_res_j (K : ℕ) (δ : ℝ) (c : Fin 3) (i j : ℤ) (u v : ℝ)
    (hδ : δ ≠ 0) (hα : fanAlpha K c j - fanAlpha K c i ≠ 0) :
    fanRes K δ c j (fanChart K δ c i j u v) = v := by
  unfold fanChart fanRes
  rw [fan_dot2_recon_dirn, fan_dot2_recon_dirt]
  have hDj_pos : 0 < Real.sqrt (1 + (δ * fanAlpha K c j) ^ 2) := by positivity
  have hDj_ne : Real.sqrt (1 + (δ * fanAlpha K c j) ^ 2) ≠ 0 := ne_of_gt hDj_pos
  have hden : δ * (fanAlpha K c j - fanAlpha K c i) ≠ 0 := mul_ne_zero hδ hα
  field_simp [hDj_ne, hden]
  ring

lemma fan_ridgeOff_sub (c : Fin 3) (i l : ℤ) :
    ridgeOff c i - ridgeOff c l = L0 * (((i - l : ℤ)) : ℝ) := by
  unfold ridgeOff
  push_cast
  by_cases hc : c = 2 <;> simp [hc] <;> ring

lemma fanChart_res_same (K : ℕ) (δ : ℝ) (c : Fin 3) (i j l : ℤ) (u v : ℝ)
    (hδ : δ ≠ 0) (hα : fanAlpha K c j - fanAlpha K c i ≠ 0) :
    fanRes K δ c l (fanChart K δ c i j u v) =
      (L0 * (((i - l : ℤ)) : ℝ) + u * Real.sqrt (1 + (δ * fanAlpha K c i) ^ 2)
        + ((fanAlpha K c l - fanAlpha K c i) / (fanAlpha K c j - fanAlpha K c i)) *
          (L0 * (((j - i : ℤ)) : ℝ) + v * Real.sqrt (1 + (δ * fanAlpha K c j) ^ 2)
            - u * Real.sqrt (1 + (δ * fanAlpha K c i) ^ 2)))
      / Real.sqrt (1 + (δ * fanAlpha K c l) ^ 2) := by
  unfold fanChart fanRes
  rw [fan_dot2_recon_dirn, fan_dot2_recon_dirt]
  rw [show ridgeOff c j - ridgeOff c i = L0 * (((j - i : ℤ)) : ℝ) from fan_ridgeOff_sub c j i]
  have hoff : ridgeOff c i = ridgeOff c l + L0 * (((i - l : ℤ)) : ℝ) := by
    linarith [fan_ridgeOff_sub c i l]
  rw [hoff]
  have hDi : Real.sqrt (1 + (δ * fanAlpha K c i) ^ 2) ≠ 0 := by positivity
  have hDl : Real.sqrt (1 + (δ * fanAlpha K c l) ^ 2) ≠ 0 := by positivity
  have hden : δ * (fanAlpha K c j - fanAlpha K c i) ≠ 0 := mul_ne_zero hδ hα
  field_simp [hDi, hDl, hden]
  ring

noncomputable def fanLin2 (b c : ℝ) : Vec 2 →L[ℝ] ℝ :=
  b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
    c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1

lemma fanLin2_apply (b c : ℝ) (v : Vec 2) : fanLin2 b c v = b * v 0 + c * v 1 := by
  simp [fanLin2]

lemma gf_affine_hasFDerivAt (a : ℝ) (L : Vec 2 →L[ℝ] ℝ) (y : Vec 2) :
    HasFDerivAt (fun z : Vec 2 => gf (a + L z))
      ((-(a + L y) * gf (a + L y)) • L) y := by
  have hinner : HasFDerivAt (fun z : Vec 2 => a + L z) L y :=
    (L.hasFDerivAt).const_add a
  have hgf := (gf_hasDerivAt (a + L y)).hasFDerivAt
  have hcomp := hgf.comp y hinner
  have hder : (ContinuousLinearMap.toSpanSingleton ℝ (-(a + L y) * gf (a + L y))).comp L =
      (-(a + L y) * gf (a + L y)) • L := by
    ext v
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
    ring
  rw [← hder]
  exact hcomp

lemma gf_affine_fderiv_hasFDerivAt (a : ℝ) (L : Vec 2 →L[ℝ] ℝ) (y : Vec 2) :
    HasFDerivAt (fderiv ℝ (fun z : Vec 2 => gf (a + L z)))
      (((((a + L y) ^ 2 - 1) * gf (a + L y)) • L).smulRight L) y := by
  have hfun : fderiv ℝ (fun z : Vec 2 => gf (a + L z)) =
      fun z : Vec 2 => (-(a + L z) * gf (a + L z)) • L := by
    funext z
    exact (gf_affine_hasFDerivAt a L z).fderiv
  rw [hfun]
  have hinner : HasFDerivAt (fun z : Vec 2 => a + L z) L y :=
    (L.hasFDerivAt).const_add a
  have hd := (gf_mul_neg_hasDerivAt (a + L y)).hasFDerivAt.comp y hinner
  have h := hd.smul_const L
  have hder : (ContinuousLinearMap.toSpanSingleton ℝ (((a + L y) ^ 2 - 1) * gf (a + L y))).comp L =
      (((a + L y) ^ 2 - 1) * gf (a + L y)) • L := by
    ext v
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
    ring
  rw [hder] at h
  exact h

noncomputable def fanS (K : ℕ) (c : Fin 3) (i j l : ℤ) (u v : ℝ) : ℝ :=
  L0 * (((i - l : ℤ)) : ℝ) + u +
    fanBeta K c i j l * (L0 * (((j - i : ℤ)) : ℝ) + v - u)

lemma fan_abs_add_ge {a e : ℝ} (ha : 0 ≤ a) : a - |e| ≤ |a + e| := by
  have h := abs_add_le (a + e) (-e)
  have h1 : (a + e) + (-e) = a := by ring
  rw [h1, abs_neg, abs_of_nonneg ha] at h
  linarith

lemma fanS_left_abs_ge {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j l : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hl : l ∈ ivs K c)
    (hij : i < j) (hli : l < i) {u v : ℝ}
    (hu : |u| ≤ 1 / 10) (hv : |v| ≤ 1 / 10) :
    D0 * ((i - l : ℤ) : ℝ) ≤ |fanS K c i j l u v| := by
  unfold D0
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hL0def : L0 = (27 / 5 : ℝ) := rfl
  have hL0pos : (0 : ℝ) < 27 / 5 := by norm_num
  have hβpair := fanBeta_left (K := K) hK hi hj hl hij hli
  have h19 : (1 : ℝ) / (20 * (K : ℝ) - 1) ≤ 1 / 19 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hβ1 : |fanBeta K c i j l| ≤ 1 / 19 := le_trans hβpair.1 h19
  have hmcast : (((j - i).toNat : ℕ) : ℝ) = ((j - i : ℤ) : ℝ) := by
    have h : (((j - i).toNat : ℕ) : ℤ) = (j - i : ℤ) := Int.toNat_of_nonneg (by omega)
    exact_mod_cast h
  have hβm : ((j - i : ℤ) : ℝ) * |fanBeta K c i j l| ≤ 1 / 19 := by
    rw [← hmcast]
    exact le_trans hβpair.2 h19
  have hmnonneg : 0 ≤ ((j - i : ℤ) : ℝ) := by
    have : (0 : ℤ) ≤ j - i := by omega
    exact_mod_cast this
  have hd1 : (1 : ℝ) ≤ ((i - l : ℤ) : ℝ) := by
    have hle : (1 : ℤ) ≤ i - l := by omega
    exact_mod_cast hle
  have hdnonneg : 0 ≤ ((i - l : ℤ) : ℝ) := by linarith
  let A : ℝ := (27 / 5) * ((i - l : ℤ) : ℝ)
  let E : ℝ := u + fanBeta K c i j l * ((27 / 5) * ((j - i : ℤ) : ℝ) + v - u)
  have hA : 0 ≤ A := mul_nonneg (le_of_lt hL0pos) hdnonneg
  have hfan : fanS K c i j l u v = A + E := by
    have hLHS : fanS K c i j l u v =
        (27 / 5) * ((i - l : ℤ) : ℝ) + u +
          fanBeta K c i j l * ((27 / 5) * ((j - i : ℤ) : ℝ) + v - u) := by
      unfold fanS
      rw [hL0def]
    rw [hLHS]
    dsimp [A, E]
    ring
  have hE : |E| ≤ (27 / 5) / 19 + 1 / 10 + 1 / 50 := by
    have h1 : |E| ≤ |u| + |fanBeta K c i j l * ((27 / 5) * ((j - i : ℤ) : ℝ) + v - u)| :=
      abs_add_le u (fanBeta K c i j l * ((27 / 5) * ((j - i : ℤ) : ℝ) + v - u))
    rw [abs_mul] at h1
    have hX : |(27 / 5) * ((j - i : ℤ) : ℝ) + v - u| ≤ (27 / 5) * ((j - i : ℤ) : ℝ) + 1 / 5 := by
      have h2 := abs_add_le ((27 / 5) * ((j - i : ℤ) : ℝ) + v) (-u)
      rw [abs_neg, show ((27 / 5) * ((j - i : ℤ) : ℝ) + v) + (-u) =
        (27 / 5) * ((j - i : ℤ) : ℝ) + v - u by ring] at h2
      have h3 := abs_add_le ((27 / 5) * ((j - i : ℤ) : ℝ)) v
      have habsL : |(27 / 5) * ((j - i : ℤ) : ℝ)| = (27 / 5) * ((j - i : ℤ) : ℝ) :=
        abs_of_nonneg (mul_nonneg (by norm_num) hmnonneg)
      rw [habsL] at h3
      nlinarith [h2, h3, hu, hv, abs_nonneg v, abs_nonneg u]
    have h4 : |fanBeta K c i j l| * |(27 / 5) * ((j - i : ℤ) : ℝ) + v - u| ≤
        |fanBeta K c i j l| * ((27 / 5) * ((j - i : ℤ) : ℝ) + 1 / 5) :=
      mul_le_mul_of_nonneg_left hX (abs_nonneg _)
    have hβm' : (27 / 5) * (((j - i : ℤ) : ℝ) * |fanBeta K c i j l|) ≤ (27 / 5) * (1 / 19) :=
      mul_le_mul_of_nonneg_left hβm (by norm_num)
    have h5 : |fanBeta K c i j l| * ((27 / 5) * ((j - i : ℤ) : ℝ) + 1 / 5) =
        (27 / 5) * (((j - i : ℤ) : ℝ) * |fanBeta K c i j l|) + (1 / 5) * |fanBeta K c i j l| :=
      by ring
    nlinarith [h1, h4, h5, hβ1, hβm', hu, hv]
  have hge : A - |E| ≤ |A + E| := fan_abs_add_ge (e := E) hA
  rw [hfan]
  have hfinal : (22 / 5) * ((i - l : ℤ) : ℝ) ≤ A - |E| := by
    dsimp [A]
    nlinarith [hE, hd1]
  linarith

-- HELPERS APPENDED FOR FAN_PAIR_MODES

lemma fan_int_toNat_cast_eq (a b : ℤ) (h : 0 ≤ a - b) :
    (((a - b).toNat : ℕ) : ℝ) = ((a - b : ℤ) : ℝ) := by
  have hnat : (((a - b).toNat : ℕ) : ℤ) = a - b := Int.toNat_of_nonneg h
  exact_mod_cast hnat

lemma fan_toNat_pos_of_pos (a b : ℤ) (h : 0 < a - b) : 0 < (a - b).toNat := by
  have hnn : 0 ≤ a - b := le_of_lt h
  have hcast : (((a - b).toNat : ℕ) : ℤ) = a - b := Int.toNat_of_nonneg hnn
  omega

lemma fan_ivs_subset {k K : ℕ} (h : k ≤ K) (c : Fin 3) : ivs k c ⊆ ivs K c := by
  intro l hl
  have h1 : (c, l) ∈ pref k := (mem_pref k c l).2 hl
  have h2 : (c, l) ∈ pref K := fan_pref_mono h h1
  exact (mem_pref K c l).1 h2

lemma fan_card_ivs_le (k : ℕ) (c : Fin 3) : (ivs k c).card ≤ k := by
  have hcard : (ivs k c).card = famLen k c := by
    unfold ivs famLen
    rw [Int.card_Icc]
    congr 1; omega
  rw [hcard]
  exact famLen_le k c

lemma fan_geom_r_sum_le (N : ℕ) :
    ∑ i ∈ Finset.range N, (1 / 800 : ℝ) ^ (i + 1) ≤ 1 / 799 := by
  set r : ℝ := 1 / 800 with hrdef
  have hr0 : 0 ≤ r := by rw [hrdef]; norm_num
  have hrne : r ≠ 1 := by rw [hrdef]; norm_num
  have hsum : ∑ i ∈ Finset.range N, r ^ (i + 1) = r * ∑ i ∈ Finset.range N, r ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [pow_succ']
  rw [hsum, geom_sum_eq hrne N]
  have hpow : 0 ≤ r ^ N := pow_nonneg hr0 N
  have heq : r * ((r ^ N - 1) / (r - 1)) = (1 - r ^ N) / 799 := by
    rw [hrdef]
    field_simp
    ring
  rw [heq]
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

lemma fan_sum_rpow_le {S : Finset ℤ} {e : ℤ → ℕ} {N : ℕ}
    (hinj : Set.InjOn e (S : Set ℤ)) (hpos : ∀ l ∈ S, 1 ≤ e l)
    (hle : ∀ l ∈ S, e l ≤ N) :
    ∑ l ∈ S, (1 / 800 : ℝ) ^ (e l) ≤ 1 / 799 := by
  have hr0 : 0 ≤ (1 / 800 : ℝ) := by norm_num
  let T : Finset ℕ := S.image e
  have hTsum : ∑ l ∈ S, (1 / 800 : ℝ) ^ (e l) = ∑ n ∈ T, (1 / 800 : ℝ) ^ n :=
    (Finset.sum_image hinj).symm
  rw [hTsum]
  have hTsub : T ⊆ Finset.Icc 1 N := by
    intro n hn
    rw [Finset.mem_Icc]
    rcases Finset.mem_image.mp hn with ⟨l, hl, rfl⟩
    exact ⟨hpos l hl, hle l hl⟩
  have hle1 : ∑ n ∈ T, (1 / 800 : ℝ) ^ n ≤ ∑ n ∈ Finset.Icc 1 N, (1 / 800 : ℝ) ^ n :=
    Finset.sum_le_sum_of_subset_of_nonneg hTsub (by
      intro n hn hnot
      exact pow_nonneg hr0 n)
  have hIcc : Finset.Icc 1 N = (Finset.range N).image (fun i : ℕ => i + 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hn
      refine ⟨n - 1, ?_, ?_⟩ <;> omega
    · rintro ⟨i, hi, rfl⟩
      omega
  have hIccsum : ∑ n ∈ Finset.Icc 1 N, (1 / 800 : ℝ) ^ n =
      ∑ i ∈ Finset.range N, (1 / 800 : ℝ) ^ (i + 1) := by
    rw [hIcc, Finset.sum_image (by intro a ha b hb h; dsimp at h; omega)]
  rw [hIccsum] at hle1
  exact le_trans hle1 (fan_geom_r_sum_le N)

lemma fan_nat_sq_le_four_pow (n : ℕ) : n ^ 2 ≤ 4 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hle : n ≤ 4 ^ n := by
      induction n with
      | zero => simp
      | succ m ihm =>
        have hpos : 0 < 4 ^ m := pow_pos (by norm_num) m
        have h4 : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
        rw [h4]
        nlinarith
    have hpos : 0 < (4 : ℕ) ^ n := pow_pos (by norm_num) n
    have h1 : 2 * n + 1 ≤ 3 * 4 ^ n := by omega
    have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by ring
    rw [hsq, h4]
    nlinarith [ih, h1]

lemma fan_nat_le_two_pow_pred {K : ℕ} (hK : 1 ≤ K) :
    (K : ℝ) ≤ (2 : ℝ) ^ (K - 1) := by
  induction K with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => norm_num
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hih : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + 1 - 1) := ih hm1
      have h2 : (2 : ℝ) ^ (m + 2 - 1) = 2 * (2 : ℝ) ^ (m + 1 - 1) := by
        have : m + 2 - 1 = (m + 1 - 1) + 1 := by omega
        rw [this, pow_succ]
        ring
      have : ((m + 2 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
        have : (m + 2) ≤ 2 * (m + 1) := by omega
        exact_mod_cast this
      rw [h2]
      nlinarith

lemma fan_mul_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    ∀ K : ℕ, 1 ≤ K → (K : ℝ) * q ^ K ≤ q := by
  intro K hK
  have hKle := fan_nat_le_two_pow_pred hK
  have hqpow : q ^ (K - 1) ≤ (1 / 2 : ℝ) ^ (K - 1) :=
    pow_le_pow_left₀ hq0 hq1 (K - 1)
  have hprod : (K : ℝ) * q ^ (K - 1) ≤ 1 := by
    have h1 := mul_le_mul hKle hqpow (pow_nonneg hq0 _) (by norm_num)
    have h2 : (2 : ℝ) ^ (K - 1) * (1 / 2 : ℝ) ^ (K - 1) = 1 := by
      rw [← mul_pow]
      have : (2 : ℝ) * (1 / 2) = 1 := by norm_num
      rw [this, one_pow]
    linarith
  have hKsplit : q ^ K = q ^ (K - 1) * q := by
    have hk : K = (K - 1) + 1 := by omega
    conv_lhs => rw [hk]
    rw [pow_succ]
  rw [hKsplit, ← mul_assoc]
  calc (K : ℝ) * q ^ (K - 1) * q ≤ 1 * q :=
        mul_le_mul_of_nonneg_right hprod hq0
    _ = q := one_mul q

lemma fan_qR_tail_bound {t : ℝ} {n : ℕ} (hn : 1 ≤ n) (ht : D0 * (n : ℝ) ≤ |t|) :
    |qR t| ≤ (1 / D0) * (1 / 800 : ℝ) ^ n := by
  have hD0pos : 0 < D0 := by norm_num [D0]
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have htgeD0 : D0 ≤ |t| := by nlinarith
  have htpos : 0 < |t| := lt_of_lt_of_le hD0pos htgeD0
  have htail := planar_tail_bound.2 n hn t ht
  have hgfpos : 0 < gf t := Real.exp_pos _
  have hqabs : |qR t| = |t| * gf t := by
    unfold qR
    rw [abs_mul, abs_of_pos hgfpos]
  rw [hqabs]
  have hrew : |t| * gf t = (1 / |t|) * (|t| ^ 2 * gf t) := by
    field_simp [ne_of_gt htpos]
  rw [hrew]
  have hinv : 1 / |t| ≤ 1 / D0 := one_div_le_one_div_of_le hD0pos htgeD0
  have hsq : |t| ^ 2 * gf t ≤ (1 / 800 : ℝ) ^ n := by
    rw [sq_abs]
    exact htail
  have h1 : (1 / |t|) * (|t| ^ 2 * gf t) ≤ (1 / D0) * (|t| ^ 2 * gf t) :=
    mul_le_mul_of_nonneg_right hinv (by positivity)
  have h2 : (1 / D0) * (|t| ^ 2 * gf t) ≤ (1 / D0) * (1 / 800 : ℝ) ^ n :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  linarith

lemma fan_psiR_tail_bound {t : ℝ} {n : ℕ} (hn : 1 ≤ n) (ht : D0 * (n : ℝ) ≤ |t|) :
    |psiR t| ≤ (1 / 800 : ℝ) ^ n := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have htge1 : (1 : ℝ) ≤ |t| := by
    have hD0ge1 : (1 : ℝ) ≤ D0 := by norm_num [D0]
    have : D0 ≤ |t| := by nlinarith
    linarith
  have hsqge : (1 : ℝ) ≤ t ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg t]
  have hgfpos : 0 < gf t := Real.exp_pos _
  have habs : |psiR t| = (t ^ 2 - 1) * gf t := by
    unfold psiR
    rw [abs_mul, abs_of_pos hgfpos, abs_of_nonneg (by linarith)]
  rw [habs]
  have hle : (t ^ 2 - 1) * gf t ≤ t ^ 2 * gf t :=
    mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hgfpos)
  exact le_trans hle (planar_tail_bound.2 n hn t ht)

lemma fan_psiR_le_neg {u : ℝ} (hu : |u| ≤ 1 / 10) :
    psiR u ≤ -(19701 / 20000 : ℝ) := by
  have hu2 : u ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg u]
  have hcoef : u ^ 2 - 1 ≤ -(99 / 100 : ℝ) := by linarith
  have hcoef0 : u ^ 2 - 1 ≤ 0 := by linarith
  have hgf : (199 / 200 : ℝ) ≤ gf u := by
    have h1 : 1 - u ^ 2 / 2 ≤ Real.exp (-(u ^ 2 / 2)) :=
      by linarith [Real.add_one_le_exp (-(u ^ 2 / 2))]
    have h2 : (199 / 200 : ℝ) ≤ 1 - u ^ 2 / 2 := by linarith
    have h3 : Real.exp (-(u ^ 2 / 2)) = gf u := by
      unfold gf
      congr 1; ring
    linarith
  have hstep : (u ^ 2 - 1) * gf u ≤ (u ^ 2 - 1) * (199 / 200 : ℝ) :=
    mul_le_mul_of_nonpos_left hgf hcoef0
  have hstep2 : (u ^ 2 - 1) * (199 / 200 : ℝ) ≤ -(99 / 100) * (199 / 200) :=
    mul_le_mul_of_nonneg_right hcoef (by norm_num)
  unfold psiR
  calc
    (u ^ 2 - 1) * gf u ≤ (u ^ 2 - 1) * (199 / 200 : ℝ) := hstep
    _ ≤ -(99 / 100 : ℝ) * (199 / 200) := hstep2
    _ = -(19701 / 20000 : ℝ) := by norm_num

lemma fanBeta_self_i {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hij : i < j) :
    fanBeta K c i j i = 0 := by
  have hlt := fanAlpha_lt K hK c i j hi hj hij
  have hne : fanAlpha K c j - fanAlpha K c i ≠ 0 := by linarith
  unfold fanBeta
  field_simp [hne]
  ring

lemma fanBeta_self_j {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hij : i < j) :
    fanBeta K c i j j = 1 := by
  have hlt := fanAlpha_lt K hK c i j hi hj hij
  have hne : fanAlpha K c j - fanAlpha K c i ≠ 0 := by linarith
  unfold fanBeta
  field_simp [hne]

lemma fanS_self_i {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hij : i < j) (u v : ℝ) :
    fanS K c i j i u v = u := by
  unfold fanS
  rw [fanBeta_self_i hK hi hj hij]
  push_cast
  ring

lemma fanS_self_j {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hij : i < j) (u v : ℝ) :
    fanS K c i j j u v = v := by
  unfold fanS
  rw [fanBeta_self_j hK hi hj hij]
  push_cast
  ring

noncomputable def fanA (K : ℕ) (c : Fin 3) (i j l : ℤ) : ℝ :=
  L0 * ((i - l : ℤ) : ℝ) + fanBeta K c i j l * (L0 * ((j - i : ℤ) : ℝ))

noncomputable def fanL (K : ℕ) (c : Fin 3) (i j l : ℤ) : Vec 2 →L[ℝ] ℝ :=
  fanLin2 (1 - fanBeta K c i j l) (fanBeta K c i j l)

lemma fanL_apply (K : ℕ) (c : Fin 3) (i j l : ℤ) (y : Vec 2) :
    fanL K c i j l y = (1 - fanBeta K c i j l) * y 0 + fanBeta K c i j l * y 1 := by
  unfold fanL
  rw [fanLin2_apply]

lemma fanS_eq_affine (K : ℕ) (c : Fin 3) (i j l : ℤ) (y : Vec 2) :
    fanS K c i j l (y 0) (y 1) = fanA K c i j l + fanL K c i j l y := by
  unfold fanS fanA fanL
  rw [fanLin2_apply]
  ring

lemma fan_lin_sq_le {b cc C : ℝ} (h : b ^ 2 + cc ^ 2 ≤ C) (w : Vec 2) :
    (b * w 0 + cc * w 1) ^ 2 ≤ C * (w 0 ^ 2 + w 1 ^ 2) := by
  have hid : C * (w 0 ^ 2 + w 1 ^ 2) - (b * w 0 + cc * w 1) ^ 2 =
      (C - (b ^ 2 + cc ^ 2)) * (w 0 ^ 2 + w 1 ^ 2) + (b * w 1 - cc * w 0) ^ 2 := by
    ring
  have hnonneg1 : 0 ≤ (C - (b ^ 2 + cc ^ 2)) * (w 0 ^ 2 + w 1 ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have hnonneg2 : 0 ≤ (b * w 1 - cc * w 0) ^ 2 := sq_nonneg _
  linarith

lemma fanBeta_left_coeff {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j l : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hl : l ∈ ivs K c)
    (hij : i < j) (hli : l < i) :
    |fanBeta K c i j l| ≤ 1 / 19 ∧ |1 - fanBeta K c i j l| ≤ 2 ∧
      (1 - fanBeta K c i j l) ^ 2 + (fanBeta K c i j l) ^ 2 ≤ 2 := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hpair := fanBeta_left (K := K) hK hi hj hl hij hli
  have h19 : (1 : ℝ) / (20 * (K : ℝ) - 1) ≤ 1 / 19 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hβ1 : |fanBeta K c i j l| ≤ 1 / 19 := le_trans hpair.1 h19
  have hβlo : -(1 / 19 : ℝ) ≤ fanBeta K c i j l := (abs_le.mp hβ1).1
  have hβhi : fanBeta K c i j l ≤ 1 / 19 := (abs_le.mp hβ1).2
  have h1b : |1 - fanBeta K c i j l| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hsq : (1 - fanBeta K c i j l) ^ 2 + (fanBeta K c i j l) ^ 2 ≤ 2 := by
    nlinarith [hβlo, hβhi, sq_nonneg (fanBeta K c i j l - 1 / 19)]
  exact ⟨hβ1, h1b, hsq⟩

lemma fanBeta_mid_coeff {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j l : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hl : l ∈ ivs K c)
    (hij : i < j) (hil : i < l) (hlj : l < j) :
    0 ≤ fanBeta K c i j l ∧ fanBeta K c i j l ≤ 1 ∧
      |1 - fanBeta K c i j l| ≤ 1 ∧ |fanBeta K c i j l| ≤ 1 ∧
      ((j - i : ℤ) : ℝ) * fanBeta K c i j l ≤ 1 / 10 ∧
      (1 - fanBeta K c i j l) ^ 2 + (fanBeta K c i j l) ^ 2 ≤ 1 := by
  have hmid := fanBeta_mid hK hi hj hl hij hil hlj
  obtain ⟨h0, h1, hm⟩ := hmid
  have hmreal : ((j - i : ℤ) : ℝ) * fanBeta K c i j l ≤ 1 / 10 := by
    have hcast := fan_int_toNat_cast_eq j i (by omega : (0 : ℤ) ≤ j - i)
    rw [← hcast]
    exact hm
  have h1b : |1 - fanBeta K c i j l| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have hβabs : |fanBeta K c i j l| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have hsq : (1 - fanBeta K c i j l) ^ 2 + (fanBeta K c i j l) ^ 2 ≤ 1 := by
    nlinarith [h0, h1]
  exact ⟨h0, h1, h1b, hβabs, hmreal, hsq⟩

lemma fanBeta_right_coeff {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j l : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hl : l ∈ ivs K c)
    (hij : i < j) (hjl : j < l) :
    let E : ℝ := (20 * (K : ℝ)) ^ ((l - j).toNat)
    1 ≤ E ∧ E ≤ fanBeta K c i j l ∧ fanBeta K c i j l ≤ 2 * E ∧
      |1 - fanBeta K c i j l| + |fanBeta K c i j l| ≤ 4 * E ∧
      (1 - fanBeta K c i j l) ^ 2 + (fanBeta K c i j l) ^ 2 ≤ 8 * E ^ 2 := by
  intro E
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hB : (1 : ℝ) ≤ 20 * (K : ℝ) := by linarith
  have hr := fanBeta_right hK hi hj hl hij hjl
  obtain ⟨hqpos, hβlo, hβhi⟩ := hr
  have hE1 : 1 ≤ E := one_le_pow₀ hB
  have hβ1 : 1 ≤ fanBeta K c i j l := le_trans hE1 hβlo
  have h1b : |1 - fanBeta K c i j l| = fanBeta K c i j l - 1 := by
    rw [abs_of_nonpos (by linarith)]
    ring
  have hsum : |1 - fanBeta K c i j l| + |fanBeta K c i j l| ≤ 4 * E := by
    have hβabs : |fanBeta K c i j l| = fanBeta K c i j l := abs_of_nonneg (by linarith)
    rw [h1b, hβabs]
    linarith
  have hsq : (1 - fanBeta K c i j l) ^ 2 + (fanBeta K c i j l) ^ 2 ≤ 8 * E ^ 2 := by
    have hβ0 : 0 ≤ fanBeta K c i j l := by linarith
    have hsqb : fanBeta K c i j l ^ 2 ≤ 4 * E ^ 2 := by
      nlinarith [hβhi, hβ0]
    have hone : (1 - fanBeta K c i j l) ^ 2 ≤ fanBeta K c i j l ^ 2 := by
      nlinarith [hβ1]
    nlinarith
  exact ⟨hE1, hβlo, hβhi, hsum, hsq⟩

lemma fanS_left_abs_ge_strong {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j l : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hl : l ∈ ivs K c)
    (hij : i < j) (hli : l < i) {u v : ℝ}
    (hu : |u| ≤ 1 / 10) (hv : |v| ≤ 1 / 10) :
    D0 * ((i - l : ℤ) : ℝ) + 1 / 2 ≤ |fanS K c i j l u v| := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hpair := fanBeta_left (K := K) hK hi hj hl hij hli
  have h19 : (1 : ℝ) / (20 * (K : ℝ) - 1) ≤ 1 / 19 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have hβ1 : |fanBeta K c i j l| ≤ 1 / 19 := le_trans hpair.1 h19
  set β := fanBeta K c i j l
  set n : ℝ := ((i - l : ℤ) : ℝ)
  set m : ℝ := ((j - i : ℤ) : ℝ)
  have hn1 : (1 : ℝ) ≤ n := by
    have h : ((1 : ℤ) : ℝ) ≤ ((i - l : ℤ) : ℝ) :=
      by exact_mod_cast (show (1 : ℤ) ≤ i - l by omega)
    simpa [n] using h
  have hm1 : (1 : ℝ) ≤ m := by
    have h : ((1 : ℤ) : ℝ) ≤ ((j - i : ℤ) : ℝ) :=
      by exact_mod_cast (show (1 : ℤ) ≤ j - i by omega)
    simpa [m] using h
  have hβabs : |β| ≤ 1 / 19 := by simpa [β] using hβ1
  have hmβ_nat : ((j - i).toNat : ℝ) * |β| ≤ 1 / 19 := by
    have h := hpair.2
    have h2 : ((j - i).toNat : ℝ) * |fanBeta K c i j l| ≤ 1 / 19 := le_trans h h19
    simpa [β] using h2
  have hmβ : m * |β| ≤ 1 / 19 := by
    have hcast := fan_int_toNat_cast_eq j i (by omega : (0 : ℤ) ≤ j - i)
    rw [hcast] at hmβ_nat
    simpa [m] using hmβ_nat
  have hu' := abs_le.mp hu
  have hv' := abs_le.mp hv
  have hbr_hi : L0 * m + v - u ≤ L0 * m + 1 / 5 := by linarith [hu'.1, hv'.2]
  have hbrabs : |L0 * m + v - u| ≤ L0 * m + 1 / 5 := by
    have hL0m : 0 ≤ L0 * m := by
      have hL0pos : 0 ≤ L0 := by norm_num [L0]
      nlinarith [hm1, hL0pos]
    rw [abs_le]
    constructor
    · linarith [hu'.1, hv'.2]
    · exact hbr_hi
  set T : ℝ := β * (L0 * m + v - u)
  have hTabs : |T| ≤ L0 / 19 + 1 / 95 := by
    have h1 : |T| = |β| * |L0 * m + v - u| := by simp [T, abs_mul]
    rw [h1]
    have h2 : |β| * |L0 * m + v - u| ≤ |β| * (L0 * m + 1 / 5) :=
      mul_le_mul_of_nonneg_left hbrabs (abs_nonneg _)
    have h3 : |β| * (L0 * m + 1 / 5) = (m * |β|) * L0 + |β| * (1 / 5) := by ring
    have h4 : (m * |β|) * L0 ≤ (1 / 19) * L0 := by
      have hL0pos : 0 ≤ L0 := by norm_num [L0]
      nlinarith [hmβ]
    have h5 : |β| * (1 / 5) ≤ (1 / 19) * (1 / 5) := by nlinarith [hβabs]
    have h6 : (1 / 19) * L0 + (1 / 19) * (1 / 5) = L0 / 19 + 1 / 95 := by ring
    nlinarith [h2, h3, h4, h5, h6]
  have hS_expr : fanS K c i j l u v = L0 * n + u + T := by
    unfold fanS T n m β
    push_cast
    ring
  have hTlow : -|T| ≤ T := neg_abs_le T
  have hSge : D0 * n + 1 / 2 ≤ fanS K c i j l u v := by
    rw [hS_expr]
    unfold L0 D0 at *
    nlinarith [hn1, hu'.1, hTabs, hTlow]
  have hSpos : 0 < fanS K c i j l u v := by
    have hD0pos : (0 : ℝ) < D0 := by norm_num [D0]
    have hnpos : 0 < n := by linarith
    nlinarith [hSge, hD0pos, hnpos]
  rw [abs_of_pos hSpos]
  exact hSge

lemma fanS_mid_abs_ge {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j l : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hl : l ∈ ivs K c)
    (hij : i < j) (hil : i < l) (hlj : l < j) {u v : ℝ}
    (hu : |u| ≤ 1 / 10) (hv : |v| ≤ 1 / 10) :
    D0 * ((l - i : ℤ) : ℝ) + 1 / 4 ≤ |fanS K c i j l u v| := by
  have hmid := fanBeta_mid hK hi hj hl hij hil hlj
  obtain ⟨hβ0, hβ1, hβ2⟩ := hmid
  have hmreal : ((j - i : ℤ) : ℝ) * fanBeta K c i j l ≤ 1 / 10 := by
    have hcast := fan_int_toNat_cast_eq j i (by omega : (0 : ℤ) ≤ j - i)
    rw [← hcast]; exact hβ2
  set β := fanBeta K c i j l
  set n : ℝ := ((l - i : ℤ) : ℝ)
  set m : ℝ := ((j - i : ℤ) : ℝ)
  have hn1 : (1 : ℝ) ≤ n := by
    have h : ((1 : ℤ) : ℝ) ≤ ((l - i : ℤ) : ℝ) :=
      by exact_mod_cast (show (1 : ℤ) ≤ l - i by omega)
    simpa [n] using h
  have hm2 : (2 : ℝ) ≤ m := by
    have h : ((2 : ℤ) : ℝ) ≤ ((j - i : ℤ) : ℝ) :=
      by exact_mod_cast (show (2 : ℤ) ≤ j - i by omega)
    simpa [m] using h
  have hβle : β ≤ 1 / 10 := by
    have h2 : 2 * β ≤ m * β := mul_le_mul_of_nonneg_right hm2 hβ0
    have hm' : m * β ≤ 1 / 10 := by simpa [m, β] using hmreal
    nlinarith [h2, hm']
  have hu' := abs_le.mp hu
  have hv' := abs_le.mp hv
  have hbr_lo : 0 ≤ L0 * m + v - u := by
    have hmL : L0 ≤ L0 * m := by
      have hL0p : 0 ≤ L0 := by norm_num [L0]
      nlinarith [hm2]
    unfold L0 at *; linarith [hu'.1, hv'.2, hm2]
  have hbr_hi : L0 * m + v - u ≤ L0 * m + 1 / 5 := by linarith [hu'.1, hv'.2]
  set T : ℝ := β * (L0 * m + v - u)
  have hTup : T ≤ L0 / 10 + 1 / 50 := by
    have h1 : T ≤ β * (L0 * m + 1 / 5) := mul_le_mul_of_nonneg_left hbr_hi hβ0
    have h2 : β * (L0 * m + 1 / 5) = (m * β) * L0 + β * (1 / 5) := by ring
    have h3 : (m * β) * L0 ≤ (1 / 10) * L0 := by
      have hL0p : 0 ≤ L0 := by norm_num [L0]
      nlinarith [hmreal, hβ0]
    have h4 : β * (1 / 5) ≤ (1 / 10) * (1 / 5) := by nlinarith [hβle, hβ0]
    nlinarith [h1, h2, h3, h4]
  have hS_expr : fanS K c i j l u v = -L0 * n + u + T := by
    unfold fanS T n m β
    push_cast
    ring
  have hSle : fanS K c i j l u v ≤ 0 := by
    rw [hS_expr]
    unfold L0 at *
    nlinarith [hn1, hu'.2, hTup]
  have hlow : D0 * n + 1 / 4 ≤ -fanS K c i j l u v := by
    rw [hS_expr]
    unfold L0 D0 at *
    nlinarith [hn1, hu'.1, hTup]
  rw [abs_of_nonpos hSle]
  exact hlow

lemma fanS_right_abs_ge {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j l : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hl : l ∈ ivs K c)
    (hij : i < j) (hjl : j < l) {u v : ℝ}
    (hu : |u| ≤ 1 / 10) (hv : |v| ≤ 1 / 10) :
    D0 * ((20 * (K : ℝ)) ^ ((l - j).toNat)) + 1 / 2 ≤ |fanS K c i j l u v| := by
  have hr := fanBeta_right hK hi hj hl hij hjl
  obtain ⟨hqpos, hβlo, hβhi⟩ := hr
  set E : ℝ := (20 * (K : ℝ)) ^ ((l - j).toNat)
  set β := fanBeta K c i j l
  set M : ℝ := ((l - i : ℤ) : ℝ)
  set m : ℝ := ((j - i : ℤ) : ℝ)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hB : (1 : ℝ) ≤ 20 * (K : ℝ) := by linarith
  have hBpos : (0 : ℝ) < 20 * (K : ℝ) := by linarith
  have hE1 : 1 ≤ E := one_le_pow₀ hB
  have hE_B : 20 * (K : ℝ) ≤ E := by
    have hsub : (l - j).toNat = ((l - j).toNat - 1) + 1 :=
      (Nat.sub_add_cancel hqpos).symm
    dsimp [E]
    rw [hsub, pow_succ]
    have hge : 1 ≤ (20 * (K : ℝ)) ^ ((l - j).toNat - 1) := one_le_pow₀ hB
    have hpos : 0 ≤ 20 * (K : ℝ) := le_of_lt hBpos
    nlinarith
  have hEpos : 0 < E := by linarith
  have hm1 : (1 : ℝ) ≤ m := by
    have h : ((1 : ℤ) : ℝ) ≤ ((j - i : ℤ) : ℝ) :=
      by exact_mod_cast (show (1 : ℤ) ≤ j - i by omega)
    simpa [m] using h
  have hMle : M ≤ (K : ℝ) := by
    have hInt : l - i ≤ (K : ℤ) := by
      have hi' : (iv K c).1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hl' : l ≤ (iv K c).2 := (Finset.mem_Icc.mp hl).2
      have hdiff := fan_iv_diff_le K c
      omega
    have h : ((l - i : ℤ) : ℝ) ≤ ((K : ℤ) : ℝ) := by exact_mod_cast hInt
    simpa [M] using h
  have hu' := abs_le.mp hu
  have hv' := abs_le.mp hv
  have hbr_lo : 0 ≤ L0 * m + v - u := by
    have hmL : L0 ≤ L0 * m := by
      have hL0p : 0 ≤ L0 := by norm_num [L0]
      nlinarith [hm1]
    unfold L0 at *; linarith [hu'.1, hv'.2, hm1]
  have hprod : E * (L0 * m + v - u) ≤ β * (L0 * m + v - u) :=
    mul_le_mul_of_nonneg_right hβlo hbr_lo
  have hbr5 : L0 - 1 / 5 ≤ L0 * m + v - u := by
    have hmL : L0 ≤ L0 * m := by
      have hL0p : 0 ≤ L0 := by norm_num [L0]
      nlinarith [hm1]
    linarith [hu'.1, hv'.2]
  have hElow : E * (L0 - 1 / 5) ≤ E * (L0 * m + v - u) :=
    mul_le_mul_of_nonneg_left hbr5 (le_of_lt hEpos)
  have hTlow : E * (L0 - 1 / 5) ≤ β * (L0 * m + v - u) := le_trans hElow hprod
  have hS_expr : fanS K c i j l u v = -L0 * M + u + β * (L0 * m + v - u) := by
    unfold fanS M m β
    push_cast
    ring
  have hSge : D0 * E + 1 / 2 ≤ fanS K c i j l u v := by
    rw [hS_expr]
    unfold L0 D0 at *
    nlinarith [hTlow, hE_B, hMle, hu'.1, hK1]
  have hSpos : 0 ≤ fanS K c i j l u v := by
    have h0 : 0 ≤ D0 * E + 1 / 2 := by
      have hD0pos : (0 : ℝ) ≤ D0 := by norm_num [D0]
      nlinarith [hEpos]
    linarith
  rw [abs_of_nonneg hSpos]
  exact hSge

lemma fan_sqrt_one_add_sq_ge_one (x : ℝ) : 1 ≤ Real.sqrt (1 + x ^ 2) := by
  have h : (1 : ℝ) ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
  calc (1 : ℝ) = Real.sqrt 1 := by simp
    _ ≤ Real.sqrt (1 + x ^ 2) := Real.sqrt_le_sqrt h

lemma fan_sqrt_one_add_sq_le_one_add_sq (x : ℝ) : Real.sqrt (1 + x ^ 2) ≤ 1 + x ^ 2 := by
  have h : (0 : ℝ) ≤ 1 + x ^ 2 := by positivity
  calc Real.sqrt (1 + x ^ 2) ≤ Real.sqrt ((1 + x ^ 2) ^ 2) := by
        apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg x, h]
    _ = 1 + x ^ 2 := Real.sqrt_sq h

lemma fanAlpha_ge_one (K : ℕ) (hK : 1 ≤ K) (c : Fin 3) (i : ℤ) : 1 ≤ fanAlpha K c i := by
  unfold fanAlpha
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hB : (1 : ℝ) ≤ 20 * (K : ℝ) := by linarith
  exact one_le_pow₀ hB

lemma fanAlpha_le_pow_K {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i : ℤ} (hi : i ∈ ivs K c) :
    fanAlpha K c i ≤ (20 * (K : ℝ)) ^ K := by
  unfold fanAlpha
  have h1 : (iv K c).1 ≤ i := (Finset.mem_Icc.mp hi).1
  have h2 : i ≤ (iv K c).2 := (Finset.mem_Icc.mp hi).2
  have hcast : (((i - (iv K c).1).toNat : ℤ)) = i - (iv K c).1 :=
    Int.toNat_of_nonneg (by omega)
  have hdiff := fan_iv_diff_le K c
  have he : (i - (iv K c).1).toNat ≤ K := by omega
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hB1 : (1 : ℝ) ≤ 20 * (K : ℝ) := by linarith
  exact pow_le_pow_right₀ hB1 he

lemma fanDelta_pos {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hij : i < j) :
    0 < fanAlpha K c j - fanAlpha K c i := by
  have h := fanAlpha_lt K hK c i j hi hj hij
  linarith

lemma fanDelta_le_pow_K {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hij : i < j) :
    fanAlpha K c j - fanAlpha K c i ≤ (20 * (K : ℝ)) ^ K := by
  have h1 := fanAlpha_le_pow_K hK hi
  have h2 := fanAlpha_le_pow_K hK hj
  have h3 := fanAlpha_ge_one K hK c i
  linarith

lemma fan_other_dot_sq (c c' : Fin 3) (hc : c' ≠ c) :
    (dot2 (dirn c') (dirt c)) ^ 2 = 3 / 4 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases c <;> fin_cases c' <;> simp at hc ⊢
  all_goals simp [dot2, dirn, dirt, Fin.sum_univ_two]; try nlinarith [h3]

lemma fan_other_dot_ge_half (c c' : Fin 3) (hc : c' ≠ c) :
    (1 / 2 : ℝ) ≤ |dot2 (dirn c') (dirt c)| := by
  have hsq := fan_other_dot_sq c c' hc
  have hsq2 : (dot2 (dirn c') (dirt c)) ^ 2 = |dot2 (dirn c') (dirt c)| ^ 2 := (sq_abs _).symm
  have hnonneg : 0 ≤ |dot2 (dirn c') (dirt c)| := abs_nonneg _
  have h1 : (1 / 2 : ℝ) ^ 2 ≤ |dot2 (dirn c') (dirt c)| ^ 2 := by
    rw [← hsq2, hsq]; norm_num
  nlinarith [hnonneg, h1]

noncomputable def fanChartDi (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) : ℝ :=
  Real.sqrt (1 + (δ * fanAlpha K c i) ^ 2)

lemma fanChartDi_pos (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) : 0 < fanChartDi K δ c i := by
  unfold fanChartDi
  exact Real.sqrt_pos.mpr (by positivity)

noncomputable def fanChartDu (K : ℕ) (δ : ℝ) (c : Fin 3) (i j : ℤ) : Vec 2 :=
  let αi := fanAlpha K c i; let αj := fanAlpha K c j; let Di := fanChartDi K δ c i; let den := δ * (αj - αi)
  (Di * αj / (αj - αi)) • dirn c + (-(Di / den)) • dirt c

noncomputable def fanChartDv (K : ℕ) (δ : ℝ) (c : Fin 3) (i j : ℤ) : Vec 2 :=
  let αi := fanAlpha K c i; let αj := fanAlpha K c j; let Dj := fanChartDi K δ c j; let den := δ * (αj - αi)
  (-(αi * Dj / (αj - αi))) • dirn c + (Dj / den) • dirt c

noncomputable def fanChartT (K : ℕ) (δ : ℝ) (c : Fin 3) (i j : ℤ) : Vec 2 →L[ℝ] Vec 2 :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight (fanChartDu K δ c i j) +
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight (fanChartDv K δ c i j)

lemma fanChartT_apply (K : ℕ) (δ : ℝ) (c : Fin 3) (i j : ℤ) (y : Vec 2) :
    fanChartT K δ c i j y = y 0 • fanChartDu K δ c i j + y 1 • fanChartDv K δ c i j := by
  simp [fanChartT, ContinuousLinearMap.smulRight_apply]

lemma fanChart_eq_base_add (K : ℕ) (δ : ℝ) (c : Fin 3) (i j : ℤ)
    (hδ : δ ≠ 0) (hα : fanAlpha K c j - fanAlpha K c i ≠ 0) (y : Vec 2) :
    fanChart K δ c i j (y 0) (y 1) = fanChart K δ c i j 0 0 + fanChartT K δ c i j y := by
  rw [fanChartT_apply]
  simp only [fanChart, fanChartDu, fanChartDv, fanChartDi]
  funext kk
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hδ, hα]
  ring

lemma fanChartT_injective (K : ℕ) (δ : ℝ) (c : Fin 3) (i j : ℤ)
    (hδ : δ ≠ 0) (hα : fanAlpha K c j - fanAlpha K c i ≠ 0) :
    Function.Injective (fanChartT K δ c i j) := by
  intro x y hxy
  have hx := fanChart_eq_base_add K δ c i j hδ hα x
  have hy := fanChart_eq_base_add K δ c i j hδ hα y
  have hchart : fanChart K δ c i j (x 0) (x 1) = fanChart K δ c i j (y 0) (y 1) := by
    rw [hx, hy, hxy]
  have h0 := congrArg (fun p : Vec 2 => fanRes K δ c i p) hchart
  have h1 := congrArg (fun p : Vec 2 => fanRes K δ c j p) hchart
  simp only [fanChart_res_i K δ c i j _ _ hδ hα] at h0
  simp only [fanChart_res_j K δ c i j _ _ hδ hα] at h1
  funext kk; fin_cases kk <;> simp [h0, h1]

lemma fanChartT_surjective (K : ℕ) (δ : ℝ) (c : Fin 3) (i j : ℤ)
    (hδ : δ ≠ 0) (hα : fanAlpha K c j - fanAlpha K c i ≠ 0) :
    Function.Surjective (fanChartT K δ c i j) := by
  have hinj : Function.Injective (fanChartT K δ c i j).toLinearMap := by
    intro x y hxy; exact fanChartT_injective K δ c i j hδ hα hxy
  exact (LinearMap.injective_iff_surjective.mp hinj)

lemma fan_affine_mode_transfer (f : Vec 2 → ℝ) (T : Vec 2 →L[ℝ] Vec 2)
    (base y : Vec 2) (hT : Function.Surjective T)
    (hf : ContDiff ℝ 2 f)
    (hΦ : ContDiff ℝ 2 (fun z : Vec 2 => f (base + T z)))
    (hmode : IsNondegMode (fun z : Vec 2 => f (base + T z)) y) :
    IsNondegMode f (base + T y) := by
  set x : Vec 2 := base + T y
  set Φ : Vec 2 → ℝ := fun z => f (base + T z)
  have hfdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hfdiff2 : Differentiable ℝ (fderiv ℝ f) := by
    have hh : ContDiff ℝ (1 : WithTop ℕ∞) (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
    exact hh.differentiable (by norm_num)
  have hΦdiff : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  have hΦdiff2 : Differentiable ℝ (fderiv ℝ Φ) := by
    have hh : ContDiff ℝ (1 : WithTop ℕ∞) (fderiv ℝ Φ) := hΦ.fderiv_right (m := 1) (by norm_num)
    exact hh.differentiable (by norm_num)
  obtain ⟨hΦd, hΦg, hΦd2, hΦhess⟩ := hmode
  have hfun_aux : ∀ (u : Vec 2) (s : ℝ), f (x + s • T u) = Φ (y + s • u) := by
    intro u s
    have hx : x + s • T u = base + T (y + s • u) := by
      dsimp [x]; rw [map_add, map_smul]; abel
    dsimp [Φ]; rw [hx]
  have hgrad : fderiv ℝ f x = 0 := by
    ext w
    obtain ⟨u, rfl⟩ := hT w
    have hder_eq : fderiv ℝ f x (T u) = fderiv ℝ Φ y u := by
      have hderiv_eq : deriv (fun s : ℝ => f (x + s • T u)) 0 =
          deriv (fun s : ℝ => Φ (y + s • u)) 0 := by
        have hfun2 : (fun s : ℝ => f (x + s • T u)) = (fun s : ℝ => Φ (y + s • u)) := funext (hfun_aux u)
        rw [hfun2]
      have h1 := (hasDerivAt_line f hfdiff x (T u) 0).deriv
      have h2 := (hasDerivAt_line Φ hΦdiff y u 0).deriv
      rw [h1, h2] at hderiv_eq
      simpa using hderiv_eq
    rw [hder_eq, hΦg]; simp
  have hhess : ∀ w : Vec 2, w ≠ 0 → (fderiv ℝ (fderiv ℝ f) x w) w < 0 := by
    intro w hw
    obtain ⟨u, rfl⟩ := hT w
    have hu : u ≠ 0 := by intro hu0; apply hw; simp [hu0]
    have hsec_eq : deriv (deriv (fun s : ℝ => f (x + s • T u))) 0 =
        deriv (deriv (fun s : ℝ => Φ (y + s • u))) 0 := by
      congr 1; congr 1; funext s; exact hfun_aux u s
    have hfsec : deriv (deriv (fun s : ℝ => f (x + s • T u))) 0 =
        (fderiv ℝ (fderiv ℝ f) x (T u)) (T u) := by
      have h := line_second_deriv f hfdiff hfdiff2 x (T u) 0; simpa using h
    have hΦsec : deriv (deriv (fun s : ℝ => Φ (y + s • u))) 0 =
        (fderiv ℝ (fderiv ℝ Φ) y u) u := by
      have h := line_second_deriv Φ hΦdiff hΦdiff2 y u 0; simpa using h
    rw [hfsec, hΦsec] at hsec_eq
    rw [hsec_eq]
    exact hΦhess u hu
  exact ⟨hfdiff x, hgrad, hfdiff2 x, hhess⟩

noncomputable def fanSameA (K : ℕ) (δ : ℝ) (c : Fin 3) (i j l : ℤ) : ℝ :=
  fanA K c i j l / fanChartDi K δ c l

noncomputable def fanSameB (K : ℕ) (δ : ℝ) (c : Fin 3) (i j l : ℤ) : ℝ :=
  (fanChartDi K δ c i / fanChartDi K δ c l) * (1 - fanBeta K c i j l)

noncomputable def fanSameC (K : ℕ) (δ : ℝ) (c : Fin 3) (i j l : ℤ) : ℝ :=
  (fanChartDi K δ c j / fanChartDi K δ c l) * fanBeta K c i j l

noncomputable def fanSameL (K : ℕ) (δ : ℝ) (c : Fin 3) (i j l : ℤ) : Vec 2 →L[ℝ] ℝ :=
  fanLin2 (fanSameB K δ c i j l) (fanSameC K δ c i j l)

lemma fanSameL_apply (K : ℕ) (δ : ℝ) (c : Fin 3) (i j l : ℤ) (y : Vec 2) :
    fanSameL K δ c i j l y = fanSameB K δ c i j l * y 0 + fanSameC K δ c i j l * y 1 := by
  unfold fanSameL; rw [fanLin2_apply]

lemma fanSameRes_eq (K : ℕ) (δ : ℝ) (c : Fin 3) (i j l : ℤ)
    (hδ : δ ≠ 0) (hα : fanAlpha K c j - fanAlpha K c i ≠ 0) (y : Vec 2) :
    fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)) = fanSameA K δ c i j l + fanSameL K δ c i j l y := by
  rw [fanChart_res_same K δ c i j l (y 0) (y 1) hδ hα, fanSameL_apply]
  unfold fanSameA fanSameB fanSameC fanA fanBeta fanChartDi
  field_simp [hα]; ring

lemma fanRes_add (K : ℕ) (δ : ℝ) (c : Fin 3) (l : ℤ) (x z : Vec 2) :
    fanRes K δ c l (x + z) = fanRes K δ c l x + (1 / fanChartDi K δ c l) * fanLam K δ c l z := by
  unfold fanRes; rw [fanLam_apply]
  have h1 : dot2 (dirn c) (x + z) = dot2 (dirn c) x + dot2 (dirn c) z := fan_dot2_add_right _ _ _
  have h2 : dot2 (dirt c) (x + z) = dot2 (dirt c) x + dot2 (dirt c) z := fan_dot2_add_right _ _ _
  rw [h1, h2]; unfold fanChartDi
  have hD : Real.sqrt (1 + (δ * fanAlpha K c l) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  field_simp [hD]; ring

noncomputable def fanOtherA (K : ℕ) (δ : ℝ) (c : Fin 3) (i j : ℤ) (c' : Fin 3) (l : ℤ) : ℝ :=
  fanRes K δ c' l (fanChart K δ c i j 0 0)

noncomputable def fanOtherL (K : ℕ) (δ : ℝ) (c : Fin 3) (i j : ℤ) (c' : Fin 3) (l : ℤ) : Vec 2 →L[ℝ] ℝ :=
  ((1 / fanChartDi K δ c' l) • fanLam K δ c' l).comp (fanChartT K δ c i j)

lemma fanOtherL_apply (K : ℕ) (δ : ℝ) (c : Fin 3) (i j : ℤ) (c' : Fin 3) (l : ℤ) (y : Vec 2) :
    fanOtherL K δ c i j c' l y = (1 / fanChartDi K δ c' l) * fanLam K δ c' l (fanChartT K δ c i j y) := by
  unfold fanOtherL; simp [ContinuousLinearMap.comp_apply]

lemma fanOtherRes_eq (K : ℕ) (δ : ℝ) (c : Fin 3) (i j : ℤ) (c' : Fin 3) (l : ℤ)
    (hδ : δ ≠ 0) (hα : fanAlpha K c j - fanAlpha K c i ≠ 0) (y : Vec 2) :
    fanRes K δ c' l (fanChart K δ c i j (y 0) (y 1)) = fanOtherA K δ c i j c' l + fanOtherL K δ c i j c' l y := by
  rw [fanChart_eq_base_add K δ c i j hδ hα y, fanRes_add, fanOtherL_apply]
  rfl

lemma gf_affine_hessian_apply (a : ℝ) (L : Vec 2 →L[ℝ] ℝ) (y v : Vec 2) :
    (fderiv ℝ (fderiv ℝ (fun z : Vec 2 => gf (a + L z))) y v) v = psiR (a + L y) * (L v) ^ 2 := by
  have h := gf_affine_fderiv_hasFDerivAt a L y
  rw [h.fderiv]
  simp [ContinuousLinearMap.smulRight_apply, psiR]; ring

lemma gf_affine_sum_fderiv {ι : Type*} (s : Finset ι) (a : ι → ℝ) (L : ι → Vec 2 →L[ℝ] ℝ) (y : Vec 2) :
    fderiv ℝ (fun z : Vec 2 => ∑ p ∈ s, gf (a p + L p z)) y =
      ∑ p ∈ s, (-(a p + L p y) * gf (a p + L p y)) • L p := by
  have hdiff : ∀ p ∈ s, DifferentiableAt ℝ (fun z : Vec 2 => gf (a p + L p z)) y :=
    fun p _ => (gf_affine_hasFDerivAt (a p) (L p) y).differentiableAt
  have hfun : (fun z : Vec 2 => ∑ p ∈ s, gf (a p + L p z)) =
      fun z : Vec 2 => ∑ p ∈ s, (fun p z => gf (a p + L p z)) p z := rfl
  rw [hfun, fderiv_fun_sum hdiff]
  refine Finset.sum_congr rfl ?_; intro p hp
  exact (gf_affine_hasFDerivAt (a p) (L p) y).fderiv

lemma gf_affine_sum_hessian_apply {ι : Type*} (s : Finset ι) (a : ι → ℝ) (L : ι → Vec 2 →L[ℝ] ℝ) (y v : Vec 2) :
    (fderiv ℝ (fderiv ℝ (fun z : Vec 2 => ∑ p ∈ s, gf (a p + L p z))) y v) v =
      ∑ p ∈ s, psiR (a p + L p y) * (L p v) ^ 2 := by
  have hsingle : ∀ (p : ι) (z : Vec 2),
      fderiv ℝ (fun z : Vec 2 => gf (a p + L p z)) z =
        (-(a p + L p z) * gf (a p + L p z)) • L p := fun p z => (gf_affine_hasFDerivAt (a p) (L p) z).fderiv
  have hfun : fderiv ℝ (fun z : Vec 2 => ∑ p ∈ s, gf (a p + L p z)) =
      fun z : Vec 2 => ∑ p ∈ s, fderiv ℝ (fun z : Vec 2 => gf (a p + L p z)) z := by
    funext z; rw [gf_affine_sum_fderiv]
    refine Finset.sum_congr rfl ?_; intro p hp
    exact (hsingle p z).symm
  rw [hfun]
  have hdiff2 : ∀ p ∈ s, DifferentiableAt ℝ (fderiv ℝ (fun z : Vec 2 => gf (a p + L p z))) y :=
    fun p _ => (gf_affine_fderiv_hasFDerivAt (a p) (L p) y).differentiableAt
  have hsum : fderiv ℝ (fun z : Vec 2 => ∑ p ∈ s, fderiv ℝ (fun z : Vec 2 => gf (a p + L p z)) z) y =
      ∑ p ∈ s, fderiv ℝ (fderiv ℝ (fun z : Vec 2 => gf (a p + L p z))) y := fderiv_fun_sum hdiff2
  rw [hsum]; simp only [ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl ?_; intro p hp
  exact gf_affine_hessian_apply (a p) (L p) y v

lemma fan_nat_sq_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith [hn]
    have h2 : 2 * n ^ 2 ≤ 2 ^ (n + 1) := by
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
      rw [hpow]; nlinarith [ih]
    linarith

lemma fan_two_mul_le_pow (N : ℕ) (hN : 2 ≤ N) : ∀ q : ℕ, 1 ≤ q → 2 * q ≤ N ^ q := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => simpa using hN
  | succ q hq ih =>
    have hstep : (2 * q) * 2 ≤ N ^ q * N := Nat.mul_le_mul ih hN
    have hlin : 2 * (q + 1) ≤ (2 * q) * 2 := by omega
    have hmul' : N ^ (q + 1) = N ^ q * N := by rw [pow_succ]
    calc 2 * (q + 1) ≤ (2 * q) * 2 := hlin
      _ ≤ N ^ q * N := hstep
      _ = N ^ (q + 1) := hmul'.symm

lemma fan_cast_pow_real (N q : ℕ) : ((N : ℝ) ^ q) = ((N ^ q : ℕ) : ℝ) := by push_cast; ring

lemma fan_right_E_sq_mul_le {N q : ℕ} (hN : 20 ≤ N) (hq : 1 ≤ q) :
    (((N : ℝ) ^ q) ^ 2) * (1 / 800 : ℝ) ^ (N ^ q) ≤ (1 / 400 : ℝ) ^ (2 * q) := by
  let m : ℕ := N ^ q
  have hN2 : 2 ≤ N := by omega
  have hNq_ge : N ≤ m := by dsimp [m]; exact Nat.le_self_pow (by omega : q ≠ 0) N
  have hm4 : 4 ≤ m := by omega
  have hsq : m ^ 2 ≤ 2 ^ m := fan_nat_sq_le_two_pow m hm4
  have hsqR : ((N : ℝ) ^ q) ^ 2 ≤ (2 : ℝ) ^ m := by
    have hcast : ((N : ℝ) ^ q) = (m : ℝ) := by dsimp [m]; exact fan_cast_pow_real N q
    rw [hcast]; exact_mod_cast hsq
  have hstep : (((N : ℝ) ^ q) ^ 2) * (1 / 800 : ℝ) ^ m ≤ (2 : ℝ) ^ m * (1 / 800 : ℝ) ^ m :=
    mul_le_mul_of_nonneg_right hsqR (by positivity)
  have hmul : (2 : ℝ) ^ m * (1 / 800 : ℝ) ^ m = (1 / 400 : ℝ) ^ m := by rw [← mul_pow]; norm_num
  have h2q : 2 * q ≤ m := by dsimp [m]; exact fan_two_mul_le_pow N hN2 q hq
  have hpowle : (1 / 400 : ℝ) ^ m ≤ (1 / 400 : ℝ) ^ (2 * q) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h2q
  have hgoal : (((N : ℝ) ^ q) ^ 2) * (1 / 800 : ℝ) ^ (N ^ q) =
      (((N : ℝ) ^ q) ^ 2) * (1 / 800 : ℝ) ^ m := rfl
  rw [hgoal]
  calc (((N : ℝ) ^ q) ^ 2) * (1 / 800 : ℝ) ^ m
      ≤ (2 : ℝ) ^ m * (1 / 800 : ℝ) ^ m := hstep
    _ = (1 / 400 : ℝ) ^ m := hmul
    _ ≤ (1 / 400 : ℝ) ^ (2 * q) := hpowle

lemma fan_geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ q ∈ Finset.Icc 1 N, r ^ q ≤ r / (1 - r) := by
  have hrne : r ≠ 1 := ne_of_lt hr1
  have hIcc : Finset.Icc 1 N = (Finset.range N).image (fun i : ℕ => i + 1) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
    · intro hn; refine ⟨n - 1, ?_, ?_⟩ <;> omega
    · rintro ⟨i, hi, rfl⟩; omega
  rw [hIcc, Finset.sum_image (by intro a ha b hb h; dsimp at h; omega)]
  have hsum : ∑ i ∈ Finset.range N, r ^ (i + 1) = r * ∑ i ∈ Finset.range N, r ^ i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro i hi; rw [pow_succ']
  rw [hsum, geom_sum_eq hrne N]
  have hpow : 0 ≤ r ^ N := pow_nonneg hr0 N
  have heq : r * ((r ^ N - 1) / (r - 1)) = r * ((1 - r ^ N) / (1 - r)) := by
    congr 1
    have hnum : r ^ N - 1 = -(1 - r ^ N) := by ring
    have hden : r - 1 = -(1 - r) := by ring
    rw [hnum, hden, neg_div_neg_eq]
  rw [heq]
  have hdenpos : 0 < 1 - r := by linarith
  have hle : r * ((1 - r ^ N) / (1 - r)) ≤ r * (1 / (1 - r)) := by
    apply mul_le_mul_of_nonneg_left _ hr0
    exact div_le_div_of_nonneg_right (by linarith : 1 - r ^ N ≤ 1) (le_of_lt hdenpos)
  calc r * ((1 - r ^ N) / (1 - r)) ≤ r * (1 / (1 - r)) := hle
    _ = r / (1 - r) := by ring

lemma fanSame_coeff_sq_le_four {Di Dj Dl β : ℝ}
    (hDi0 : 0 ≤ Di) (hDi1 : Di ≤ 2) (hDl1 : 1 ≤ Dl) (hDj0 : 0 ≤ Dj) (hDj1 : Dj ≤ 2) :
    ((Di / Dl) * (1 - β)) ^ 2 + ((Dj / Dl) * β) ^ 2 ≤ 4 * ((1 - β) ^ 2 + β ^ 2) := by
  have hDlpos : 0 < Dl := by linarith
  have hri0 : 0 ≤ Di / Dl := div_nonneg hDi0 (le_of_lt hDlpos)
  have hrj0 : 0 ≤ Dj / Dl := div_nonneg hDj0 (le_of_lt hDlpos)
  have hri2 : Di / Dl ≤ 2 := by rw [div_le_iff₀ hDlpos]; nlinarith
  have hrj2 : Dj / Dl ≤ 2 := by rw [div_le_iff₀ hDlpos]; nlinarith
  have hsi : (Di / Dl) ^ 2 ≤ 4 := by nlinarith [hri0, hri2]
  have hsj : (Dj / Dl) ^ 2 ≤ 4 := by nlinarith [hrj0, hrj2]
  have h1 : ((Di / Dl) * (1 - β)) ^ 2 = (Di / Dl) ^ 2 * (1 - β) ^ 2 := by ring
  have h2 : ((Dj / Dl) * β) ^ 2 = (Dj / Dl) ^ 2 * β ^ 2 := by ring
  rw [h1, h2]
  have hb1 : (Di / Dl) ^ 2 * (1 - β) ^ 2 ≤ 4 * (1 - β) ^ 2 := mul_le_mul_of_nonneg_right hsi (sq_nonneg _)
  have hb2 : (Dj / Dl) ^ 2 * β ^ 2 ≤ 4 * β ^ 2 := mul_le_mul_of_nonneg_right hsj (sq_nonneg _)
  nlinarith

lemma fanSame_coeff_abs_sum_le {Di Dj Dl β : ℝ}
    (hDi0 : 0 ≤ Di) (hDi1 : Di ≤ 2) (hDl1 : 1 ≤ Dl) (hDj0 : 0 ≤ Dj) (hDj1 : Dj ≤ 2) :
    |(Di / Dl) * (1 - β)| + |(Dj / Dl) * β| ≤ 2 * (|1 - β| + |β|) := by
  have hDlpos : 0 < Dl := by linarith
  have hri_abs : |Di / Dl| ≤ 2 := by
    have h0 : 0 ≤ Di / Dl := div_nonneg hDi0 (le_of_lt hDlpos)
    rw [abs_of_nonneg h0, div_le_iff₀ hDlpos]; nlinarith
  have hrj_abs : |Dj / Dl| ≤ 2 := by
    have h0 : 0 ≤ Dj / Dl := div_nonneg hDj0 (le_of_lt hDlpos)
    rw [abs_of_nonneg h0, div_le_iff₀ hDlpos]; nlinarith
  have h1 : |(Di / Dl) * (1 - β)| = |Di / Dl| * |1 - β| := abs_mul _ _
  have h2 : |(Dj / Dl) * β| = |Dj / Dl| * |β| := abs_mul _ _
  rw [h1, h2]
  have hb1 : |Di / Dl| * |1 - β| ≤ 2 * |1 - β| := mul_le_mul_of_nonneg_right hri_abs (abs_nonneg _)
  have hb2 : |Dj / Dl| * |β| ≤ 2 * |β| := mul_le_mul_of_nonneg_right hrj_abs (abs_nonneg _)
  nlinarith

lemma fan_abs_ge_of_abs_sub_le {res fs B : ℝ}
    (herr : |res - fs| ≤ 1 / 8) (hfs : B + 1 / 8 ≤ |fs|) : B ≤ |res| := by
  have htri : |fs| ≤ |res| + |res - fs| := by
    have h := abs_add_le res (fs - res)
    have hsum : res + (fs - res) = fs := by ring
    rw [hsum, abs_sub_comm fs res] at h
    exact h
  linarith

lemma fan_same_left_term_le {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j l : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hl : l ∈ ivs K c)
    (hij : i < j) (hli : l < i) {δ : ℝ} {y : Vec 2}
    (hy0 : |y 0| ≤ 1 / 10) (hy1 : |y 1| ≤ 1 / 10)
    (hD : ∀ m ∈ ivs K c, 1 ≤ fanChartDi K δ c m ∧ fanChartDi K δ c m ≤ 2)
    (herr : |fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)) -
      fanS K c i j l (y 0) (y 1)| ≤ 1 / 8) :
    |psiR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| *
      ((fanSameB K δ c i j l) ^ 2 + (fanSameC K δ c i j l) ^ 2) ≤
      8 * (1 / 800 : ℝ) ^ ((i - l).toNat) := by
  have hDi := hD i hi; have hDj := hD j hj; have hDl := hD l hl
  have hres_abs : D0 * ((i - l : ℤ) : ℝ) ≤ |fanRes K δ c l (fanChart K δ c i j (y 0) (y 1))| :=
    fan_abs_ge_of_abs_sub_le herr (by
      have h := fanS_left_abs_ge_strong hK hi hj hl hij hli hy0 hy1; linarith)
  have hcast := fan_int_toNat_cast_eq i l (by omega)
  have hres_nat : D0 * (((i - l).toNat : ℕ) : ℝ) ≤ |fanRes K δ c l (fanChart K δ c i j (y 0) (y 1))| := by
    rwa [hcast]
  have hnpos : 1 ≤ (i - l).toNat := by have h := fan_toNat_pos_of_pos i l (by omega); omega
  have hpsi := fan_psiR_tail_bound (n := (i - l).toNat) hnpos hres_nat
  have hβ := fanBeta_left_coeff (K := K) hK hi hj hl hij hli
  have hcoeff : (fanSameB K δ c i j l) ^ 2 + (fanSameC K δ c i j l) ^ 2 ≤ 8 := by
    have h := fanSame_coeff_sq_le_four (Di := fanChartDi K δ c i) (Dj := fanChartDi K δ c j)
      (Dl := fanChartDi K δ c l) (β := fanBeta K c i j l)
      (by linarith [hDi.1]) (hDi.2) hDl.1 (by linarith [hDj.1]) (hDj.2)
    have hsq := hβ.2.2
    unfold fanSameB fanSameC
    nlinarith
  have hterm : |psiR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| *
      ((fanSameB K δ c i j l) ^ 2 + (fanSameC K δ c i j l) ^ 2) ≤
      (1 / 800 : ℝ) ^ ((i - l).toNat) * 8 :=
    mul_le_mul hpsi hcoeff (by positivity) (le_trans (abs_nonneg _) hpsi)
  calc _ ≤ (1 / 800 : ℝ) ^ ((i - l).toNat) * 8 := hterm
    _ = 8 * (1 / 800 : ℝ) ^ ((i - l).toNat) := by ring

lemma fan_same_mid_term_le {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j l : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hl : l ∈ ivs K c)
    (hij : i < j) (hil : i < l) (hlj : l < j) {δ : ℝ} {y : Vec 2}
    (hy0 : |y 0| ≤ 1 / 10) (hy1 : |y 1| ≤ 1 / 10)
    (hD : ∀ m ∈ ivs K c, 1 ≤ fanChartDi K δ c m ∧ fanChartDi K δ c m ≤ 2)
    (herr : |fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)) -
      fanS K c i j l (y 0) (y 1)| ≤ 1 / 8) :
    |psiR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| *
      ((fanSameB K δ c i j l) ^ 2 + (fanSameC K δ c i j l) ^ 2) ≤
      8 * (1 / 800 : ℝ) ^ ((l - i).toNat) := by
  have hDi := hD i hi; have hDj := hD j hj; have hDl := hD l hl
  have hres_abs : D0 * ((l - i : ℤ) : ℝ) ≤ |fanRes K δ c l (fanChart K δ c i j (y 0) (y 1))| :=
    fan_abs_ge_of_abs_sub_le herr (by
      have h := fanS_mid_abs_ge hK hi hj hl hij hil hlj hy0 hy1; linarith)
  have hcast := fan_int_toNat_cast_eq l i (by omega)
  have hres_nat : D0 * (((l - i).toNat : ℕ) : ℝ) ≤ |fanRes K δ c l (fanChart K δ c i j (y 0) (y 1))| := by
    rwa [hcast]
  have hnpos : 1 ≤ (l - i).toNat := by have h := fan_toNat_pos_of_pos l i (by omega); omega
  have hpsi := fan_psiR_tail_bound (n := (l - i).toNat) hnpos hres_nat
  have hβ := fanBeta_mid_coeff (K := K) hK hi hj hl hij hil hlj
  have hcoeff : (fanSameB K δ c i j l) ^ 2 + (fanSameC K δ c i j l) ^ 2 ≤ 8 := by
    have h := fanSame_coeff_sq_le_four (Di := fanChartDi K δ c i) (Dj := fanChartDi K δ c j)
      (Dl := fanChartDi K δ c l) (β := fanBeta K c i j l)
      (by linarith [hDi.1]) (hDi.2) hDl.1 (by linarith [hDj.1]) (hDj.2)
    have hsq := hβ.2.2.2.2.2
    unfold fanSameB fanSameC; nlinarith
  have hterm : |psiR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| *
      ((fanSameB K δ c i j l) ^ 2 + (fanSameC K δ c i j l) ^ 2) ≤
      (1 / 800 : ℝ) ^ ((l - i).toNat) * 8 :=
    mul_le_mul hpsi hcoeff (by positivity) (le_trans (abs_nonneg _) hpsi)
  calc _ ≤ (1 / 800 : ℝ) ^ ((l - i).toNat) * 8 := hterm
    _ = 8 * (1 / 800 : ℝ) ^ ((l - i).toNat) := by ring

lemma fan_same_right_term_le {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j l : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hl : l ∈ ivs K c)
    (hij : i < j) (hjl : j < l) {δ : ℝ} {y : Vec 2}
    (hy0 : |y 0| ≤ 1 / 10) (hy1 : |y 1| ≤ 1 / 10)
    (hD : ∀ m ∈ ivs K c, 1 ≤ fanChartDi K δ c m ∧ fanChartDi K δ c m ≤ 2)
    (herr : |fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)) -
      fanS K c i j l (y 0) (y 1)| ≤ 1 / 8) :
    |psiR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| *
      ((fanSameB K δ c i j l) ^ 2 + (fanSameC K δ c i j l) ^ 2) ≤
      32 * (1 / 400 : ℝ) ^ (2 * ((l - j).toNat)) := by
  have hDi := hD i hi; have hDj := hD j hj; have hDl := hD l hl
  have hqpos : 1 ≤ (l - j).toNat := by have h := fan_toNat_pos_of_pos l j (by omega); omega
  let N0 : ℕ := 20 * K
  have hN20 : 20 ≤ N0 := by dsimp [N0]; omega
  have hNcast : ((N0 : ℕ) : ℝ) = 20 * (K : ℝ) := by dsimp [N0]; push_cast; ring
  let q : ℕ := (l - j).toNat
  let n : ℕ := N0 ^ q
  have hnpos : 1 ≤ n := by dsimp [n]; exact Nat.one_le_pow q N0 (by omega)
  have hEcast : ((20 : ℝ) * (K : ℝ)) ^ ((l - j).toNat) = (n : ℝ) := by
    dsimp [q, n]; rw [← hNcast]; exact fan_cast_pow_real N0 ((l - j).toNat)
  have hres_abs : D0 * ((20 * (K : ℝ)) ^ ((l - j).toNat)) ≤
      |fanRes K δ c l (fanChart K δ c i j (y 0) (y 1))| :=
    fan_abs_ge_of_abs_sub_le herr (by
      have h := fanS_right_abs_ge hK hi hj hl hij hjl hy0 hy1; linarith)
  have hres_nat : D0 * (n : ℝ) ≤ |fanRes K δ c l (fanChart K δ c i j (y 0) (y 1))| := by
    rwa [hEcast] at hres_abs
  have hpsi := fan_psiR_tail_bound hnpos hres_nat
  have hβ := fanBeta_right_coeff (K := K) hK hi hj hl hij hjl
  have hcoeff : (fanSameB K δ c i j l) ^ 2 + (fanSameC K δ c i j l) ^ 2 ≤
      32 * ((20 * (K : ℝ)) ^ ((l - j).toNat)) ^ 2 := by
    have h := fanSame_coeff_sq_le_four (Di := fanChartDi K δ c i) (Dj := fanChartDi K δ c j)
      (Dl := fanChartDi K δ c l) (β := fanBeta K c i j l)
      (by linarith [hDi.1]) (hDi.2) hDl.1 (by linarith [hDj.1]) (hDj.2)
    have hsq := hβ.2.2.2.2
    unfold fanSameB fanSameC; nlinarith
  have hEbound := fan_right_E_sq_mul_le (N := N0) hN20 hqpos
  have hEbound' : ((((20 * (K : ℝ)) ^ ((l - j).toNat)) ^ 2) *
      (1 / 800 : ℝ) ^ n) ≤ (1 / 400 : ℝ) ^ (2 * ((l - j).toNat)) := by
    have hEq : ((20 * (K : ℝ)) ^ ((l - j).toNat)) = ((N0 : ℝ) ^ q) := by
      dsimp [q]; rw [hNcast]
    have hnEq : n = N0 ^ q := rfl
    rw [hEq, hnEq]; exact hEbound
  have hterm : |psiR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| *
      ((fanSameB K δ c i j l) ^ 2 + (fanSameC K δ c i j l) ^ 2) ≤
      32 * ((((20 * (K : ℝ)) ^ ((l - j).toNat)) ^ 2) * (1 / 800 : ℝ) ^ n) := by
    have hprod := mul_le_mul hpsi hcoeff (by positivity) (le_trans (abs_nonneg _) hpsi)
    calc _ ≤ (1 / 800 : ℝ) ^ n * (32 * (((20 * (K : ℝ)) ^ ((l - j).toNat)) ^ 2)) := hprod
      _ = 32 * ((((20 * (K : ℝ)) ^ ((l - j).toNat)) ^ 2) * (1 / 800 : ℝ) ^ n) := by ring
  calc _ ≤ 32 * ((((20 * (K : ℝ)) ^ ((l - j).toNat)) ^ 2) * (1 / 800 : ℝ) ^ n) := hterm
    _ ≤ 32 * (1 / 400 : ℝ) ^ (2 * ((l - j).toNat)) := by
      have h := mul_le_mul_of_nonneg_left hEbound' (by norm_num : (0:ℝ) ≤ 32)
      linarith

lemma fan_same_tail_hess_le {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hij : i < j)
    {δ : ℝ} {y : Vec 2} (hy0 : |y 0| ≤ 1 / 10) (hy1 : |y 1| ≤ 1 / 10)
    (hD : ∀ m ∈ ivs K c, 1 ≤ fanChartDi K δ c m ∧ fanChartDi K δ c m ≤ 2)
    (herr : ∀ l ∈ ivs K c, |fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)) -
      fanS K c i j l (y 0) (y 1)| ≤ 1 / 8) :
    ∑ l ∈ (ivs K c).filter (fun l => l ≠ i ∧ l ≠ j),
      |psiR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| *
        ((fanSameB K δ c i j l) ^ 2 + (fanSameC K δ c i j l) ^ 2) ≤ 1 / 5 := by
  classical
  let term : ℤ → ℝ := fun l =>
    |psiR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| *
      ((fanSameB K δ c i j l) ^ 2 + (fanSameC K δ c i j l) ^ 2)
  let S : Finset ℤ := (ivs K c).filter (fun l => l ≠ i ∧ l ≠ j)
  let SL : Finset ℤ := S.filter (fun l => l < i)
  let SM : Finset ℤ := S.filter (fun l => i < l ∧ l < j)
  let SR : Finset ℤ := S.filter (fun l => j < l)
  have hS_eq : S = SL ∪ (SM ∪ SR) := by
    ext l; simp only [SL, SM, SR, S, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hl, hne⟩
      rcases lt_trichotomy l i with hli | hli | hli
      · exact Or.inl ⟨⟨hl, hne⟩, hli⟩
      · subst hli; exact absurd rfl hne.1
      · rcases lt_trichotomy l j with hlj | hlj | hlj
        · exact Or.inr (Or.inl ⟨⟨hl, hne⟩, hli, hlj⟩)
        · subst hlj; exact absurd rfl hne.2
        · exact Or.inr (Or.inr ⟨⟨hl, hne⟩, hlj⟩)
    · intro hh; rcases hh with hh | hh | hh
      · rcases hh with ⟨⟨hl, hne⟩, hli⟩; exact ⟨hl, hne⟩
      · rcases hh with ⟨⟨hl, hne⟩, hli, hlj⟩; exact ⟨hl, hne⟩
      · rcases hh with ⟨⟨hl, hne⟩, hlj⟩; exact ⟨hl, hne⟩
  have hdisj1 : Disjoint SL (SM ∪ SR) := by
    rw [Finset.disjoint_left]; intro l hl h2
    simp only [SL, SM, SR, S, Finset.mem_filter, Finset.mem_union] at hl h2
    rcases h2 with h2 | h2 <;> omega
  have hdisj2 : Disjoint SM SR := by
    rw [Finset.disjoint_left]; intro l hl h2
    simp only [SM, SR, S, Finset.mem_filter] at hl h2; omega
  have hmemSL : ∀ l ∈ SL, l ∈ ivs K c ∧ l < i := by
    intro l hl; simp only [SL, S, Finset.mem_filter] at hl; exact ⟨hl.1.1, hl.2⟩
  have hmemSM : ∀ l ∈ SM, l ∈ ivs K c ∧ i < l ∧ l < j := by
    intro l hl; simp only [SM, S, Finset.mem_filter] at hl
    exact ⟨hl.1.1, hl.2.1, hl.2.2⟩
  have hmemSR : ∀ l ∈ SR, l ∈ ivs K c ∧ j < l := by
    intro l hl; simp only [SR, S, Finset.mem_filter] at hl; exact ⟨hl.1.1, hl.2⟩
  have hL : ∑ l ∈ SL, term l ≤ 8 / 799 := by
    calc ∑ l ∈ SL, term l
        ≤ ∑ l ∈ SL, 8 * (1 / 800 : ℝ) ^ ((i - l).toNat) := by
          refine Finset.sum_le_sum ?_; intro l hl
          obtain ⟨hlivs, hli⟩ := hmemSL l hl
          exact fan_same_left_term_le hK hi hj hlivs hij hli hy0 hy1 hD (herr l hlivs)
      _ = 8 * ∑ l ∈ SL, (1 / 800 : ℝ) ^ ((i - l).toNat) := by rw [Finset.mul_sum]
      _ ≤ 8 * (1 / 799) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          refine fan_sum_rpow_le (S := SL) (e := fun l => (i - l).toNat) (N := K) ?_ ?_ ?_
          · intro a ha b hb hab
            have ha' : a ∈ SL := ha; have hb' : b ∈ SL := hb
            obtain ⟨haivs, hali⟩ := hmemSL a ha'
            obtain ⟨hbivs, hbli⟩ := hmemSL b hb'
            have hcasta : (((i - a).toNat : ℤ)) = i - a := Int.toNat_of_nonneg (by omega)
            have hcastb : (((i - b).toNat : ℤ)) = i - b := Int.toNat_of_nonneg (by omega)
            have hab' : (i - a).toNat = (i - b).toNat := hab
            have hZ : (i - a : ℤ) = i - b := by rw [← hcasta, ← hcastb, hab']
            omega
          · intro l hl; obtain ⟨hlivs, hli⟩ := hmemSL l hl; exact fan_toNat_pos_of_pos i l (by omega)
          · intro l hl; obtain ⟨hlivs, hli⟩ := hmemSL l hl
            exact fan_cast_toNat_le (K := K) (c := c) hlivs hi (by omega)
      _ = 8 / 799 := by ring
  have hM : ∑ l ∈ SM, term l ≤ 8 / 799 := by
    calc ∑ l ∈ SM, term l
        ≤ ∑ l ∈ SM, 8 * (1 / 800 : ℝ) ^ ((l - i).toNat) := by
          refine Finset.sum_le_sum ?_; intro l hl
          obtain ⟨hlivs, hil, hlj⟩ := hmemSM l hl
          exact fan_same_mid_term_le hK hi hj hlivs hij hil hlj hy0 hy1 hD (herr l hlivs)
      _ = 8 * ∑ l ∈ SM, (1 / 800 : ℝ) ^ ((l - i).toNat) := by rw [Finset.mul_sum]
      _ ≤ 8 * (1 / 799) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          refine fan_sum_rpow_le (S := SM) (e := fun l => (l - i).toNat) (N := K) ?_ ?_ ?_
          · intro a ha b hb hab
            have ha' : a ∈ SM := ha; have hb' : b ∈ SM := hb
            obtain ⟨haivs, hali, haj⟩ := hmemSM a ha'
            obtain ⟨hbivs, hbli, hbj⟩ := hmemSM b hb'
            have hcasta : (((a - i).toNat : ℤ)) = a - i := Int.toNat_of_nonneg (by omega)
            have hcastb : (((b - i).toNat : ℤ)) = b - i := Int.toNat_of_nonneg (by omega)
            have hab' : (a - i).toNat = (b - i).toNat := hab
            have hZ : (a - i : ℤ) = b - i := by rw [← hcasta, ← hcastb, hab']
            omega
          · intro l hl; obtain ⟨hlivs, hil, hlj⟩ := hmemSM l hl; exact fan_toNat_pos_of_pos l i (by omega)
          · intro l hl; obtain ⟨hlivs, hil, hlj⟩ := hmemSM l hl
            exact fan_cast_toNat_le (K := K) (c := c) hi hlivs (by omega)
      _ = 8 / 799 := by ring
  have hR : ∑ l ∈ SR, term l ≤ 32 / 159999 := by
    let qfun : ℤ → ℕ := fun l => (l - j).toNat
    have hqinj : Set.InjOn qfun (SR : Set ℤ) := by
      intro a ha b hb hab
      have ha' : a ∈ SR := ha; have hb' : b ∈ SR := hb
      obtain ⟨haivs, haj⟩ := hmemSR a ha'
      obtain ⟨hbivs, hbj⟩ := hmemSR b hb'
      have hcasta : ((qfun a : ℕ) : ℤ) = a - j := by dsimp [qfun]; exact Int.toNat_of_nonneg (by omega)
      have hcastb : ((qfun b : ℕ) : ℤ) = b - j := by dsimp [qfun]; exact Int.toNat_of_nonneg (by omega)
      have hq : qfun a = qfun b := hab
      have hZ : (a - j : ℤ) = b - j := by rw [← hcasta, ← hcastb, hq]
      omega
    let T : Finset ℕ := SR.image qfun
    have hTsum : ∑ l ∈ SR, (1 / 400 : ℝ) ^ (2 * qfun l) = ∑ q ∈ T, (1 / 400 : ℝ) ^ (2 * q) := by
      change ∑ l ∈ SR, (1 / 400 : ℝ) ^ (2 * qfun l) = ∑ q ∈ SR.image qfun, (1 / 400 : ℝ) ^ (2 * q)
      exact (Finset.sum_image (f := fun q => (1 / 400 : ℝ) ^ (2 * q)) hqinj).symm
    have hTsub : T ⊆ Finset.Icc 1 K := by
      intro q hq; rw [Finset.mem_Icc]; rcases Finset.mem_image.mp hq with ⟨l, hl, rfl⟩
      obtain ⟨hlivs, hjlt⟩ := hmemSR l hl; constructor
      · dsimp [qfun]; have h := fan_toNat_pos_of_pos l j (by omega); omega
      · dsimp [qfun]; exact fan_cast_toNat_le (K := K) (c := c) hj hlivs hjlt
    have hTle : ∑ q ∈ T, (1 / 400 : ℝ) ^ (2 * q) ≤ ∑ q ∈ Finset.Icc 1 K, (1 / 400 : ℝ) ^ (2 * q) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hTsub; intro q hq hnot; positivity
    have hgeo : ∑ q ∈ Finset.Icc 1 K, (1 / 400 : ℝ) ^ (2 * q) ≤ 1 / 159999 := by
      have hEq : ∀ q : ℕ, (1 / 400 : ℝ) ^ (2 * q) = (1 / 160000 : ℝ) ^ q := by
        intro q; calc (1 / 400 : ℝ) ^ (2 * q) = ((1 / 400 : ℝ) ^ 2) ^ q := pow_mul (1 / 400 : ℝ) 2 q
          _ = (1 / 160000 : ℝ) ^ q := by norm_num
      calc ∑ q ∈ Finset.Icc 1 K, (1 / 400 : ℝ) ^ (2 * q) = ∑ q ∈ Finset.Icc 1 K, (1 / 160000 : ℝ) ^ q := by
            refine Finset.sum_congr rfl ?_; intro q hq; exact hEq q
        _ ≤ (1 / 160000 : ℝ) / (1 - 1 / 160000) := fan_geom_sum_le (by norm_num) (by norm_num) K
        _ = 1 / 159999 := by norm_num
    calc ∑ l ∈ SR, term l
        ≤ ∑ l ∈ SR, 32 * (1 / 400 : ℝ) ^ (2 * qfun l) := by
          refine Finset.sum_le_sum ?_; intro l hl
          obtain ⟨hlivs, hjlt⟩ := hmemSR l hl
          simpa [qfun] using fan_same_right_term_le hK hi hj hlivs hij hjlt hy0 hy1 hD (herr l hlivs)
      _ = 32 * ∑ l ∈ SR, (1 / 400 : ℝ) ^ (2 * qfun l) := by rw [Finset.mul_sum]
      _ = 32 * ∑ q ∈ T, (1 / 400 : ℝ) ^ (2 * q) := by rw [hTsum]
      _ ≤ 32 * (1 / 159999) := by apply mul_le_mul_of_nonneg_left _ (by norm_num); exact le_trans hTle hgeo
      _ = 32 / 159999 := by ring
  change ∑ l ∈ S, term l ≤ 1 / 5
  rw [hS_eq, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  have hnum : (8 : ℝ) / 799 + (8 / 799 + 32 / 159999) ≤ 1 / 5 := by norm_num
  linarith

lemma fan_same_left_grad_le {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j l : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hl : l ∈ ivs K c)
    (hij : i < j) (hli : l < i) {δ : ℝ} {y : Vec 2}
    (hy0 : |y 0| ≤ 1 / 10) (hy1 : |y 1| ≤ 1 / 10)
    (hD : ∀ m ∈ ivs K c, 1 ≤ fanChartDi K δ c m ∧ fanChartDi K δ c m ≤ 2)
    (herr : |fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)) -
      fanS K c i j l (y 0) (y 1)| ≤ 1 / 8)
    {h : Vec 2} (hh0 : |h 0| ≤ 1 / 10) (hh1 : |h 1| ≤ 1 / 10) :
    |qR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| *
      |fanSameB K δ c i j l * h 0 + fanSameC K δ c i j l * h 1| ≤
      (1 / 2) * (1 / 800 : ℝ) ^ ((i - l).toNat) := by
  have hDi := hD i hi; have hDj := hD j hj; have hDl := hD l hl
  have hres_abs : D0 * ((i - l : ℤ) : ℝ) ≤ |fanRes K δ c l (fanChart K δ c i j (y 0) (y 1))| :=
    fan_abs_ge_of_abs_sub_le herr (by have h := fanS_left_abs_ge_strong hK hi hj hl hij hli hy0 hy1; linarith)
  have hcast := fan_int_toNat_cast_eq i l (by omega)
  have hres_nat : D0 * (((i - l).toNat : ℕ) : ℝ) ≤ |fanRes K δ c l (fanChart K δ c i j (y 0) (y 1))| := by rwa [hcast]
  have hnpos : 1 ≤ (i - l).toNat := by have h := fan_toNat_pos_of_pos i l (by omega); omega
  have hq := fan_qR_tail_bound hnpos hres_nat
  have hq' : |qR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| ≤ (1 / 800 : ℝ) ^ ((i - l).toNat) := by
    have hinv : (1 / D0) ≤ 1 := by rw [div_le_one (by norm_num [D0])]; norm_num [D0]
    have hpowpos : 0 ≤ (1 / 800 : ℝ) ^ ((i - l).toNat) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hinv hpowpos
    calc |qR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| ≤ (1 / D0) * (1 / 800 : ℝ) ^ ((i - l).toNat) := hq
      _ ≤ 1 * (1 / 800 : ℝ) ^ ((i - l).toNat) := hmul
      _ = (1 / 800 : ℝ) ^ ((i - l).toNat) := by ring
  have hβ := fanBeta_left_coeff (K := K) hK hi hj hl hij hli
  have hcoeff : |fanSameB K δ c i j l| + |fanSameC K δ c i j l| ≤ 5 := by
    have hm := fanSame_coeff_abs_sum_le (Di := fanChartDi K δ c i) (Dj := fanChartDi K δ c j)
      (Dl := fanChartDi K δ c l) (β := fanBeta K c i j l)
      (by linarith [hDi.1]) (hDi.2) hDl.1 (by linarith [hDj.1]) (hDj.2)
    unfold fanSameB fanSameC
    have h1b : |1 - fanBeta K c i j l| ≤ 2 := hβ.2.1
    have hβa : |fanBeta K c i j l| ≤ 1 / 19 := hβ.1
    have hsum : |1 - fanBeta K c i j l| + |fanBeta K c i j l| ≤ 2 + 1 / 19 := by linarith
    have hcoef2 : |fanChartDi K δ c i / fanChartDi K δ c l * (1 - fanBeta K c i j l)| +
        |fanChartDi K δ c j / fanChartDi K δ c l * fanBeta K c i j l| ≤ 2 * (2 + 1 / 19) :=
      le_trans hm (mul_le_mul_of_nonneg_left hsum (by norm_num))
    have hnum : 2 * (2 + 1 / 19 : ℝ) ≤ 5 := by norm_num
    linarith
  have hlin : |fanSameB K δ c i j l * h 0 + fanSameC K δ c i j l * h 1| ≤ 1 / 2 := by
    have h1 : |fanSameB K δ c i j l * h 0| = |fanSameB K δ c i j l| * |h 0| := abs_mul _ _
    have h2 : |fanSameC K δ c i j l * h 1| = |fanSameC K δ c i j l| * |h 1| := abs_mul _ _
    have htri := abs_add_le (fanSameB K δ c i j l * h 0) (fanSameC K δ c i j l * h 1)
    rw [h1, h2] at htri
    have hb0 : |fanSameB K δ c i j l| * |h 0| ≤ |fanSameB K δ c i j l| * (1/10) := mul_le_mul_of_nonneg_left hh0 (abs_nonneg _)
    have hb1 : |fanSameC K δ c i j l| * |h 1| ≤ |fanSameC K δ c i j l| * (1/10) := mul_le_mul_of_nonneg_left hh1 (abs_nonneg _)
    nlinarith [htri, hb0, hb1, abs_nonneg (fanSameB K δ c i j l), abs_nonneg (fanSameC K δ c i j l)]
  calc |qR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| * |fanSameB K δ c i j l * h 0 + fanSameC K δ c i j l * h 1|
      ≤ (1 / 800 : ℝ) ^ ((i - l).toNat) * (1 / 2) := mul_le_mul hq' hlin (abs_nonneg _) (le_trans (abs_nonneg _) hq')
    _ = (1 / 2) * (1 / 800 : ℝ) ^ ((i - l).toNat) := by ring

lemma fan_same_mid_grad_le {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j l : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hl : l ∈ ivs K c)
    (hij : i < j) (hil : i < l) (hlj : l < j) {δ : ℝ} {y : Vec 2}
    (hy0 : |y 0| ≤ 1 / 10) (hy1 : |y 1| ≤ 1 / 10)
    (hD : ∀ m ∈ ivs K c, 1 ≤ fanChartDi K δ c m ∧ fanChartDi K δ c m ≤ 2)
    (herr : |fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)) -
      fanS K c i j l (y 0) (y 1)| ≤ 1 / 8)
    {h : Vec 2} (hh0 : |h 0| ≤ 1 / 10) (hh1 : |h 1| ≤ 1 / 10) :
    |qR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| *
      |fanSameB K δ c i j l * h 0 + fanSameC K δ c i j l * h 1| ≤
      (1 / 5) * (1 / 800 : ℝ) ^ ((l - i).toNat) := by
  have hDi := hD i hi; have hDj := hD j hj; have hDl := hD l hl
  have hres_abs : D0 * ((l - i : ℤ) : ℝ) ≤ |fanRes K δ c l (fanChart K δ c i j (y 0) (y 1))| :=
    fan_abs_ge_of_abs_sub_le herr (by have h := fanS_mid_abs_ge hK hi hj hl hij hil hlj hy0 hy1; linarith)
  have hcast := fan_int_toNat_cast_eq l i (by omega)
  have hres_nat : D0 * (((l - i).toNat : ℕ) : ℝ) ≤ |fanRes K δ c l (fanChart K δ c i j (y 0) (y 1))| := by rwa [hcast]
  have hnpos : 1 ≤ (l - i).toNat := by have h := fan_toNat_pos_of_pos l i (by omega); omega
  have hq := fan_qR_tail_bound hnpos hres_nat
  have hq' : |qR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| ≤ (1 / 800 : ℝ) ^ ((l - i).toNat) := by
    have hinv : (1 / D0) ≤ 1 := by rw [div_le_one (by norm_num [D0])]; norm_num [D0]
    have hpowpos : 0 ≤ (1 / 800 : ℝ) ^ ((l - i).toNat) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hinv hpowpos
    calc |qR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| ≤ (1 / D0) * (1 / 800 : ℝ) ^ ((l - i).toNat) := hq
      _ ≤ 1 * (1 / 800 : ℝ) ^ ((l - i).toNat) := hmul
      _ = (1 / 800 : ℝ) ^ ((l - i).toNat) := by ring
  have hβ := fanBeta_mid_coeff (K := K) hK hi hj hl hij hil hlj
  have hcoeff : |fanSameB K δ c i j l| + |fanSameC K δ c i j l| ≤ 2 := by
    have hm := fanSame_coeff_abs_sum_le (Di := fanChartDi K δ c i) (Dj := fanChartDi K δ c j)
      (Dl := fanChartDi K δ c l) (β := fanBeta K c i j l)
      (by linarith [hDi.1]) (hDi.2) hDl.1 (by linarith [hDj.1]) (hDj.2)
    unfold fanSameB fanSameC
    have hβ0 : 0 ≤ fanBeta K c i j l := hβ.1
    have hβle : fanBeta K c i j l ≤ 1 := hβ.2.1
    have hsum : |1 - fanBeta K c i j l| + |fanBeta K c i j l| = 1 := by
      have h1 : |1 - fanBeta K c i j l| = 1 - fanBeta K c i j l := abs_of_nonneg (by linarith)
      have h2 : |fanBeta K c i j l| = fanBeta K c i j l := abs_of_nonneg hβ0
      rw [h1, h2]; ring
    have hcoef2 : |fanChartDi K δ c i / fanChartDi K δ c l * (1 - fanBeta K c i j l)| +
        |fanChartDi K δ c j / fanChartDi K δ c l * fanBeta K c i j l| ≤ 2 * (1) := le_trans hm (by rw [hsum])
    linarith
  have hlin : |fanSameB K δ c i j l * h 0 + fanSameC K δ c i j l * h 1| ≤ 1 / 5 := by
    have h1 : |fanSameB K δ c i j l * h 0| = |fanSameB K δ c i j l| * |h 0| := abs_mul _ _
    have h2 : |fanSameC K δ c i j l * h 1| = |fanSameC K δ c i j l| * |h 1| := abs_mul _ _
    have htri := abs_add_le (fanSameB K δ c i j l * h 0) (fanSameC K δ c i j l * h 1)
    rw [h1, h2] at htri
    have hb0 : |fanSameB K δ c i j l| * |h 0| ≤ |fanSameB K δ c i j l| * (1/10) := mul_le_mul_of_nonneg_left hh0 (abs_nonneg _)
    have hb1 : |fanSameC K δ c i j l| * |h 1| ≤ |fanSameC K δ c i j l| * (1/10) := mul_le_mul_of_nonneg_left hh1 (abs_nonneg _)
    nlinarith [htri, hb0, hb1, abs_nonneg (fanSameB K δ c i j l), abs_nonneg (fanSameC K δ c i j l), hcoeff]
  calc |qR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| * |fanSameB K δ c i j l * h 0 + fanSameC K δ c i j l * h 1|
      ≤ (1 / 800 : ℝ) ^ ((l - i).toNat) * (1 / 5) := mul_le_mul hq' hlin (abs_nonneg _) (le_trans (abs_nonneg _) hq')
    _ = (1 / 5) * (1 / 800 : ℝ) ^ ((l - i).toNat) := by ring

lemma fan_same_right_grad_le {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j l : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hl : l ∈ ivs K c)
    (hij : i < j) (hjl : j < l) {δ : ℝ} {y : Vec 2}
    (hy0 : |y 0| ≤ 1 / 10) (hy1 : |y 1| ≤ 1 / 10)
    (hD : ∀ m ∈ ivs K c, 1 ≤ fanChartDi K δ c m ∧ fanChartDi K δ c m ≤ 2)
    (herr : |fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)) -
      fanS K c i j l (y 0) (y 1)| ≤ 1 / 8)
    {h : Vec 2} (hh0 : |h 0| ≤ 1 / 10) (hh1 : |h 1| ≤ 1 / 10) :
    |qR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| *
      |fanSameB K δ c i j l * h 0 + fanSameC K δ c i j l * h 1| ≤
      (4 / 5) * (1 / 400 : ℝ) ^ (2 * ((l - j).toNat)) := by
  have hDi := hD i hi; have hDj := hD j hj; have hDl := hD l hl
  have hqpos : 1 ≤ (l - j).toNat := by have h := fan_toNat_pos_of_pos l j (by omega); omega
  let N0 : ℕ := 20 * K
  have hN20 : 20 ≤ N0 := by dsimp [N0]; omega
  have hNcast : ((N0 : ℕ) : ℝ) = 20 * (K : ℝ) := by dsimp [N0]; push_cast; ring
  let q : ℕ := (l - j).toNat
  let n : ℕ := N0 ^ q
  have hnpos : 1 ≤ n := by dsimp [n]; exact Nat.one_le_pow q N0 (by omega)
  have hEcast : ((20 : ℝ) * (K : ℝ)) ^ ((l - j).toNat) = (n : ℝ) := by
    dsimp [q, n]; rw [← hNcast]; exact fan_cast_pow_real N0 ((l - j).toNat)
  have hres_abs : D0 * ((20 * (K : ℝ)) ^ ((l - j).toNat)) ≤
      |fanRes K δ c l (fanChart K δ c i j (y 0) (y 1))| :=
    fan_abs_ge_of_abs_sub_le herr (by have h := fanS_right_abs_ge hK hi hj hl hij hjl hy0 hy1; linarith)
  have hres_nat : D0 * (n : ℝ) ≤ |fanRes K δ c l (fanChart K δ c i j (y 0) (y 1))| := by rwa [hEcast] at hres_abs
  have hqR := fan_qR_tail_bound hnpos hres_nat
  have hq' : |qR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| ≤ (1 / 800 : ℝ) ^ n := by
    have hinv : (1 / D0) ≤ 1 := by rw [div_le_one (by norm_num [D0])]; norm_num [D0]
    have hpowpos : 0 ≤ (1 / 800 : ℝ) ^ n := by positivity
    have hmul := mul_le_mul_of_nonneg_right hinv hpowpos
    calc |qR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| ≤ (1 / D0) * (1 / 800 : ℝ) ^ n := hqR
      _ ≤ 1 * (1 / 800 : ℝ) ^ n := hmul
      _ = (1 / 800 : ℝ) ^ n := by ring
  have hβ := fanBeta_right_coeff (K := K) hK hi hj hl hij hjl
  let E : ℝ := (20 * (K : ℝ)) ^ ((l - j).toNat)
  have hE1 : 1 ≤ E := hβ.1
  have hcoeff : |fanSameB K δ c i j l| + |fanSameC K δ c i j l| ≤ 8 * E := by
    have hm := fanSame_coeff_abs_sum_le (Di := fanChartDi K δ c i) (Dj := fanChartDi K δ c j)
      (Dl := fanChartDi K δ c l) (β := fanBeta K c i j l)
      (by linarith [hDi.1]) (hDi.2) hDl.1 (by linarith [hDj.1]) (hDj.2)
    unfold fanSameB fanSameC
    have hsum := hβ.2.2.2.1
    have hcoef2 : |fanChartDi K δ c i / fanChartDi K δ c l * (1 - fanBeta K c i j l)| +
        |fanChartDi K δ c j / fanChartDi K δ c l * fanBeta K c i j l| ≤ 2 * (4 * E) :=
      le_trans hm (mul_le_mul_of_nonneg_left hsum (by norm_num))
    dsimp [E] at hE1 hcoef2 ⊢; linarith
  have hlin : |fanSameB K δ c i j l * h 0 + fanSameC K δ c i j l * h 1| ≤ 4 * E / 5 := by
    have h1 : |fanSameB K δ c i j l * h 0| = |fanSameB K δ c i j l| * |h 0| := abs_mul _ _
    have h2 : |fanSameC K δ c i j l * h 1| = |fanSameC K δ c i j l| * |h 1| := abs_mul _ _
    have htri := abs_add_le (fanSameB K δ c i j l * h 0) (fanSameC K δ c i j l * h 1)
    rw [h1, h2] at htri
    have hb0 : |fanSameB K δ c i j l| * |h 0| ≤ |fanSameB K δ c i j l| * (1/10) := mul_le_mul_of_nonneg_left hh0 (abs_nonneg _)
    have hb1 : |fanSameC K δ c i j l| * |h 1| ≤ |fanSameC K δ c i j l| * (1/10) := mul_le_mul_of_nonneg_left hh1 (abs_nonneg _)
    nlinarith [htri, hb0, hb1, abs_nonneg (fanSameB K δ c i j l), abs_nonneg (fanSameC K δ c i j l), hcoeff]
  have hEbound := fan_right_E_sq_mul_le (N := N0) hN20 hqpos
  have hEbound' : (E ^ 2) * (1 / 800 : ℝ) ^ n ≤ (1 / 400 : ℝ) ^ (2 * ((l - j).toNat)) := by
    have hEq : E = ((N0 : ℝ) ^ q) := by dsimp [E, q]; rw [hNcast]
    have hnEq : n = N0 ^ q := rfl
    rw [hEq, hnEq]; exact hEbound
  have hEr : E * (1 / 800 : ℝ) ^ n ≤ (1 / 400 : ℝ) ^ (2 * ((l - j).toNat)) := by
    have hE2 : E * (1 / 800 : ℝ) ^ n ≤ (E ^ 2) * (1 / 800 : ℝ) ^ n := by
      have hnn : 0 ≤ (1 / 800 : ℝ) ^ n := by positivity
      have h1 : E ≤ E ^ 2 := by nlinarith [hE1]
      exact mul_le_mul_of_nonneg_right h1 hnn
    exact le_trans hE2 hEbound'
  calc |qR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| * |fanSameB K δ c i j l * h 0 + fanSameC K δ c i j l * h 1|
      ≤ (1 / 800 : ℝ) ^ n * (4 * E / 5) := mul_le_mul hq' hlin (abs_nonneg _) (le_trans (abs_nonneg _) hq')
    _ = (4 / 5) * (E * (1 / 800 : ℝ) ^ n) := by ring
    _ ≤ (4 / 5) * (1 / 400 : ℝ) ^ (2 * ((l - j).toNat)) := by apply mul_le_mul_of_nonneg_left hEr (by norm_num)

lemma fan_same_tail_grad_le {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hij : i < j)
    {δ : ℝ} {y : Vec 2} (hy0 : |y 0| ≤ 1 / 10) (hy1 : |y 1| ≤ 1 / 10)
    (hD : ∀ m ∈ ivs K c, 1 ≤ fanChartDi K δ c m ∧ fanChartDi K δ c m ≤ 2)
    (herr : ∀ l ∈ ivs K c, |fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)) -
      fanS K c i j l (y 0) (y 1)| ≤ 1 / 8)
    {h : Vec 2} (hh0 : |h 0| ≤ 1 / 10) (hh1 : |h 1| ≤ 1 / 10) :
    ∑ l ∈ (ivs K c).filter (fun l => l ≠ i ∧ l ≠ j),
      |qR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| *
        |fanSameB K δ c i j l * h 0 + fanSameC K δ c i j l * h 1| ≤ 1 / 1000 := by
  classical
  let term : ℤ → ℝ := fun l =>
    |qR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| *
      |fanSameB K δ c i j l * h 0 + fanSameC K δ c i j l * h 1|
  let S : Finset ℤ := (ivs K c).filter (fun l => l ≠ i ∧ l ≠ j)
  let SL : Finset ℤ := S.filter (fun l => l < i)
  let SM : Finset ℤ := S.filter (fun l => i < l ∧ l < j)
  let SR : Finset ℤ := S.filter (fun l => j < l)
  have hS_eq : S = SL ∪ (SM ∪ SR) := by
    ext l; simp only [SL, SM, SR, S, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hl, hne⟩
      rcases lt_trichotomy l i with hli | hli | hli
      · exact Or.inl ⟨⟨hl, hne⟩, hli⟩
      · subst hli; exact absurd rfl hne.1
      · rcases lt_trichotomy l j with hlj | hlj | hlj
        · exact Or.inr (Or.inl ⟨⟨hl, hne⟩, hli, hlj⟩)
        · subst hlj; exact absurd rfl hne.2
        · exact Or.inr (Or.inr ⟨⟨hl, hne⟩, hlj⟩)
    · intro hh; rcases hh with hh | hh | hh
      · rcases hh with ⟨⟨hl, hne⟩, hli⟩; exact ⟨hl, hne⟩
      · rcases hh with ⟨⟨hl, hne⟩, hli, hlj⟩; exact ⟨hl, hne⟩
      · rcases hh with ⟨⟨hl, hne⟩, hlj⟩; exact ⟨hl, hne⟩
  have hdisj1 : Disjoint SL (SM ∪ SR) := by
    rw [Finset.disjoint_left]; intro l hl h2
    simp only [SL, SM, SR, S, Finset.mem_filter, Finset.mem_union] at hl h2
    rcases h2 with h2 | h2 <;> omega
  have hdisj2 : Disjoint SM SR := by
    rw [Finset.disjoint_left]; intro l hl h2
    simp only [SM, SR, S, Finset.mem_filter] at hl h2; omega
  have hmemSL : ∀ l ∈ SL, l ∈ ivs K c ∧ l < i := by
    intro l hl; simp only [SL, S, Finset.mem_filter] at hl; exact ⟨hl.1.1, hl.2⟩
  have hmemSM : ∀ l ∈ SM, l ∈ ivs K c ∧ i < l ∧ l < j := by
    intro l hl; simp only [SM, S, Finset.mem_filter] at hl; exact ⟨hl.1.1, hl.2.1, hl.2.2⟩
  have hmemSR : ∀ l ∈ SR, l ∈ ivs K c ∧ j < l := by
    intro l hl; simp only [SR, S, Finset.mem_filter] at hl; exact ⟨hl.1.1, hl.2⟩
  have hL : ∑ l ∈ SL, term l ≤ 1 / (2 * 799) := by
    calc ∑ l ∈ SL, term l
        ≤ ∑ l ∈ SL, (1/2) * (1 / 800 : ℝ) ^ ((i - l).toNat) := by
          refine Finset.sum_le_sum ?_; intro l hl
          obtain ⟨hlivs, hli⟩ := hmemSL l hl
          exact fan_same_left_grad_le hK hi hj hlivs hij hli hy0 hy1 hD (herr l hlivs) hh0 hh1
      _ = (1/2) * ∑ l ∈ SL, (1 / 800 : ℝ) ^ ((i - l).toNat) := by rw [Finset.mul_sum]
      _ ≤ (1/2) * (1 / 799) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          refine fan_sum_rpow_le (S := SL) (e := fun l => (i - l).toNat) (N := K) ?_ ?_ ?_
          · intro a ha b hb hab
            have ha' : a ∈ SL := ha; have hb' : b ∈ SL := hb
            obtain ⟨haivs, hali⟩ := hmemSL a ha'
            obtain ⟨hbivs, hbli⟩ := hmemSL b hb'
            have hcasta : (((i - a).toNat : ℤ)) = i - a := Int.toNat_of_nonneg (by omega)
            have hcastb : (((i - b).toNat : ℤ)) = i - b := Int.toNat_of_nonneg (by omega)
            have hab' : (i - a).toNat = (i - b).toNat := hab
            have hZ : (i - a : ℤ) = i - b := by rw [← hcasta, ← hcastb, hab']
            omega
          · intro l hl; obtain ⟨hlivs, hli⟩ := hmemSL l hl; exact fan_toNat_pos_of_pos i l (by omega)
          · intro l hl; obtain ⟨hlivs, hli⟩ := hmemSL l hl
            exact fan_cast_toNat_le (K := K) (c := c) hlivs hi (by omega)
      _ = 1 / (2 * 799) := by ring
  have hM : ∑ l ∈ SM, term l ≤ 1 / (5 * 799) := by
    calc ∑ l ∈ SM, term l
        ≤ ∑ l ∈ SM, (1/5) * (1 / 800 : ℝ) ^ ((l - i).toNat) := by
          refine Finset.sum_le_sum ?_; intro l hl
          obtain ⟨hlivs, hil, hlj⟩ := hmemSM l hl
          exact fan_same_mid_grad_le hK hi hj hlivs hij hil hlj hy0 hy1 hD (herr l hlivs) hh0 hh1
      _ = (1/5) * ∑ l ∈ SM, (1 / 800 : ℝ) ^ ((l - i).toNat) := by rw [Finset.mul_sum]
      _ ≤ (1/5) * (1 / 799) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          refine fan_sum_rpow_le (S := SM) (e := fun l => (l - i).toNat) (N := K) ?_ ?_ ?_
          · intro a ha b hb hab
            have ha' : a ∈ SM := ha; have hb' : b ∈ SM := hb
            obtain ⟨haivs, hali, haj⟩ := hmemSM a ha'
            obtain ⟨hbivs, hbli, hbj⟩ := hmemSM b hb'
            have hcasta : (((a - i).toNat : ℤ)) = a - i := Int.toNat_of_nonneg (by omega)
            have hcastb : (((b - i).toNat : ℤ)) = b - i := Int.toNat_of_nonneg (by omega)
            have hab' : (a - i).toNat = (b - i).toNat := hab
            have hZ : (a - i : ℤ) = b - i := by rw [← hcasta, ← hcastb, hab']
            omega
          · intro l hl; obtain ⟨hlivs, hil, hlj⟩ := hmemSM l hl; exact fan_toNat_pos_of_pos l i (by omega)
          · intro l hl; obtain ⟨hlivs, hil, hlj⟩ := hmemSM l hl
            exact fan_cast_toNat_le (K := K) (c := c) hi hlivs (by omega)
      _ = 1 / (5 * 799) := by ring
  have hR : ∑ l ∈ SR, term l ≤ 4 / (5 * 159999) := by
    let qfun : ℤ → ℕ := fun l => (l - j).toNat
    have hqinj : Set.InjOn qfun (SR : Set ℤ) := by
      intro a ha b hb hab
      have ha' : a ∈ SR := ha; have hb' : b ∈ SR := hb
      obtain ⟨haivs, haj⟩ := hmemSR a ha'
      obtain ⟨hbivs, hbj⟩ := hmemSR b hb'
      have hcasta : ((qfun a : ℕ) : ℤ) = a - j := by dsimp [qfun]; exact Int.toNat_of_nonneg (by omega)
      have hcastb : ((qfun b : ℕ) : ℤ) = b - j := by dsimp [qfun]; exact Int.toNat_of_nonneg (by omega)
      have hq : qfun a = qfun b := hab
      have hZ : (a - j : ℤ) = b - j := by rw [← hcasta, ← hcastb, hq]
      omega
    let T : Finset ℕ := SR.image qfun
    have hTsum : ∑ l ∈ SR, (1 / 400 : ℝ) ^ (2 * qfun l) = ∑ q ∈ T, (1 / 400 : ℝ) ^ (2 * q) := by
      change ∑ l ∈ SR, (1 / 400 : ℝ) ^ (2 * qfun l) = ∑ q ∈ SR.image qfun, (1 / 400 : ℝ) ^ (2 * q)
      exact (Finset.sum_image (f := fun q => (1 / 400 : ℝ) ^ (2 * q)) hqinj).symm
    have hTsub : T ⊆ Finset.Icc 1 K := by
      intro q hq; rw [Finset.mem_Icc]; rcases Finset.mem_image.mp hq with ⟨l, hl, rfl⟩
      obtain ⟨hlivs, hjlt⟩ := hmemSR l hl; constructor
      · dsimp [qfun]; have h := fan_toNat_pos_of_pos l j (by omega); omega
      · dsimp [qfun]; exact fan_cast_toNat_le (K := K) (c := c) hj hlivs hjlt
    have hTle : ∑ q ∈ T, (1 / 400 : ℝ) ^ (2 * q) ≤ ∑ q ∈ Finset.Icc 1 K, (1 / 400 : ℝ) ^ (2 * q) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hTsub; intro q hq hnot; positivity
    have hgeo : ∑ q ∈ Finset.Icc 1 K, (1 / 400 : ℝ) ^ (2 * q) ≤ 1 / 159999 := by
      have hEq : ∀ q : ℕ, (1 / 400 : ℝ) ^ (2 * q) = (1 / 160000 : ℝ) ^ q := by
        intro q; calc (1 / 400 : ℝ) ^ (2 * q) = ((1 / 400 : ℝ) ^ 2) ^ q := pow_mul (1 / 400 : ℝ) 2 q
          _ = (1 / 160000 : ℝ) ^ q := by norm_num
      calc ∑ q ∈ Finset.Icc 1 K, (1 / 400 : ℝ) ^ (2 * q) = ∑ q ∈ Finset.Icc 1 K, (1 / 160000 : ℝ) ^ q := by
            refine Finset.sum_congr rfl ?_; intro q hq; exact hEq q
        _ ≤ (1 / 160000 : ℝ) / (1 - 1 / 160000) := fan_geom_sum_le (by norm_num) (by norm_num) K
        _ = 1 / 159999 := by norm_num
    calc ∑ l ∈ SR, term l
        ≤ ∑ l ∈ SR, (4/5) * (1 / 400 : ℝ) ^ (2 * qfun l) := by
          refine Finset.sum_le_sum ?_; intro l hl
          obtain ⟨hlivs, hjlt⟩ := hmemSR l hl
          simpa [qfun] using fan_same_right_grad_le hK hi hj hlivs hij hjlt hy0 hy1 hD (herr l hlivs) hh0 hh1
      _ = (4/5) * ∑ l ∈ SR, (1 / 400 : ℝ) ^ (2 * qfun l) := by rw [Finset.mul_sum]
      _ = (4/5) * ∑ q ∈ T, (1 / 400 : ℝ) ^ (2 * q) := by rw [hTsum]
      _ ≤ (4/5) * (1 / 159999) := by apply mul_le_mul_of_nonneg_left _ (by norm_num); exact le_trans hTle hgeo
      _ = 4 / (5 * 159999) := by ring
  change ∑ l ∈ S, term l ≤ 1 / 1000
  rw [hS_eq, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  have hnum : (1 : ℝ) / (2 * 799) + (1 / (5 * 799) + 4 / (5 * 159999)) ≤ 1 / 1000 := by norm_num
  linarith

noncomputable def fanChartDeltaZ (K : ℕ) (δ : ℝ) (c : Fin 3) (i j : ℤ) (y : Vec 2) : ℝ :=
  ((ridgeOff c j - ridgeOff c i) + y 1 * fanChartDi K δ c j - y 0 * fanChartDi K δ c i) /
    (fanAlpha K c j - fanAlpha K c i)

noncomputable def fanChartW (K : ℕ) (δ : ℝ) (c : Fin 3) (i j : ℤ) (y : Vec 2) : ℝ :=
  ridgeOff c i + y 0 * fanChartDi K δ c i - fanAlpha K c i * fanChartDeltaZ K δ c i j y

noncomputable def fanChartDeltaX (K : ℕ) (δ : ℝ) (c : Fin 3) (i j : ℤ) (y : Vec 2) : Vec 2 :=
  (δ * fanChartW K δ c i j y) • dirn c + fanChartDeltaZ K δ c i j y • dirt c

noncomputable def fanOtherDeltaRes (K : ℕ) (δ : ℝ) (c : Fin 3) (i j : ℤ) (c' : Fin 3)
    (l : ℤ) (y : Vec 2) : ℝ :=
  (fanLam K δ c' l (fanChartDeltaX K δ c i j y) - δ * ridgeOff c' l) / fanChartDi K δ c' l

noncomputable def fanBox : Set (Vec 2) :=
  Set.univ.pi (fun _ : Fin 2 => Set.Icc (-(1 / 10)) (1 / 10))

lemma fanBox_abs_le {y : Vec 2} (hy : y ∈ fanBox) : |y 0| ≤ 1 / 10 ∧ |y 1| ≤ 1 / 10 := by
  constructor
  · have h := hy (i := (0 : Fin 2)) (by simp)
    exact abs_le.mpr ⟨by linarith [h.1], h.2⟩
  · have h := hy (i := (1 : Fin 2)) (by simp)
    exact abs_le.mpr ⟨by linarith [h.1], h.2⟩

lemma fanChartDeltaX_eq (K : ℕ) (δ : ℝ) (c : Fin 3) (i j : ℤ)
    (hδ : δ ≠ 0) (hΔ : fanAlpha K c j - fanAlpha K c i ≠ 0) (y : Vec 2) :
    fanChartDeltaX K δ c i j y = δ • fanChart K δ c i j (y 0) (y 1) := by
  funext kk
  simp only [fanChartDeltaX, fanChartW, fanChartDeltaZ, fanChart, fanChartDi, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul]
  field_simp [hδ, hΔ]

lemma fanOtherDeltaRes_eq (K : ℕ) (δ : ℝ) (c : Fin 3) (i j : ℤ) (c' : Fin 3)
    (l : ℤ) (hδ : δ ≠ 0) (hΔ : fanAlpha K c j - fanAlpha K c i ≠ 0) (y : Vec 2) :
    fanOtherDeltaRes K δ c i j c' l y =
      δ * fanRes K δ c' l (fanChart K δ c i j (y 0) (y 1)) := by
  unfold fanOtherDeltaRes fanRes
  rw [fanChartDeltaX_eq K δ c i j hδ hΔ y, map_smul, smul_eq_mul, fanLam_apply]
  have hDne : Real.sqrt (1 + (δ * fanAlpha K c' l) ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  unfold fanChartDi at hDne ⊢
  field_simp [hDne]

lemma continuous_fanOtherDeltaRes (K : ℕ) (c : Fin 3) (i j : ℤ) (c' : Fin 3) (l : ℤ)
    (hΔ : fanAlpha K c j - fanAlpha K c i ≠ 0) :
    Continuous (fun z : ℝ × Vec 2 => fanOtherDeltaRes K z.1 c i j c' l z.2) := by
  have hDcont : Continuous (fun z : ℝ × Vec 2 => fanChartDi K z.1 c' l) := by
    unfold fanChartDi; fun_prop
  have hNcont : Continuous (fun z : ℝ × Vec 2 =>
      fanLam K z.1 c' l (fanChartDeltaX K z.1 c i j z.2) - z.1 * ridgeOff c' l) := by
    simp only [fanLam_apply, fanChartDeltaX, fanChartW, fanChartDeltaZ, fanChartDi,
      dot2, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  rw [show (fun z : ℝ × Vec 2 => fanOtherDeltaRes K z.1 c i j c' l z.2) =
      fun z : ℝ × Vec 2 =>
        (fanLam K z.1 c' l (fanChartDeltaX K z.1 c i j z.2) - z.1 * ridgeOff c' l) /
          fanChartDi K z.1 c' l from rfl]
  exact hNcont.div hDcont (fun z => ne_of_gt (fanChartDi_pos K z.1 c' l))

lemma fanOtherDeltaRes_zero (K : ℕ) (c : Fin 3) (i j : ℤ) (c' : Fin 3) (l : ℤ) (y : Vec 2) :
    fanOtherDeltaRes K 0 c i j c' l y =
      fanChartDeltaZ K 0 c i j y * dot2 (dirn c') (dirt c) := by
  have hdx : fanChartDeltaX K 0 c i j y = fanChartDeltaZ K 0 c i j y • dirt c := by
    unfold fanChartDeltaX; simp
  unfold fanOtherDeltaRes
  rw [hdx, fanLam_apply, fan_dot2_smul_right]
  simp [fanChartDi]

lemma fanOtherDeltaRes_zero_abs_ge {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hij : i < j)
    (c' : Fin 3) (hc : c' ≠ c) (l : ℤ) (y : Vec 2) (hy : y ∈ fanBox) :
    (13 / (5 * (20 * (K : ℝ)) ^ K)) ≤ |fanOtherDeltaRes K 0 c i j c' l y| := by
  have hyabs := (show |y 0| ≤ 1 / 10 ∧ |y 1| ≤ 1 / 10 from by
    constructor
    · have h := hy (i := (0 : Fin 2)) (by simp)
      exact abs_le.mpr ⟨by linarith [h.1], h.2⟩
    · have h := hy (i := (1 : Fin 2)) (by simp)
      exact abs_le.mpr ⟨by linarith [h.1], h.2⟩)
  obtain ⟨hy0, hy1⟩ := hyabs
  have hΔpos : 0 < fanAlpha K c j - fanAlpha K c i := fanDelta_pos hK hi hj hij
  have hΔle : fanAlpha K c j - fanAlpha K c i ≤ (20 * (K : ℝ)) ^ K :=
    fanDelta_le_pow_K hK hi hj hij
  have hoff := fan_ridgeOff_sub c j i
  have hzexpr : fanChartDeltaZ K 0 c i j y =
      (L0 * ((j - i : ℤ) : ℝ) + y 1 - y 0) / (fanAlpha K c j - fanAlpha K c i) := by
    unfold fanChartDeltaZ fanChartDi
    rw [hoff]; simp
  have hji1 : (1 : ℝ) ≤ ((j - i : ℤ) : ℝ) := by
    have h : (1 : ℤ) ≤ j - i := by omega
    exact_mod_cast h
  have hL0pos : (0 : ℝ) < L0 := by norm_num [L0]
  have hyabs2 : |y 1 - y 0| ≤ 1 / 5 := by
    have h2 : |y 1 - y 0| ≤ |y 1| + |y 0| := abs_sub _ _
    linarith [hy0, hy1]
  have hnum_low : (26 / 5 : ℝ) ≤ L0 * ((j - i : ℤ) : ℝ) + y 1 - y 0 := by
    have hL0ji : L0 ≤ L0 * ((j - i : ℤ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hji1 (le_of_lt hL0pos)
      simpa using this
    have hy_lo : -(1 / 5 : ℝ) ≤ y 1 - y 0 := by
      have := (abs_le.mp hyabs2).1
      linarith
    unfold L0 at hL0ji ⊢
    linarith
  have hnum_pos : 0 < L0 * ((j - i : ℤ) : ℝ) + y 1 - y 0 := by linarith
  have hnum_abs : (26 / 5 : ℝ) ≤ |L0 * ((j - i : ℤ) : ℝ) + y 1 - y 0| := by
    rw [abs_of_pos hnum_pos]; exact hnum_low
  have hdz_abs : (26 / 5) / ((20 * (K : ℝ)) ^ K) ≤ |fanChartDeltaZ K 0 c i j y| := by
    rw [hzexpr, abs_div, abs_of_pos hΔpos, div_eq_mul_inv]
    have hMpos : 0 < (20 * (K : ℝ)) ^ K := by
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hB : 0 < 20 * (K : ℝ) := by linarith
      exact pow_pos hB K
    have hinv : ((20 * (K : ℝ)) ^ K)⁻¹ ≤ (fanAlpha K c j - fanAlpha K c i)⁻¹ :=
      inv_anti₀ hΔpos hΔle
    have h1 : (26 / 5) * ((20 * (K : ℝ)) ^ K)⁻¹ ≤
        |L0 * ((j - i : ℤ) : ℝ) + y 1 - y 0| * ((20 * (K : ℝ)) ^ K)⁻¹ :=
      mul_le_mul_of_nonneg_right hnum_abs (by positivity)
    have h2 : |L0 * ((j - i : ℤ) : ℝ) + y 1 - y 0| * ((20 * (K : ℝ)) ^ K)⁻¹ ≤
        |L0 * ((j - i : ℤ) : ℝ) + y 1 - y 0| * (fanAlpha K c j - fanAlpha K c i)⁻¹ :=
      mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
    calc (26 / 5) * ((20 * (K : ℝ)) ^ K)⁻¹ ≤
        |L0 * ((j - i : ℤ) : ℝ) + y 1 - y 0| * ((20 * (K : ℝ)) ^ K)⁻¹ := h1
      _ ≤ |L0 * ((j - i : ℤ) : ℝ) + y 1 - y 0| * (fanAlpha K c j - fanAlpha K c i)⁻¹ := h2
  have hBge := fan_other_dot_ge_half c c' hc
  rw [fanOtherDeltaRes_zero, abs_mul]
  have h1 : (26 / 5) / ((20 * (K : ℝ)) ^ K) * (1 / 2) ≤
      |fanChartDeltaZ K 0 c i j y| * |dot2 (dirn c') (dirt c)| :=
    mul_le_mul hdz_abs hBge (by norm_num) (abs_nonneg _)
  have h2 : (26 / 5) / ((20 * (K : ℝ)) ^ K) * (1 / 2) =
      13 / (5 * (20 * (K : ℝ)) ^ K) := by field_simp; ring
  linarith

lemma fanOtherL_eq_deltaRes (K : ℕ) (δ : ℝ) (c : Fin 3) (i j : ℤ) (c' : Fin 3) (l : ℤ)
    (hδ : δ ≠ 0) (hΔ : fanAlpha K c j - fanAlpha K c i ≠ 0) (h : Vec 2) :
    fanOtherL K δ c i j c' l h =
      (fanOtherDeltaRes K δ c i j c' l h -
        fanOtherDeltaRes K δ c i j c' l (0 : Vec 2)) / δ := by
  rw [fanOtherDeltaRes_eq K δ c i j c' l hδ hΔ h,
      fanOtherDeltaRes_eq K δ c i j c' l hδ hΔ (0 : Vec 2),
      fanOtherRes_eq K δ c i j c' l hδ hΔ h,
      fanOtherRes_eq K δ c i j c' l hδ hΔ (0 : Vec 2)]
  have hL0 : fanOtherL K δ c i j c' l (0 : Vec 2) = 0 := map_zero _
  rw [hL0]; field_simp [hδ]; ring

lemma fan_uniform_lower_of_continuous
    (g : ℝ → Vec 2 → ℝ) (hg : Continuous (fun z : ℝ × Vec 2 => g z.1 z.2))
    {m : ℝ} (hm : 0 < m) (h0 : ∀ y ∈ fanBox, m ≤ |g 0 y|) :
    ∃ δ1 > 0, ∀ δ : ℝ, 0 ≤ δ → δ < δ1 → ∀ y ∈ fanBox, m / 2 ≤ |g δ y| := by
  let Kset : Set (ℝ × Vec 2) := Metric.closedBall (0 : ℝ) 1 ×ˢ fanBox
  have hboxcompact : IsCompact fanBox := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hKcompact : IsCompact Kset := (isCompact_closedBall (0 : ℝ) 1).prod hboxcompact
  have huc : UniformContinuousOn (fun z : ℝ × Vec 2 => g z.1 z.2) Kset :=
    hKcompact.uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨ε, hεpos, hε⟩ := huc (m / 2) (by linarith)
  let δ1 : ℝ := min ε 1
  have hδ1 : 0 < δ1 := lt_min hεpos one_pos
  refine ⟨δ1, hδ1, ?_⟩
  intro δ hδ0 hδlt y hy
  have hδleε : δ < ε := lt_of_lt_of_le hδlt (min_le_left ε 1)
  have hδle1 : δ < 1 := lt_of_lt_of_le hδlt (min_le_right ε 1)
  have hz1 : (δ, y) ∈ Kset := by
    refine ⟨?_, hy⟩
    rw [Metric.mem_closedBall, Real.dist_eq]; change |δ - 0| ≤ 1
    rw [sub_zero, abs_of_nonneg hδ0]; linarith
  have hz0 : ((0 : ℝ), y) ∈ Kset := by
    refine ⟨?_, hy⟩; rw [Metric.mem_closedBall]; simp
  have hdistlt : dist (δ, y) ((0 : ℝ), y) < ε := by
    rw [Prod.dist_eq]
    have h1 : dist δ 0 < ε := by rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ0]; exact hδleε
    have h2 : dist y y < ε := by rw [dist_self]; exact hεpos
    exact max_lt h1 h2
  have hclose := hε (δ, y) hz1 ((0 : ℝ), y) hz0 hdistlt
  rw [Real.dist_eq] at hclose
  have h0y := h0 y hy
  have htri : |g 0 y| ≤ |g δ y| + |g δ y - g 0 y| := by
    have h := abs_add_le (g δ y) (g 0 y - g δ y)
    have hsum : g δ y + (g 0 y - g δ y) = g 0 y := by ring
    rw [hsum, abs_sub_comm (g 0 y) (g δ y)] at h; exact h
  linarith [h0y, htri, hclose, abs_nonneg (g δ y)]

lemma fan_uniform_abs_bound (g : ℝ → Vec 2 → ℝ)
    (hg : Continuous (fun z : ℝ × Vec 2 => g z.1 z.2)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ δ ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ fanBox, |g δ y| ≤ B := by
  let Kset : Set (ℝ × Vec 2) := Set.Icc (0 : ℝ) 1 ×ˢ fanBox
  have hboxcompact : IsCompact fanBox := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hKcompact : IsCompact Kset :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).prod hboxcompact
  obtain ⟨C, hC⟩ := hKcompact.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro δ hδ y hy
  have hmem : (δ, y) ∈ Kset := ⟨hδ, hy⟩
  have h := hC (δ, y) hmem
  rw [Real.norm_eq_abs] at h
  exact le_trans h (le_max_left _ _)

lemma fan_interval_abs_bound (f : ℝ → ℝ) (hf : Continuous f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ δ ∈ Set.Icc (0 : ℝ) 1, |f δ| ≤ B := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro δ hδ
  have h := hC δ hδ
  rw [Real.norm_eq_abs] at h
  exact le_trans h (le_max_left _ _)

lemma fan_uniform_zero_of_continuous (g : ℝ → Vec 2 → ℝ)
    (hg : Continuous (fun z : ℝ × Vec 2 => g z.1 z.2))
    (h0 : ∀ y ∈ fanBox, g 0 y = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ1 > 0, ∀ δ : ℝ, 0 ≤ δ → δ < δ1 → ∀ y ∈ fanBox, |g δ y| ≤ ε := by
  let Kset : Set (ℝ × Vec 2) := Metric.closedBall (0 : ℝ) 1 ×ˢ fanBox
  have hboxcompact : IsCompact fanBox := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hKcompact : IsCompact Kset := (isCompact_closedBall (0 : ℝ) 1).prod hboxcompact
  have huc : UniformContinuousOn (fun z : ℝ × Vec 2 => g z.1 z.2) Kset :=
    hKcompact.uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨ε0, hε0pos, hε0⟩ := huc ε hε
  let δ1 : ℝ := min ε0 1
  have hδ1 : 0 < δ1 := lt_min hε0pos one_pos
  refine ⟨δ1, hδ1, ?_⟩
  intro δ hδ0 hδlt y hy
  have hδε : δ < ε0 := lt_of_lt_of_le hδlt (min_le_left ε0 1)
  have hδle1 : δ < 1 := lt_of_lt_of_le hδlt (min_le_right ε0 1)
  have hz1 : (δ, y) ∈ Kset := by
    refine ⟨?_, hy⟩
    rw [Metric.mem_closedBall, Real.dist_eq]; change |δ - 0| ≤ 1
    rw [sub_zero, abs_of_nonneg hδ0]; linarith
  have hz0 : ((0 : ℝ), y) ∈ Kset := by
    refine ⟨?_, hy⟩; rw [Metric.mem_closedBall]; simp
  have hdistlt : dist (δ, y) ((0 : ℝ), y) < ε0 := by
    rw [Prod.dist_eq]
    have h1 : dist δ 0 < ε0 := by rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ0]; exact hδε
    have h2 : dist y y < ε0 := by rw [dist_self]; exact hε0pos
    exact max_lt h1 h2
  have hclose := hε0 (δ, y) hz1 ((0 : ℝ), y) hz0 hdistlt
  rw [Real.dist_eq, h0 y hy, sub_zero] at hclose
  exact le_of_lt hclose

lemma fan_exp_decay_poly (A : ℝ) (hA : 0 < A) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ0 > 0, ∀ δ : ℝ, 0 < δ → δ < δ0 →
      (1 / δ) ^ m * Real.exp (-(A / δ) ^ 2 / 2) ≤ ε := by
  let N : ℕ := m + 1
  let C : ℝ := (N.factorial : ℝ) / (A ^ 2 / 2) ^ N
  have hCpos : 0 < C := by
    have hfac : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    have hbase : 0 < A ^ 2 / 2 := by positivity
    have hpow : 0 < (A ^ 2 / 2) ^ N := pow_pos hbase N
    dsimp [C]; positivity
  let δ0 : ℝ := min 1 (ε / (C + 1))
  have hδ0 : 0 < δ0 := lt_min one_pos (div_pos hε (by linarith))
  refine ⟨δ0, hδ0, ?_⟩
  intro δ hδpos hδlt
  let t : ℝ := 1 / δ
  let x : ℝ := (A * t) ^ 2 / 2
  have hδne : δ ≠ 0 := ne_of_gt hδpos
  have htpos : 0 < t := by dsimp [t]; positivity
  have htge1 : 1 ≤ t := by
    dsimp [t]; rw [le_div_iff₀ hδpos]
    have hδle1 : δ ≤ 1 := le_of_lt (lt_of_lt_of_le hδlt (min_le_left (1 : ℝ) (ε / (C + 1))))
    linarith
  have hxnonneg : 0 ≤ x := by dsimp [x]; positivity
  have hxpos : 0 < x := by dsimp [x]; positivity
  have hsum := Real.sum_le_exp_of_nonneg hxnonneg (N + 1)
  have hterm : x ^ N / (N.factorial : ℝ) ≤ Real.exp x := by
    have hmem : N ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_self N)
    have hnonneg : ∀ i ∈ Finset.range (N + 1), 0 ≤ x ^ i / (i.factorial : ℝ) := by
      intro i hi; positivity
    have hsingle := Finset.single_le_sum hnonneg hmem
    exact le_trans (by simpa using hsingle) hsum
  have hexp_le : Real.exp (-x) ≤ (N.factorial : ℝ) / x ^ N := by
    have hxpow_pos : 0 < x ^ N := pow_pos hxpos N
    have hfacpos : 0 < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    have h2 : x ^ N ≤ Real.exp x * (N.factorial : ℝ) := by
      have h1 := (div_le_iff₀ hfacpos).mp hterm; nlinarith
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos x) hxpow_pos]
    nlinarith [h2]
  have hxeq : x = (A / δ) ^ 2 / 2 := by
    dsimp [x, t]; field_simp [hδne]
  have hmul : t ^ m * Real.exp (-x) ≤ t ^ m * ((N.factorial : ℝ) / x ^ N) :=
    mul_le_mul_of_nonneg_left hexp_le (pow_nonneg (le_of_lt htpos) m)
  have hxform : x = (A ^ 2 / 2) * t ^ 2 := by dsimp [x]; ring
  have hxN : x ^ N = (A ^ 2 / 2) ^ N * t ^ (2 * N) := by
    rw [hxform, mul_pow]; rw [show (t ^ 2) ^ N = t ^ (2 * N) by rw [pow_mul]]
  have hNrel : 2 * N = m + (m + 2) := by dsimp [N]; omega
  have hcalc : t ^ m * ((N.factorial : ℝ) / x ^ N) = C / t ^ (m + 2) := by
    have hbasepos : 0 < A ^ 2 / 2 := by positivity
    have hbasepow : (A ^ 2 / 2) ^ N ≠ 0 := (pow_pos hbasepos N).ne'
    have htm : t ^ m ≠ 0 := (pow_pos htpos m).ne'
    dsimp [C]
    rw [hxN, hNrel]
    have hpowadd : t ^ (m + (m + 2)) = t ^ m * t ^ (m + 2) := pow_add t m (m + 2)
    rw [hpowadd]; field_simp [hbasepow, htm, htpos.ne']
  have hle_t : C / t ^ (m + 2) ≤ C / t := by
    rw [div_le_div_iff₀ (pow_pos htpos (m + 2)) htpos]
    have hpowle : t ≤ t ^ (m + 2) := by
      have h := pow_le_pow_right₀ htge1 (show 1 ≤ m + 2 by omega); simpa using h
    nlinarith [hCpos, hpowle]
  have hle_delta : C / t = C * δ := by dsimp [t]; field_simp [hδne]
  have hsmall : C * δ ≤ ε := by
    have hδlt2 : δ < ε / (C + 1) := lt_of_lt_of_le hδlt (min_le_right (1 : ℝ) (ε / (C + 1)))
    have h1 : C * δ < C * (ε / (C + 1)) := mul_lt_mul_of_pos_left hδlt2 hCpos
    have h2 : C * (ε / (C + 1)) ≤ ε := by
      have hden : 0 < C + 1 := by linarith
      field_simp [hden.ne']; nlinarith
    linarith
  have hargeq : -(A / δ) ^ 2 / 2 = -x := by dsimp [x, t]; field_simp [hδne]
  have hgoal_eq : (1 / δ) ^ m * Real.exp (-(A / δ) ^ 2 / 2) = t ^ m * Real.exp (-x) := by
    dsimp [t]; rw [hargeq]
  rw [hgoal_eq]
  calc t ^ m * Real.exp (-x) ≤ t ^ m * ((N.factorial : ℝ) / x ^ N) := hmul
    _ = C / t ^ (m + 2) := hcalc
    _ ≤ C / t := hle_t
    _ = C * δ := hle_delta
    _ ≤ ε := hsmall

lemma fan_gf_le_exp_neg {A δ r : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hr : A / δ ≤ |r|) :
    gf r ≤ Real.exp (-(A / δ) ^ 2 / 2) := by
  unfold gf; apply Real.exp_le_exp.mpr
  have hnn : 0 ≤ A / δ := div_nonneg (le_of_lt hA) (le_of_lt hδ)
  have hsq : (A / δ) ^ 2 ≤ r ^ 2 := by
    calc (A / δ) ^ 2 ≤ |r| ^ 2 := pow_le_pow_left₀ hnn hr 2
      _ = r ^ 2 := sq_abs r
  nlinarith

lemma fan_qR_le_of_abs {A B0 δ r : ℝ} (hA : 0 < A) (hB0 : 0 ≤ B0) (hδ : 0 < δ)
    (hrlow : A / δ ≤ |r|) (hrhi : |r| ≤ B0 / δ) :
    |qR r| ≤ (B0 / δ) * Real.exp (-(A / δ) ^ 2 / 2) := by
  have hgfpos : 0 < gf r := Real.exp_pos _
  have hqabs : |qR r| = |r| * gf r := by unfold qR; rw [abs_mul, abs_of_pos hgfpos]
  rw [hqabs]
  have hgfle := fan_gf_le_exp_neg hA hδ hrlow
  exact mul_le_mul hrhi hgfle (le_of_lt hgfpos) (div_nonneg hB0 (le_of_lt hδ))

lemma fan_psiR_le_of_abs {A B0 δ r : ℝ} (hA : 0 < A) (hB0 : 0 ≤ B0) (hδ : 0 < δ)
    (hδle1 : δ ≤ 1) (hrlow : A / δ ≤ |r|) (hrhi : |r| ≤ B0 / δ) :
    |psiR r| ≤ ((B0 ^ 2 + 1) / δ ^ 2) * Real.exp (-(A / δ) ^ 2 / 2) := by
  have hgfpos : 0 < gf r := Real.exp_pos _
  have hpsiabs : |psiR r| = |r ^ 2 - 1| * gf r := by
    unfold psiR; rw [abs_mul, abs_of_pos hgfpos]
  have hsqle : |r ^ 2 - 1| ≤ r ^ 2 + 1 := by
    have h1 := abs_sub (r ^ 2) 1
    rw [abs_of_nonneg (sq_nonneg r), abs_one] at h1; exact h1
  have hgfle := fan_gf_le_exp_neg hA hδ hrlow
  have hres2le : r ^ 2 ≤ (B0 / δ) ^ 2 := by
    have hnn : 0 ≤ B0 / δ := div_nonneg hB0 (le_of_lt hδ)
    calc r ^ 2 = |r| ^ 2 := (sq_abs r).symm
      _ ≤ (B0 / δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg r) hrhi 2
  have h1δ : (1 : ℝ) ≤ (1 / δ) ^ 2 := by
    have h1 : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
    nlinarith
  have hres2le' : r ^ 2 ≤ B0 ^ 2 * (1 / δ) ^ 2 := by
    calc r ^ 2 ≤ (B0 / δ) ^ 2 := hres2le
      _ = B0 ^ 2 * (1 / δ) ^ 2 := by field_simp [ne_of_gt hδ]
  have hbr : r ^ 2 + 1 ≤ (B0 ^ 2 + 1) * (1 / δ) ^ 2 := by nlinarith [hres2le', h1δ]
  calc |psiR r| = |r ^ 2 - 1| * gf r := hpsiabs
    _ ≤ (r ^ 2 + 1) * Real.exp (-(A / δ) ^ 2 / 2) :=
      mul_le_mul hsqle hgfle (le_of_lt hgfpos) (by positivity)
    _ ≤ ((B0 ^ 2 + 1) * (1 / δ) ^ 2) * Real.exp (-(A / δ) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right hbr (by positivity)
    _ = ((B0 ^ 2 + 1) / δ ^ 2) * Real.exp (-(A / δ) ^ 2 / 2) := by field_simp [ne_of_gt hδ]

lemma fan_A_pos (K : ℕ) (hK : 1 ≤ K) : 0 < 13 / (10 * (20 * (K : ℝ)) ^ K) := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hB : 0 < 20 * (K : ℝ) := by linarith
  have hM : 0 < (20 * (K : ℝ)) ^ K := pow_pos hB K
  positivity

lemma fan_other_label_setup {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hij : i < j)
    (c' : Fin 3) (hc : c' ≠ c) (l : ℤ) :
    ∃ δ1 > 0, ∃ B0 ≥ 0, ∃ Bc ≥ 0,
      let A : ℝ := 13 / (10 * (20 * (K : ℝ)) ^ K)
      ∀ δ : ℝ, 0 < δ → δ < δ1 →
        (∀ y ∈ fanBox, A / δ ≤ |fanRes K δ c' l (fanChart K δ c i j (y 0) (y 1))|) ∧
        (∀ y ∈ fanBox, |fanRes K δ c' l (fanChart K δ c i j (y 0) (y 1))| ≤ B0 / δ) ∧
        (∀ h : Vec 2, |fanOtherL K δ c i j c' l h| ≤ (Bc / δ) * (|h 0| + |h 1|)) ∧
        (∀ v : Vec 2, (fanOtherL K δ c i j c' l v) ^ 2 ≤ (Bc ^ 2 / δ ^ 2) * (v 0 ^ 2 + v 1 ^ 2)) := by
  classical
  have hΔne : fanAlpha K c j - fanAlpha K c i ≠ 0 := ne_of_gt (fanDelta_pos hK hi hj hij)
  let M : ℝ := (20 * (K : ℝ)) ^ K
  have hMpos : 0 < M := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hB : 0 < 20 * (K : ℝ) := by linarith
    dsimp [M]; positivity
  let m0 : ℝ := 13 / (5 * M)
  have hm0pos : 0 < m0 := by dsimp [m0]; positivity
  let A : ℝ := m0 / 2
  have hAeq : A = 13 / (10 * (20 * (K : ℝ)) ^ K) := by
    have hpowpos : 0 < (20 * (K : ℝ)) ^ K := by
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hB : 0 < 20 * (K : ℝ) := by linarith
      exact pow_pos hB K
    dsimp [A, m0, M]
    field_simp [ne_of_gt hpowpos]
    ring_nf
  let g : ℝ → Vec 2 → ℝ := fun δ y => fanOtherDeltaRes K δ c i j c' l y
  have hgcont : Continuous (fun z : ℝ × Vec 2 => g z.1 z.2) := continuous_fanOtherDeltaRes K c i j c' l hΔne
  have hlow0 : ∀ y ∈ fanBox, m0 ≤ |g 0 y| := by
    intro y hy; dsimp [g, m0, M]
    exact fanOtherDeltaRes_zero_abs_ge hK hi hj hij c' hc l y hy
  obtain ⟨δlow, hδlowpos, hlow⟩ := fan_uniform_lower_of_continuous g hgcont hm0pos hlow0
  obtain ⟨B0, hB0nonneg, hB0⟩ := fan_uniform_abs_bound g hgcont
  let e0 : Vec 2 := fun kk : Fin 2 => if kk = 0 then (1 : ℝ) else 0
  let e1 : Vec 2 := fun kk : Fin 2 => if kk = 1 then (1 : ℝ) else 0
  let cu : ℝ → ℝ := fun δ => g δ e0 - g δ (0 : Vec 2)
  let cv : ℝ → ℝ := fun δ => g δ e1 - g δ (0 : Vec 2)
  have hcu_cont : Continuous cu := by
    have hce0 : Continuous (fun δ : ℝ => g δ e0) := hgcont.comp (Continuous.prodMk continuous_id continuous_const)
    have hc0 : Continuous (fun δ : ℝ => g δ (0 : Vec 2)) := hgcont.comp (Continuous.prodMk continuous_id continuous_const)
    exact hce0.sub hc0
  have hcv_cont : Continuous cv := by
    have hce1 : Continuous (fun δ : ℝ => g δ e1) := hgcont.comp (Continuous.prodMk continuous_id continuous_const)
    have hc0 : Continuous (fun δ : ℝ => g δ (0 : Vec 2)) := hgcont.comp (Continuous.prodMk continuous_id continuous_const)
    exact hce1.sub hc0
  obtain ⟨Bcu, hBcu0, hBcu⟩ := fan_interval_abs_bound cu hcu_cont
  obtain ⟨Bcv, hBcv0, hBcv⟩ := fan_interval_abs_bound cv hcv_cont
  let Bc : ℝ := Bcu + Bcv
  have hBc0 : 0 ≤ Bc := add_nonneg hBcu0 hBcv0
  let δ1 : ℝ := min 1 δlow
  have hδ1pos : 0 < δ1 := lt_min one_pos hδlowpos
  refine ⟨δ1, hδ1pos, B0, hB0nonneg, Bc, hBc0, ?_⟩
  dsimp only
  intro δ hδpos hδlt
  have hδlt1 : δ < 1 := lt_of_lt_of_le hδlt (min_le_left 1 δlow)
  have hδltlow : δ < δlow := lt_of_lt_of_le hδlt (min_le_right 1 δlow)
  have hδne : δ ≠ 0 := ne_of_gt hδpos
  have hIcc : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hδpos, le_of_lt hδlt1⟩
  have hlower : ∀ y ∈ fanBox, A / δ ≤ |fanRes K δ c' l (fanChart K δ c i j (y 0) (y 1))| := by
    intro y hy
    have hh := hlow δ (le_of_lt hδpos) hδltlow y hy
    dsimp [g] at hh
    rw [fanOtherDeltaRes_eq K δ c i j c' l hδne hΔne y, abs_mul, abs_of_pos hδpos] at hh
    have hAeq' : m0 / 2 = A := rfl
    rw [hAeq'] at hh
    rw [div_le_iff₀ hδpos]; linarith
  have hupper : ∀ y ∈ fanBox, |fanRes K δ c' l (fanChart K δ c i j (y 0) (y 1))| ≤ B0 / δ := by
    intro y hy
    have hh := hB0 δ hIcc y hy
    dsimp [g] at hh
    rw [fanOtherDeltaRes_eq K δ c i j c' l hδne hΔne y, abs_mul, abs_of_pos hδpos] at hh
    rw [le_div_iff₀ hδpos]; linarith
  have hLdec : ∀ h : Vec 2, fanOtherL K δ c i j c' l h = h 0 * (cu δ / δ) + h 1 * (cv δ / δ) := by
    intro h
    have hvec : h = h 0 • e0 + h 1 • e1 := by funext kk; fin_cases kk <;> simp [e0, e1]
    have hlin : fanOtherL K δ c i j c' l h = h 0 • fanOtherL K δ c i j c' l e0 + h 1 • fanOtherL K δ c i j c' l e1 := by
      conv_lhs => rw [hvec]; rw [map_add, map_smul, map_smul]
    have he0 : fanOtherL K δ c i j c' l e0 = cu δ / δ := by simpa [cu, g] using fanOtherL_eq_deltaRes K δ c i j c' l hδne hΔne e0
    have he1 : fanOtherL K δ c i j c' l e1 = cv δ / δ := by simpa [cv, g] using fanOtherL_eq_deltaRes K δ c i j c' l hδne hΔne e1
    rw [hlin, he0, he1]; simp [smul_eq_mul]
  have hL_bound : ∀ h : Vec 2, |fanOtherL K δ c i j c' l h| ≤ (Bc / δ) * (|h 0| + |h 1|) := by
    intro h; rw [hLdec h]
    have hcu_le : |cu δ| ≤ Bcu := hBcu δ hIcc
    have hcv_le : |cv δ| ≤ Bcv := hBcv δ hIcc
    have habs1 : |h 0 * (cu δ / δ)| = (|cu δ| / δ) * |h 0| := by rw [abs_mul, abs_div, abs_of_pos hδpos]; ring
    have habs2 : |h 1 * (cv δ / δ)| = (|cv δ| / δ) * |h 1| := by rw [abs_mul, abs_div, abs_of_pos hδpos]; ring
    have htri := abs_add_le (h 0 * (cu δ / δ)) (h 1 * (cv δ / δ))
    rw [habs1, habs2] at htri
    have hcu_div : |cu δ| / δ ≤ Bcu / δ := div_le_div_of_nonneg_right hcu_le (le_of_lt hδpos)
    have hcv_div : |cv δ| / δ ≤ Bcv / δ := div_le_div_of_nonneg_right hcv_le (le_of_lt hδpos)
    have hb0 : (|cu δ| / δ) * |h 0| ≤ (Bcu / δ) * |h 0| := mul_le_mul_of_nonneg_right hcu_div (abs_nonneg _)
    have hb1 : (|cv δ| / δ) * |h 1| ≤ (Bcv / δ) * |h 1| := mul_le_mul_of_nonneg_right hcv_div (abs_nonneg _)
    calc |h 0 * (cu δ / δ) + h 1 * (cv δ / δ)|
        ≤ (|cu δ| / δ) * |h 0| + (|cv δ| / δ) * |h 1| := htri
      _ ≤ (Bcu / δ) * |h 0| + (Bcv / δ) * |h 1| := by linarith
      _ ≤ (Bc / δ) * |h 0| + (Bc / δ) * |h 1| := by
          have hBcu_le : Bcu ≤ Bc := by dsimp [Bc]; linarith
          have hBcv_le : Bcv ≤ Bc := by dsimp [Bc]; linarith
          have h1' : (Bcu / δ) * |h 0| ≤ (Bc / δ) * |h 0| :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hBcu_le (le_of_lt hδpos)) (abs_nonneg _)
          have h2' : (Bcv / δ) * |h 1| ≤ (Bc / δ) * |h 1| :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hBcv_le (le_of_lt hδpos)) (abs_nonneg _)
          linarith
      _ = (Bc / δ) * (|h 0| + |h 1|) := by ring
  have hLv_sq : ∀ v : Vec 2, (fanOtherL K δ c i j c' l v) ^ 2 ≤ (Bc ^ 2 / δ ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
    intro v
    have hlin : fanOtherL K δ c i j c' l v = (cu δ / δ) * v 0 + (cv δ / δ) * v 1 := by rw [hLdec v]; ring
    rw [hlin]; apply fan_lin_sq_le
    have hcu_le : |cu δ| ≤ Bcu := hBcu δ hIcc
    have hcv_le : |cv δ| ≤ Bcv := hBcv δ hIcc
    have hcu2 : (cu δ) ^ 2 ≤ Bcu ^ 2 := by have := abs_le.mp hcu_le; nlinarith [this.1, this.2]
    have hcv2 : (cv δ) ^ 2 ≤ Bcv ^ 2 := by have := abs_le.mp hcv_le; nlinarith [this.1, this.2]
    have hsumle : (cu δ) ^ 2 + (cv δ) ^ 2 ≤ Bc ^ 2 := by dsimp [Bc]; nlinarith [hcu2, hcv2, hBcu0, hBcv0]
    have hgoal : (cu δ / δ) ^ 2 + (cv δ / δ) ^ 2 ≤ Bc ^ 2 / δ ^ 2 := by field_simp [hδne]; nlinarith [hsumle]
    simpa [div_pow] using hgoal
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hAeq] using hlower
  · exact hupper
  · exact hL_bound
  · exact hLv_sq

lemma fan_other_label_sep {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hij : i < j)
    (c' : Fin 3) (hc : c' ≠ c) (l : ℤ) :
    ∃ δ0 > 0, ∀ δ : ℝ, 0 < δ → δ < δ0 →
      ∀ y ∈ fanBox, 1 ≤ |fanRes K δ c' l (fanChart K δ c i j (y 0) (y 1))| := by
  obtain ⟨δ1, hδ1pos, B0, hB0, Bc, hBc, hsetup⟩ := fan_other_label_setup hK hi hj hij c' hc l
  let A : ℝ := 13 / (10 * (20 * (K : ℝ)) ^ K)
  have hApos : 0 < A := by dsimp [A]; exact fan_A_pos K hK
  let δ0 : ℝ := min δ1 A
  have hδ0pos : 0 < δ0 := lt_min hδ1pos hApos
  refine ⟨δ0, hδ0pos, ?_⟩
  intro δ hδpos hδlt y hy
  have hδlt1 : δ < δ1 := lt_of_lt_of_le hδlt (min_le_left δ1 A)
  have hδltA : δ < A := lt_of_lt_of_le hδlt (min_le_right δ1 A)
  have hs := hsetup δ hδpos hδlt1
  have hlow := hs.1 y hy
  have h1 : 1 ≤ A / δ := by rw [le_div_iff₀ hδpos]; linarith
  linarith

lemma fan_other_label_grad {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hij : i < j)
    (c' : Fin 3) (hc : c' ≠ c) (l : ℤ) {εg : ℝ} (hεg : 0 < εg) :
    ∃ δ0 > 0, ∀ δ : ℝ, 0 < δ → δ < δ0 →
      ∀ y ∈ fanBox, ∀ h : Vec 2, |h 0| ≤ 1 / 10 → |h 1| ≤ 1 / 10 →
        |qR (fanRes K δ c' l (fanChart K δ c i j (y 0) (y 1)))| * |fanOtherL K δ c i j c' l h| ≤ εg := by
  obtain ⟨δ1, hδ1pos, B0, hB0, Bc, hBc, hsetup⟩ := fan_other_label_setup hK hi hj hij c' hc l
  let A : ℝ := 13 / (10 * (20 * (K : ℝ)) ^ K)
  have hApos : 0 < A := by dsimp [A]; exact fan_A_pos K hK
  let Cg : ℝ := B0 * Bc / 5
  have hCg0 : 0 ≤ Cg := by
    have h1 : 0 ≤ B0 * Bc := mul_nonneg hB0 hBc
    dsimp [Cg]
    positivity
  let ε' : ℝ := εg / (Cg + 1)
  have hε'pos : 0 < ε' := by dsimp [ε']; positivity
  obtain ⟨δ2, hδ2pos, hδ2⟩ := fan_exp_decay_poly A hApos 2 ε' hε'pos
  let δ0 : ℝ := min δ1 δ2
  have hδ0pos : 0 < δ0 := lt_min hδ1pos hδ2pos
  refine ⟨δ0, hδ0pos, ?_⟩
  intro δ hδpos hδlt y hy h hh0 hh1
  have hδlt1 : δ < δ1 := lt_of_lt_of_le hδlt (min_le_left δ1 δ2)
  have hδlt2 : δ < δ2 := lt_of_lt_of_le hδlt (min_le_right δ1 δ2)
  have hs := hsetup δ hδpos hδlt1
  obtain ⟨hlow, hupper, hLbound, hLvsq⟩ := hs
  have hlow_y := hlow y hy
  have hupper_y := hupper y hy
  have hq := fan_qR_le_of_abs hApos hB0 hδpos hlow_y hupper_y
  have hLh := hLbound h
  have hsumh : |h 0| + |h 1| ≤ 1 / 5 := by linarith
  have hLh' : |fanOtherL K δ c i j c' l h| ≤ (Bc / δ) * (1 / 5) := by
    calc |fanOtherL K δ c i j c' l h| ≤ (Bc / δ) * (|h 0| + |h 1|) := hLh
      _ ≤ (Bc / δ) * (1 / 5) := mul_le_mul_of_nonneg_left hsumh (div_nonneg hBc (le_of_lt hδpos))
  have hdec := hδ2 δ hδpos hδlt2
  have hprod : |qR (fanRes K δ c' l (fanChart K δ c i j (y 0) (y 1)))| * |fanOtherL K δ c i j c' l h| ≤
      Cg * ((1 / δ) ^ 2 * Real.exp (-(A / δ) ^ 2 / 2)) := by
    calc |qR (fanRes K δ c' l (fanChart K δ c i j (y 0) (y 1)))| * |fanOtherL K δ c i j c' l h|
        ≤ ((B0 / δ) * Real.exp (-(A / δ) ^ 2 / 2)) * ((Bc / δ) * (1 / 5)) :=
          mul_le_mul hq hLh' (abs_nonneg _) (by positivity)
      _ = Cg * ((1 / δ) ^ 2 * Real.exp (-(A / δ) ^ 2 / 2)) := by dsimp [Cg]; field_simp [ne_of_gt hδpos]
  calc |qR (fanRes K δ c' l (fanChart K δ c i j (y 0) (y 1)))| * |fanOtherL K δ c i j c' l h|
      ≤ Cg * ((1 / δ) ^ 2 * Real.exp (-(A / δ) ^ 2 / 2)) := hprod
    _ ≤ Cg * ε' := mul_le_mul_of_nonneg_left hdec hCg0
    _ ≤ εg := by
        dsimp [ε']; have hden : 0 < Cg + 1 := by linarith
        rw [← mul_div_assoc, div_le_iff₀ hden]; nlinarith

lemma fan_other_label_hess {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hij : i < j)
    (c' : Fin 3) (hc : c' ≠ c) (l : ℤ) {εh : ℝ} (hεh : 0 < εh) :
    ∃ δ0 > 0, ∀ δ : ℝ, 0 < δ → δ < δ0 →
      ∀ y ∈ fanBox, ∀ v : Vec 2,
        |psiR (fanRes K δ c' l (fanChart K δ c i j (y 0) (y 1)))| *
          (fanOtherL K δ c i j c' l v) ^ 2 ≤ εh * (v 0 ^ 2 + v 1 ^ 2) := by
  obtain ⟨δ1, hδ1pos, B0, hB0, Bc, hBc, hsetup⟩ := fan_other_label_setup hK hi hj hij c' hc l
  let A : ℝ := 13 / (10 * (20 * (K : ℝ)) ^ K)
  have hApos : 0 < A := by dsimp [A]; exact fan_A_pos K hK
  let Ch : ℝ := (B0 ^ 2 + 1) * Bc ^ 2
  have hCh0 : 0 ≤ Ch := by
    have h1 : 0 ≤ B0 ^ 2 + 1 := by positivity
    have h2 : 0 ≤ Bc ^ 2 := sq_nonneg Bc
    dsimp [Ch]
    exact mul_nonneg h1 h2
  let ε' : ℝ := εh / (Ch + 1)
  have hε'pos : 0 < ε' := by dsimp [ε']; positivity
  obtain ⟨δ2, hδ2pos, hδ2⟩ := fan_exp_decay_poly A hApos 4 ε' hε'pos
  let δ0 : ℝ := min 1 (min δ1 δ2)
  have hδ0pos : 0 < δ0 := lt_min one_pos (lt_min hδ1pos hδ2pos)
  refine ⟨δ0, hδ0pos, ?_⟩
  intro δ hδpos hδlt y hy v
  have hδlt1a : δ < 1 := lt_of_lt_of_le hδlt (min_le_left 1 (min δ1 δ2))
  have hδlt1 : δ < δ1 := by
    have h : δ < min δ1 δ2 := lt_of_lt_of_le hδlt (min_le_right 1 (min δ1 δ2))
    exact lt_of_lt_of_le h (min_le_left δ1 δ2)
  have hδlt2 : δ < δ2 := by
    have h : δ < min δ1 δ2 := lt_of_lt_of_le hδlt (min_le_right 1 (min δ1 δ2))
    exact lt_of_lt_of_le h (min_le_right δ1 δ2)
  have hs := hsetup δ hδpos hδlt1
  obtain ⟨hlow, hupper, hLbound, hLvsq⟩ := hs
  have hlow_y := hlow y hy
  have hupper_y := hupper y hy
  have hpsi := fan_psiR_le_of_abs hApos hB0 hδpos (le_of_lt hδlt1a) hlow_y hupper_y
  have hLv := hLvsq v
  have hdec := hδ2 δ hδpos hδlt2
  have hprod : |psiR (fanRes K δ c' l (fanChart K δ c i j (y 0) (y 1)))| * (fanOtherL K δ c i j c' l v) ^ 2 ≤
      Ch * ((1 / δ) ^ 4 * Real.exp (-(A / δ) ^ 2 / 2)) * (v 0 ^ 2 + v 1 ^ 2) := by
    have hLvnn : 0 ≤ (fanOtherL K δ c i j c' l v) ^ 2 := sq_nonneg _
    calc |psiR (fanRes K δ c' l (fanChart K δ c i j (y 0) (y 1)))| * (fanOtherL K δ c i j c' l v) ^ 2
        ≤ (((B0 ^ 2 + 1) / δ ^ 2) * Real.exp (-(A / δ) ^ 2 / 2)) * ((Bc ^ 2 / δ ^ 2) * (v 0 ^ 2 + v 1 ^ 2)) :=
          mul_le_mul hpsi hLv hLvnn (by positivity)
      _ = Ch * ((1 / δ) ^ 4 * Real.exp (-(A / δ) ^ 2 / 2)) * (v 0 ^ 2 + v 1 ^ 2) := by
          dsimp [Ch]; field_simp [ne_of_gt hδpos]
  have hnn : 0 ≤ v 0 ^ 2 + v 1 ^ 2 := by positivity
  calc |psiR (fanRes K δ c' l (fanChart K δ c i j (y 0) (y 1)))| * (fanOtherL K δ c i j c' l v) ^ 2
      ≤ Ch * ((1 / δ) ^ 4 * Real.exp (-(A / δ) ^ 2 / 2)) * (v 0 ^ 2 + v 1 ^ 2) := hprod
    _ ≤ Ch * ε' * (v 0 ^ 2 + v 1 ^ 2) := by
        have h1 : Ch * ((1 / δ) ^ 4 * Real.exp (-(A / δ) ^ 2 / 2)) ≤ Ch * ε' := mul_le_mul_of_nonneg_left hdec hCh0
        exact mul_le_mul_of_nonneg_right h1 hnn
    _ ≤ εh * (v 0 ^ 2 + v 1 ^ 2) := by
        have hfin : Ch * ε' ≤ εh := by
          dsimp [ε']; have hden : 0 < Ch + 1 := by linarith
          rw [← mul_div_assoc, div_le_iff₀ hden]; nlinarith
        exact mul_le_mul_of_nonneg_right hfin hnn

lemma fan_other_label_all {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hij : i < j)
    (c' : Fin 3) (hc : c' ≠ c) (l : ℤ) :
    ∃ δ0 > 0, ∀ δ : ℝ, 0 < δ → δ < δ0 →
      (∀ y ∈ fanBox, 1 ≤ |fanRes K δ c' l (fanChart K δ c i j (y 0) (y 1))|) ∧
      (∀ y ∈ fanBox, ∀ h : Vec 2, |h 0| ≤ 1 / 10 → |h 1| ≤ 1 / 10 →
        |qR (fanRes K δ c' l (fanChart K δ c i j (y 0) (y 1)))| * |fanOtherL K δ c i j c' l h| ≤ 1 / (1000 * ((K : ℝ) + 1))) ∧
      (∀ y ∈ fanBox, ∀ v : Vec 2,
        |psiR (fanRes K δ c' l (fanChart K δ c i j (y 0) (y 1)))| * (fanOtherL K δ c i j c' l v) ^ 2 ≤ (1 / (20 * ((K : ℝ) + 1))) * (v 0 ^ 2 + v 1 ^ 2)) := by
  have hεg : (0 : ℝ) < 1 / (1000 * ((K : ℝ) + 1)) := by positivity
  have hεh : (0 : ℝ) < 1 / (20 * ((K : ℝ) + 1)) := by positivity
  obtain ⟨δs, hδs, hs⟩ := fan_other_label_sep hK hi hj hij c' hc l
  obtain ⟨δg, hδg, hg⟩ := fan_other_label_grad hK hi hj hij c' hc l hεg
  obtain ⟨δh, hδh, hh⟩ := fan_other_label_hess hK hi hj hij c' hc l hεh
  let δ0 : ℝ := min δs (min δg δh)
  have hδ0 : 0 < δ0 := lt_min hδs (lt_min hδg hδh)
  refine ⟨δ0, hδ0, ?_⟩
  intro δ hδpos hδlt
  have hle_s : δ0 ≤ δs := min_le_left _ _
  have hle_x : δ0 ≤ min δg δh := min_le_right _ _
  have hδs' : δ < δs := lt_of_lt_of_le hδlt hle_s
  have hδg' : δ < δg := lt_of_lt_of_le hδlt (le_trans hle_x (min_le_left _ _))
  have hδh' : δ < δh := lt_of_lt_of_le hδlt (le_trans hle_x (min_le_right _ _))
  exact ⟨hs δ hδpos hδs', hg δ hδpos hδg', hh δ hδpos hδh'⟩

noncomputable def fanSameResChart (K : ℕ) (δ : ℝ) (c : Fin 3) (i j l : ℤ) (y : Vec 2) : ℝ :=
  (L0 * ((i - l : ℤ) : ℝ) + y 0 * fanChartDi K δ c i +
    fanBeta K c i j l * (L0 * ((j - i : ℤ) : ℝ) + y 1 * fanChartDi K δ c j -
      y 0 * fanChartDi K δ c i)) / fanChartDi K δ c l

lemma fanSameResChart_eq (K : ℕ) (δ : ℝ) (c : Fin 3) (i j l : ℤ)
    (hδ : δ ≠ 0) (hα : fanAlpha K c j - fanAlpha K c i ≠ 0) (y : Vec 2) :
    fanSameResChart K δ c i j l y = fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)) := by
  rw [fanChart_res_same K δ c i j l (y 0) (y 1) hδ hα]
  unfold fanSameResChart fanBeta fanChartDi
  field_simp [hα]

lemma fanSameResChart_zero (K : ℕ) (c : Fin 3) (i j l : ℤ)
    (hα : fanAlpha K c j - fanAlpha K c i ≠ 0) (y : Vec 2) :
    fanSameResChart K 0 c i j l y = fanS K c i j l (y 0) (y 1) := by
  unfold fanSameResChart fanS fanBeta fanChartDi
  simp only [Pi.zero_apply, mul_zero, zero_mul, zero_add, add_zero, Real.sqrt_one, mul_one]
  field_simp [hα]
  ring

lemma continuous_fanSameResChart (K : ℕ) (c : Fin 3) (i j l : ℤ)
    (hα : fanAlpha K c j - fanAlpha K c i ≠ 0) :
    Continuous (fun z : ℝ × Vec 2 => fanSameResChart K z.1 c i j l z.2) := by
  have hf : Continuous (fun z : ℝ × Vec 2 =>
      L0 * ((i - l : ℤ) : ℝ) + z.2 0 * fanChartDi K z.1 c i +
        fanBeta K c i j l * (L0 * ((j - i : ℤ) : ℝ) + z.2 1 * fanChartDi K z.1 c j -
          z.2 0 * fanChartDi K z.1 c i)) := by
    have hDi : Continuous (fun z : ℝ × Vec 2 => fanChartDi K z.1 c i) := by
      unfold fanChartDi; fun_prop
    have hDj : Continuous (fun z : ℝ × Vec 2 => fanChartDi K z.1 c j) := by
      unfold fanChartDi; fun_prop
    fun_prop
  have hg : Continuous (fun z : ℝ × Vec 2 => fanChartDi K z.1 c l) := by
    unfold fanChartDi; fun_prop
  exact hf.div hg (fun z => ne_of_gt (fanChartDi_pos K z.1 c l))

lemma fan_same_err_small {K : ℕ} (c : Fin 3) (i j l : ℤ)
    (hα : fanAlpha K c j - fanAlpha K c i ≠ 0) :
    ∃ δ1 > 0, ∀ δ : ℝ, 0 ≤ δ → δ < δ1 → ∀ y ∈ fanBox,
      |fanSameResChart K δ c i j l y - fanS K c i j l (y 0) (y 1)| ≤ 1 / 8 := by
  let g : ℝ → Vec 2 → ℝ := fun δ y => fanSameResChart K δ c i j l y - fanS K c i j l (y 0) (y 1)
  have hgcont : Continuous (fun z : ℝ × Vec 2 => g z.1 z.2) := by
    have hc1 : Continuous (fun z : ℝ × Vec 2 => fanSameResChart K z.1 c i j l z.2) :=
      continuous_fanSameResChart K c i j l hα
    have hc2 : Continuous (fun z : ℝ × Vec 2 => fanS K c i j l (z.2 0) (z.2 1)) := by
      unfold fanS
      fun_prop
    exact hc1.sub hc2
  have h0 : ∀ y ∈ fanBox, g 0 y = 0 := by
    intro y hy
    dsimp [g]
    rw [fanSameResChart_zero K c i j l hα y, sub_self]
  obtain ⟨δ1, hδ1pos, hδ1⟩ := fan_uniform_zero_of_continuous g hgcont h0 (by norm_num : (0 : ℝ) < 1 / 8)
  refine ⟨δ1, hδ1pos, ?_⟩
  intro δ hδ0 hδlt y hy
  simpa [g] using hδ1 δ hδ0 hδlt y hy

lemma fanChartDi_bounds {K : ℕ} (hK : 1 ≤ K) (c : Fin 3) :
    ∃ δD > 0, ∀ δ : ℝ, 0 < δ → δ < δD →
      ∀ l ∈ ivs K c, 1 ≤ fanChartDi K δ c l ∧ fanChartDi K δ c l ≤ 2 := by
  let B : ℝ := (20 * (K : ℝ)) ^ K
  have hB0 : 0 < B := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have h20 : 0 < 20 * (K : ℝ) := by linarith
    dsimp [B]; positivity
  let δD : ℝ := min 1 (1 / B)
  have hδD : 0 < δD := lt_min one_pos (div_pos one_pos hB0)
  refine ⟨δD, hδD, ?_⟩
  intro δ hδpos hδlt l hl
  have hδle1 : δ < 1 := lt_of_lt_of_le hδlt (min_le_left 1 (1 / B))
  have hδleB : δ < 1 / B := lt_of_lt_of_le hδlt (min_le_right 1 (1 / B))
  have hαpos : 0 ≤ fanAlpha K c l := by
    have h1 := fanAlpha_ge_one K hK c l; linarith
  have hαle : fanAlpha K c l ≤ B := fanAlpha_le_pow_K hK hl
  have hδB : δ * fanAlpha K c l ≤ 1 := by
    have h : δ * fanAlpha K c l ≤ δ * B := mul_le_mul_of_nonneg_left hαle (le_of_lt hδpos)
    have h2 : δ * B < 1 := (lt_div_iff₀ hB0).mp hδleB
    linarith
  have hδB0 : 0 ≤ δ * fanAlpha K c l := mul_nonneg (le_of_lt hδpos) hαpos
  have hsq : (δ * fanAlpha K c l) ^ 2 ≤ 1 := by nlinarith [hδB, hδB0]
  constructor
  · dsimp [fanChartDi]; exact fan_sqrt_one_add_sq_ge_one _
  · dsimp [fanChartDi]
    calc Real.sqrt (1 + (δ * fanAlpha K c l) ^ 2) ≤ 1 + (δ * fanAlpha K c l) ^ 2 :=
          fan_sqrt_one_add_sq_le_one_add_sq _
      _ ≤ 2 := by linarith

lemma fanSameL_self_i (K : ℕ) (hK : 1 ≤ K) {c : Fin 3} {i j : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hij : i < j) (δ : ℝ) (y : Vec 2) :
    fanSameL K δ c i j i y = y 0 := by
  have hβ := fanBeta_self_i (K := K) hK hi hj hij
  rw [fanSameL_apply]
  have hB : fanSameB K δ c i j i = 1 := by
    unfold fanSameB
    rw [hβ]
    have hDne : fanChartDi K δ c i ≠ 0 := ne_of_gt (fanChartDi_pos K δ c i)
    field_simp [hDne]
    ring
  have hC : fanSameC K δ c i j i = 0 := by
    unfold fanSameC; rw [hβ]; simp
  rw [hB, hC]; ring

lemma fanSameL_self_j (K : ℕ) (hK : 1 ≤ K) {c : Fin 3} {i j : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hij : i < j) (δ : ℝ) (y : Vec 2) :
    fanSameL K δ c i j j y = y 1 := by
  have hβ := fanBeta_self_j (K := K) hK hi hj hij
  rw [fanSameL_apply]
  have hB : fanSameB K δ c i j j = 0 := by
    unfold fanSameB; rw [hβ]; simp
  have hC : fanSameC K δ c i j j = 1 := by
    unfold fanSameC
    rw [hβ]
    have hDne : fanChartDi K δ c j ≠ 0 := ne_of_gt (fanChartDi_pos K δ c j)
    field_simp [hDne]
  rw [hB, hC]; ring

lemma fanS_abs_ge_nine_eighth {K : ℕ} (hK : 1 ≤ K) {c : Fin 3} {i j l : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hl : l ∈ ivs K c)
    (hij : i < j) (hlne : l ≠ i ∧ l ≠ j) {u v : ℝ}
    (hu : |u| ≤ 1 / 10) (hv : |v| ≤ 1 / 10) :
    (9 / 8 : ℝ) ≤ |fanS K c i j l u v| := by
  have hD0 : (22 / 5 : ℝ) ≤ D0 := by unfold D0; norm_num
  rcases lt_or_gt_of_ne hlne.1 with hli | hil
  · have h := fanS_left_abs_ge_strong hK hi hj hl hij hli hu hv
    have hdiff : (1 : ℝ) ≤ ((i - l : ℤ) : ℝ) := by
      have hZ : (1 : ℤ) ≤ i - l := by omega
      exact_mod_cast hZ
    have hmul : D0 * 1 ≤ D0 * ((i - l : ℤ) : ℝ) := mul_le_mul_of_nonneg_left hdiff (by linarith)
    linarith
  · by_cases hlj : l < j
    · have h := fanS_mid_abs_ge hK hi hj hl hij hil hlj hu hv
      have hdiff : (1 : ℝ) ≤ ((l - i : ℤ) : ℝ) := by
        have hZ : (1 : ℤ) ≤ l - i := by omega
        exact_mod_cast hZ
      have hmul : D0 * 1 ≤ D0 * ((l - i : ℤ) : ℝ) := mul_le_mul_of_nonneg_left hdiff (by linarith)
      linarith
    · have hlj' : j < l := by omega
      have h := fanS_right_abs_ge hK hi hj hl hij hlj' hu hv
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hbase1 : (1 : ℝ) ≤ 20 * (K : ℝ) := by nlinarith
      have hbase20 : (20 : ℝ) ≤ 20 * (K : ℝ) := by nlinarith
      have hpos : 1 ≤ (l - j).toNat := by have h := fan_toNat_pos_of_pos l j (by omega); omega
      have hpow := pow_le_pow_right₀ hbase1 hpos
      have hE : (20 : ℝ) ≤ (20 * (K : ℝ)) ^ (l - j).toNat := by
        calc (20 : ℝ) ≤ 20 * (K : ℝ) := hbase20
          _ = (20 * (K : ℝ)) ^ 1 := by ring
          _ ≤ (20 * (K : ℝ)) ^ (l - j).toNat := hpow
      have hmul : D0 * 20 ≤ D0 * (20 * (K : ℝ)) ^ (l - j).toNat :=
        mul_le_mul_of_nonneg_left hE (by linarith)
      linarith

lemma exists_pos_forall_finset {ι : Type*} (S : Finset ι) (P : ι → ℝ → Prop)
    (h : ∀ a ∈ S, ∃ δ0 > 0, ∀ δ : ℝ, 0 < δ → δ < δ0 → P a δ) :
    ∃ δ0 > 0, ∀ δ : ℝ, 0 < δ → δ < δ0 → ∀ a ∈ S, P a δ := by
  classical
  induction S using Finset.induction_on with
  | empty => refine ⟨1, by norm_num, ?_⟩; intro δ hδ0 hδlt a ha; simp at ha
  | @insert a s ha ih =>
      have ha_prop : ∃ δa > 0, ∀ δ : ℝ, 0 < δ → δ < δa → P a δ := h a (by simp)
      have hs_prop : ∃ δs > 0, ∀ δ : ℝ, 0 < δ → δ < δs → ∀ b ∈ s, P b δ := by
        apply ih; intro b hb; exact h b (by simp [hb])
      obtain ⟨δa, hδa, haP⟩ := ha_prop
      obtain ⟨δs, hδs, hsP⟩ := hs_prop
      refine ⟨min δa δs, lt_min hδa hδs, ?_⟩
      intro δ hδ0 hδlt b hb
      simp only [Finset.mem_insert] at hb
      rcases hb with rfl | hbs
      · exact haP δ hδ0 (lt_of_lt_of_le hδlt (min_le_left _ _))
      · exact hsP δ hδ0 (lt_of_lt_of_le hδlt (min_le_right _ _)) b hbs

noncomputable def fanPhiA (K : ℕ) (δ : ℝ) (c : Fin 3) (i j : ℤ) (p : Fin 3 × ℤ) : ℝ :=
  if p.1 = c then fanSameA K δ c i j p.2 else fanOtherA K δ c i j p.1 p.2

noncomputable def fanPhiL (K : ℕ) (δ : ℝ) (c : Fin 3) (i j : ℤ) (p : Fin 3 × ℤ) : Vec 2 →L[ℝ] ℝ :=
  if p.1 = c then fanSameL K δ c i j p.2 else fanOtherL K δ c i j p.1 p.2

lemma fan_sum_pref_split_family (K k : ℕ) (c : Fin 3) (f : Fin 3 × ℤ → ℝ) :
    ∑ p ∈ pref k, f p =
      ∑ p ∈ (pref k).filter (fun p => p.1 = c), f p +
      ∑ p ∈ (pref k).filter (fun p => p.1 ≠ c), f p := by
  rw [← Finset.sum_filter_add_sum_filter_not (pref k) (fun p => p.1 = c) f]

lemma fanPhi_eq_sum (K : ℕ) (δ : ℝ) (k : ℕ) (c : Fin 3) (i j : ℤ)
    (hδ : δ ≠ 0) (hα : fanAlpha K c j - fanAlpha K c i ≠ 0) :
    (fun y : Vec 2 => fanSum K δ k (fanChart K δ c i j (y 0) (y 1))) =
      fun y : Vec 2 => ∑ p ∈ pref k, gf (fanPhiA K δ c i j p + fanPhiL K δ c i j p y) := by
  funext y
  unfold fanSum
  refine Finset.sum_congr rfl ?_
  intro p hp
  congr 1
  by_cases hpc : p.1 = c
  · rw [hpc]
    have h := fanSameRes_eq K δ c i j p.2 hδ hα y
    simp [fanPhiA, fanPhiL, hpc, h]
  · have h := fanOtherRes_eq K δ c i j p.1 p.2 hδ hα y
    simp [fanPhiA, fanPhiL, hpc, h]

lemma fanPhi_fderiv (K : ℕ) (δ : ℝ) (k : ℕ) (c : Fin 3) (i j : ℤ)
    (hδ : δ ≠ 0) (hα : fanAlpha K c j - fanAlpha K c i ≠ 0) (y : Vec 2) :
    fderiv ℝ (fun y : Vec 2 => fanSum K δ k (fanChart K δ c i j (y 0) (y 1))) y =
      ∑ p ∈ pref k, (-(fanPhiA K δ c i j p + fanPhiL K δ c i j p y) *
        gf (fanPhiA K δ c i j p + fanPhiL K δ c i j p y)) • fanPhiL K δ c i j p := by
  rw [fanPhi_eq_sum K δ k c i j hδ hα]
  exact gf_affine_sum_fderiv (pref k) (fanPhiA K δ c i j) (fanPhiL K δ c i j) y

lemma fanPhi_hessian_apply (K : ℕ) (δ : ℝ) (k : ℕ) (c : Fin 3) (i j : ℤ)
    (hδ : δ ≠ 0) (hα : fanAlpha K c j - fanAlpha K c i ≠ 0) (y v : Vec 2) :
    (fderiv ℝ (fderiv ℝ (fun y : Vec 2 => fanSum K δ k (fanChart K δ c i j (y 0) (y 1)))) y v) v =
      ∑ p ∈ pref k, psiR (fanPhiA K δ c i j p + fanPhiL K δ c i j p y) *
        (fanPhiL K δ c i j p v) ^ 2 := by
  rw [fanPhi_eq_sum K δ k c i j hδ hα]
  exact gf_affine_sum_hessian_apply (pref k) (fanPhiA K δ c i j) (fanPhiL K δ c i j) y v

lemma fanPhi_hessian_le {K : ℕ} (hK : 1 ≤ K) {k : ℕ} (hkK : k ≤ K)
    {c : Fin 3} {i j : ℤ}
    (hiK : i ∈ ivs K c) (hjK : j ∈ ivs K c)
    (hik : i ∈ ivs k c) (hjk : j ∈ ivs k c) (hij : i < j)
    {δ : ℝ} (hδ : δ ≠ 0) (hα : fanAlpha K c j - fanAlpha K c i ≠ 0)
    {y : Vec 2} (hy : y ∈ fanBox)
    (hD : ∀ l ∈ ivs K c, 1 ≤ fanChartDi K δ c l ∧ fanChartDi K δ c l ≤ 2)
    (herr : ∀ l ∈ ivs K c,
      |fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)) - fanS K c i j l (y 0) (y 1)| ≤ 1 / 8)
    (hother : ∀ p, p ∈ (pref K).filter (fun p => p.1 ≠ c) → ∀ v : Vec 2,
      |psiR (fanRes K δ p.1 p.2 (fanChart K δ c i j (y 0) (y 1)))| *
        (fanOtherL K δ c i j p.1 p.2 v) ^ 2 ≤
        (1 / (20 * ((K : ℝ) + 1))) * (v 0 ^ 2 + v 1 ^ 2))
    (v : Vec 2) :
    (fderiv ℝ (fderiv ℝ (fun y : Vec 2 => fanSum K δ k (fanChart K δ c i j (y 0) (y 1)))) y v) v ≤
      -(1 / 2) * (v 0 ^ 2 + v 1 ^ 2) := by
  classical
  rw [fanPhi_hessian_apply K δ k c i j hδ hα y v]
  have hy0 : |y 0| ≤ 1 / 10 := (fanBox_abs_le hy).1
  have hy1 : |y 1| ≤ 1 / 10 := (fanBox_abs_le hy).2
  let F : Fin 3 × ℤ → ℝ := fun p =>
    psiR (fanPhiA K δ c i j p + fanPhiL K δ c i j p y) * (fanPhiL K δ c i j p v) ^ 2
  rw [fan_sum_pref_split_family K k c F]
  let Ssame : Finset (Fin 3 × ℤ) := (pref k).filter (fun p => p.1 = c)
  let Sother : Finset (Fin 3 × ℤ) := (pref k).filter (fun p => p.1 ≠ c)
  have hother_sum : ∑ p ∈ Sother, F p ≤ (1 / 20) * (v 0 ^ 2 + v 1 ^ 2) := by
    have hpoint : ∀ p ∈ Sother,
        F p ≤ (1 / (20 * ((K : ℝ) + 1))) * (v 0 ^ 2 + v 1 ^ 2) := by
      intro p hp
      have hp_pref_k : p ∈ pref k := (Finset.mem_filter.mp hp).1
      have hpne : p.1 ≠ c := (Finset.mem_filter.mp hp).2
      have hp_pref_K : p ∈ pref K := fan_pref_mono hkK hp_pref_k
      have hmem : p ∈ (pref K).filter (fun p => p.1 ≠ c) :=
        Finset.mem_filter.mpr ⟨hp_pref_K, hpne⟩
      have hb := hother p hmem v
      have hres_eq : fanPhiA K δ c i j p + fanPhiL K δ c i j p y =
          fanRes K δ p.1 p.2 (fanChart K δ c i j (y 0) (y 1)) := by
        dsimp [fanPhiA, fanPhiL]
        rw [if_neg hpne, if_neg hpne]
        exact (fanOtherRes_eq K δ c i j p.1 p.2 hδ hα y).symm
      have hL_eq : fanPhiL K δ c i j p v = fanOtherL K δ c i j p.1 p.2 v := by
        dsimp [fanPhiL]; rw [if_neg hpne]
      have hF_eq : F p =
          psiR (fanRes K δ p.1 p.2 (fanChart K δ c i j (y 0) (y 1))) *
            (fanOtherL K δ c i j p.1 p.2 v) ^ 2 := by
        dsimp [F]; rw [hres_eq, hL_eq]
      rw [hF_eq]
      exact le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)) hb
    calc ∑ p ∈ Sother, F p
        ≤ ∑ p ∈ Sother, (1 / (20 * ((K : ℝ) + 1))) * (v 0 ^ 2 + v 1 ^ 2) :=
          Finset.sum_le_sum hpoint
      _ = (Sother.card : ℝ) * ((1 / (20 * ((K : ℝ) + 1))) * (v 0 ^ 2 + v 1 ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * ((1 / (20 * ((K : ℝ) + 1))) * (v 0 ^ 2 + v 1 ^ 2)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hcard : Sother.card ≤ k := by
            have h1 : Sother.card ≤ (pref k).card := Finset.card_filter_le _ _
            rwa [card_pref] at h1
          exact_mod_cast le_trans hcard hkK
      _ ≤ (1 / 20) * (v 0 ^ 2 + v 1 ^ 2) := by
          have hcoef : (K : ℝ) * (1 / (20 * ((K : ℝ) + 1))) ≤ 1 / 20 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          have hnorm : 0 ≤ v 0 ^ 2 + v 1 ^ 2 := by positivity
          calc (K : ℝ) * ((1 / (20 * ((K : ℝ) + 1))) * (v 0 ^ 2 + v 1 ^ 2))
              = ((K : ℝ) * (1 / (20 * ((K : ℝ) + 1)))) * (v 0 ^ 2 + v 1 ^ 2) := by ring
            _ ≤ (1 / 20) * (v 0 ^ 2 + v 1 ^ 2) := mul_le_mul_of_nonneg_right hcoef hnorm
  have hsame_sum : ∑ p ∈ Ssame, F p ≤
      (-(19701 / 20000) + 1 / 5) * (v 0 ^ 2 + v 1 ^ 2) := by
    have hSsame_eq : Ssame = (ivs k c).image (fun l : ℤ => (c, l)) := by
      ext p; constructor
      · intro hp
        have hp1 : p ∈ pref k := (Finset.mem_filter.mp hp).1
        have hpc : p.1 = c := (Finset.mem_filter.mp hp).2
        have hp_eq : p = (c, p.2) := Prod.ext hpc rfl
        rw [hp_eq] at hp1
        have hmem : p.2 ∈ ivs k c := (mem_pref k c p.2).mp hp1
        exact Finset.mem_image.mpr ⟨p.2, hmem, hp_eq.symm⟩
      · intro hp
        rcases Finset.mem_image.mp hp with ⟨l, hl, rfl⟩
        exact Finset.mem_filter.mpr ⟨(mem_pref k c l).mpr hl, rfl⟩
    have hsame_reindex : ∑ p ∈ Ssame, F p = ∑ l ∈ ivs k c, F (c, l) := by
      rw [hSsame_eq]
      exact Finset.sum_image (s := ivs k c) (f := F) (g := fun l : ℤ => (c, l))
        (by intro a ha b hb h; exact (Prod.mk.inj h).2)
    let g : ℤ → ℝ := fun l => F (c, l)
    have hg_eq : ∀ l : ℤ, g l =
        psiR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1))) *
          (fanSameL K δ c i j l v) ^ 2 := by
      intro l
      dsimp [g, F, fanPhiA, fanPhiL]
      rw [if_pos rfl, if_pos rfl]
      rw [← fanSameRes_eq K δ c i j l hδ hα y]
    have hlabel_split : (ivs k c) = ({i, j} : Finset ℤ) ∪
        ((ivs k c).filter (fun l => l ≠ i ∧ l ≠ j)) := by
      ext l; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter]
      constructor
      · intro hl
        by_cases hli : l = i
        · exact Or.inl (Or.inl hli)
        · by_cases hlj : l = j
          · exact Or.inl (Or.inr hlj)
          · exact Or.inr ⟨hl, hli, hlj⟩
      · intro hh; rcases hh with (rfl | rfl) | hh
        · exact hik
        · exact hjk
        · exact hh.1
    have hdisj_labels : Disjoint ({i, j} : Finset ℤ)
        ((ivs k c).filter (fun l => l ≠ i ∧ l ≠ j)) := by
      rw [Finset.disjoint_left]; intro l hl h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      simp only [Finset.mem_filter] at h2
      rcases hl with rfl | rfl
      · exact h2.2.1 rfl
      · exact h2.2.2 rfl
    have hpair : ∑ l ∈ ({i, j} : Finset ℤ), g l = g i + g j := by
      rw [Finset.sum_insert (by simp [hij.ne]), Finset.sum_singleton]
    have hsum_labels : ∑ l ∈ ivs k c, g l =
        g i + g j + ∑ l ∈ (ivs k c).filter (fun l => l ≠ i ∧ l ≠ j), g l := by
      conv_lhs => rw [hlabel_split]
      rw [Finset.sum_union hdisj_labels, hpair]
    have hgi : g i = psiR (y 0) * (v 0) ^ 2 := by
      rw [hg_eq i, fanChart_res_i K δ c i j (y 0) (y 1) hδ hα,
        fanSameL_self_i K hK hiK hjK hij δ v]
    have hgj : g j = psiR (y 1) * (v 1) ^ 2 := by
      rw [hg_eq j, fanChart_res_j K δ c i j (y 0) (y 1) hδ hα,
        fanSameL_self_j K hK hiK hjK hij δ v]
    have hgi_le : g i ≤ (-(19701 / 20000)) * (v 0) ^ 2 := by
      rw [hgi]
      exact mul_le_mul_of_nonneg_right (fan_psiR_le_neg hy0) (sq_nonneg _)
    have hgj_le : g j ≤ (-(19701 / 20000)) * (v 1) ^ 2 := by
      rw [hgj]
      exact mul_le_mul_of_nonneg_right (fan_psiR_le_neg hy1) (sq_nonneg _)
    have htail : ∑ l ∈ (ivs k c).filter (fun l => l ≠ i ∧ l ≠ j), g l ≤
        (1 / 5) * (v 0 ^ 2 + v 1 ^ 2) := by
      let Tset : Finset ℤ := (ivs K c).filter (fun l => l ≠ i ∧ l ≠ j)
      have hsub : (ivs k c).filter (fun l => l ≠ i ∧ l ≠ j) ⊆ Tset := by
        intro l hl
        rw [Finset.mem_filter] at hl
        exact Finset.mem_filter.mpr ⟨(fan_ivs_subset hkK c) hl.1, hl.2⟩
      have hnorm : 0 ≤ v 0 ^ 2 + v 1 ^ 2 := by positivity
      have hpoint : ∀ l ∈ (ivs k c).filter (fun l => l ≠ i ∧ l ≠ j),
          g l ≤ |psiR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| *
            ((fanSameB K δ c i j l) ^ 2 + (fanSameC K δ c i j l) ^ 2) *
              (v 0 ^ 2 + v 1 ^ 2) := by
        intro l hl
        rw [hg_eq l]
        have hpsi : psiR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1))) ≤
            |psiR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| := le_abs_self _
        have hLsq : (fanSameL K δ c i j l v) ^ 2 ≤
            ((fanSameB K δ c i j l) ^ 2 + (fanSameC K δ c i j l) ^ 2) *
              (v 0 ^ 2 + v 1 ^ 2) := by
          rw [fanSameL_apply]
          have h := sq_nonneg (fanSameB K δ c i j l * v 1 - fanSameC K δ c i j l * v 0)
          nlinarith [h]
        calc psiR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1))) *
              (fanSameL K δ c i j l v) ^ 2
            ≤ |psiR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| *
                (fanSameL K δ c i j l v) ^ 2 :=
              mul_le_mul_of_nonneg_right hpsi (sq_nonneg _)
          _ ≤ |psiR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| *
                (((fanSameB K δ c i j l) ^ 2 + (fanSameC K δ c i j l) ^ 2) *
                  (v 0 ^ 2 + v 1 ^ 2)) :=
              mul_le_mul_of_nonneg_left hLsq (abs_nonneg _)
          _ = |psiR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| *
                ((fanSameB K δ c i j l) ^ 2 + (fanSameC K δ c i j l) ^ 2) *
                  (v 0 ^ 2 + v 1 ^ 2) := by ring
      have hsubsum : ∑ l ∈ (ivs k c).filter (fun l => l ≠ i ∧ l ≠ j), g l ≤
          ∑ l ∈ Tset, |psiR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| *
            ((fanSameB K δ c i j l) ^ 2 + (fanSameC K δ c i j l) ^ 2) *
              (v 0 ^ 2 + v 1 ^ 2) := by
        calc ∑ l ∈ (ivs k c).filter (fun l => l ≠ i ∧ l ≠ j), g l
            ≤ ∑ l ∈ (ivs k c).filter (fun l => l ≠ i ∧ l ≠ j),
                |psiR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| *
                  ((fanSameB K δ c i j l) ^ 2 + (fanSameC K δ c i j l) ^ 2) *
                    (v 0 ^ 2 + v 1 ^ 2) := Finset.sum_le_sum hpoint
          _ ≤ ∑ l ∈ Tset, |psiR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| *
                ((fanSameB K δ c i j l) ^ 2 + (fanSameC K δ c i j l) ^ 2) *
                  (v 0 ^ 2 + v 1 ^ 2) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg hsub
              intro l hl hnot
              have h1 : 0 ≤ |psiR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| := abs_nonneg _
              have h2 : 0 ≤ (fanSameB K δ c i j l) ^ 2 + (fanSameC K δ c i j l) ^ 2 := by positivity
              positivity
      have hsum_const : ∑ l ∈ Tset, |psiR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| *
            ((fanSameB K δ c i j l) ^ 2 + (fanSameC K δ c i j l) ^ 2) *
              (v 0 ^ 2 + v 1 ^ 2)
          = (∑ l ∈ Tset, |psiR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| *
              ((fanSameB K δ c i j l) ^ 2 + (fanSameC K δ c i j l) ^ 2)) *
              (v 0 ^ 2 + v 1 ^ 2) := by rw [Finset.sum_mul]
      have hmain := fan_same_tail_hess_le hK hiK hjK hij hy0 hy1 hD herr
      calc ∑ l ∈ (ivs k c).filter (fun l => l ≠ i ∧ l ≠ j), g l
          ≤ ∑ l ∈ Tset, |psiR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| *
              ((fanSameB K δ c i j l) ^ 2 + (fanSameC K δ c i j l) ^ 2) *
                (v 0 ^ 2 + v 1 ^ 2) := hsubsum
        _ = (∑ l ∈ Tset, |psiR (fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)))| *
              ((fanSameB K δ c i j l) ^ 2 + (fanSameC K δ c i j l) ^ 2)) *
              (v 0 ^ 2 + v 1 ^ 2) := hsum_const
        _ ≤ (1 / 5) * (v 0 ^ 2 + v 1 ^ 2) := mul_le_mul_of_nonneg_right hmain hnorm
    rw [hsame_reindex]
    change ∑ l ∈ ivs k c, g l ≤ _
    rw [hsum_labels]
    have h1 : g i ≤ (-(19701 / 20000)) * (v 0 ^ 2) := hgi_le
    have h2 : g j ≤ (-(19701 / 20000)) * (v 1 ^ 2) := hgj_le
    have h3 : g i + g j ≤ (-(19701 / 20000)) * (v 0 ^ 2 + v 1 ^ 2) := by
      nlinarith [h1, h2]
    nlinarith [h3, htail, sq_nonneg (v 0), sq_nonneg (v 1)]
  have hnorm : 0 ≤ v 0 ^ 2 + v 1 ^ 2 := by positivity
  have hfinal : ∑ p ∈ Ssame, F p + ∑ p ∈ Sother, F p ≤
      (-(19701 / 20000) + 1 / 5 + 1 / 20) * (v 0 ^ 2 + v 1 ^ 2) := by
    nlinarith [hsame_sum, hother_sum, hnorm]
  have hcoef : (-(19701 / 20000) + 1 / 5 + 1 / 20 : ℝ) ≤ -(1 / 2) := by norm_num
  calc ∑ p ∈ Ssame, F p + ∑ p ∈ Sother, F p
      ≤ (-(19701 / 20000) + 1 / 5 + 1 / 20) * (v 0 ^ 2 + v 1 ^ 2) := hfinal
    _ ≤ -(1 / 2) * (v 0 ^ 2 + v 1 ^ 2) := mul_le_mul_of_nonneg_right hcoef hnorm

lemma fanPhi_grad_le {K : ℕ} (hK : 1 ≤ K) {k : ℕ} (hkK : k ≤ K)
    {c : Fin 3} {i j : ℤ}
    (hiK : i ∈ ivs K c) (hjK : j ∈ ivs K c)
    (hik : i ∈ ivs k c) (hjk : j ∈ ivs k c) (hij : i < j)
    {δ : ℝ} (hδ : δ ≠ 0) (hα : fanAlpha K c j - fanAlpha K c i ≠ 0)
    (hD : ∀ l ∈ ivs K c, 1 ≤ fanChartDi K δ c l ∧ fanChartDi K δ c l ≤ 2)
    (herr0 : ∀ l ∈ ivs K c,
      |fanRes K δ c l (fanChart K δ c i j 0 0) - fanS K c i j l 0 0| ≤ 1 / 8)
    (hother : ∀ p, p ∈ (pref K).filter (fun p => p.1 ≠ c) → ∀ h : Vec 2,
      |h 0| ≤ 1 / 10 → |h 1| ≤ 1 / 10 →
        |qR (fanRes K δ p.1 p.2 (fanChart K δ c i j 0 0))| *
          |fanOtherL K δ c i j p.1 p.2 h| ≤ 1 / (1000 * ((K : ℝ) + 1)))
    {h : Vec 2} (hh0 : |h 0| ≤ 1 / 10) (hh1 : |h 1| ≤ 1 / 10) :
    |fderiv ℝ (fun y : Vec 2 => fanSum K δ k (fanChart K δ c i j (y 0) (y 1))) 0 h| ≤ 1 / 500 := by
  classical
  have hfder := fanPhi_fderiv K δ k c i j hδ hα (0 : Vec 2)
  have happly : fderiv ℝ (fun y : Vec 2 => fanSum K δ k (fanChart K δ c i j (y 0) (y 1))) 0 h =
      ∑ p ∈ pref k, -(qR (fanPhiA K δ c i j p + fanPhiL K δ c i j p 0) *
        fanPhiL K δ c i j p h) := by
    rw [hfder]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl ?_; intro p hp
    dsimp [qR]; ring
  rw [happly]
  let F : Fin 3 × ℤ → ℝ := fun p =>
    -(qR (fanPhiA K δ c i j p + fanPhiL K δ c i j p 0) * fanPhiL K δ c i j p h)
  change |∑ p ∈ pref k, F p| ≤ 1 / 500
  have htri : |∑ p ∈ pref k, F p| ≤ ∑ p ∈ pref k, |F p| := Finset.abs_sum_le_sum_abs _ _
  rw [fan_sum_pref_split_family K k c F] at htri
  have htri2 : |∑ p ∈ (pref k).filter (fun p => p.1 = c), F p +
      ∑ p ∈ (pref k).filter (fun p => p.1 ≠ c), F p| ≤
      |∑ p ∈ (pref k).filter (fun p => p.1 = c), F p| +
      |∑ p ∈ (pref k).filter (fun p => p.1 ≠ c), F p| := abs_add_le _ _
  have htri_same : |∑ p ∈ (pref k).filter (fun p => p.1 = c), F p| ≤
      ∑ p ∈ (pref k).filter (fun p => p.1 = c), |F p| := Finset.abs_sum_le_sum_abs _ _
  have htri_other : |∑ p ∈ (pref k).filter (fun p => p.1 ≠ c), F p| ≤
      ∑ p ∈ (pref k).filter (fun p => p.1 ≠ c), |F p| := Finset.abs_sum_le_sum_abs _ _
  have hbound_total : |∑ p ∈ pref k, F p| ≤ 1 / 500 := by
    have hother_sum : ∑ p ∈ (pref k).filter (fun p => p.1 ≠ c), |F p| ≤ 1 / 1000 := by
      have hpoint : ∀ p ∈ (pref k).filter (fun p => p.1 ≠ c),
          |F p| ≤ 1 / (1000 * ((K : ℝ) + 1)) := by
        intro p hp
        have hp_pref_k : p ∈ pref k := (Finset.mem_filter.mp hp).1
        have hpne : p.1 ≠ c := (Finset.mem_filter.mp hp).2
        have hp_pref_K : p ∈ pref K := fan_pref_mono hkK hp_pref_k
        have hmem : p ∈ (pref K).filter (fun p => p.1 ≠ c) :=
          Finset.mem_filter.mpr ⟨hp_pref_K, hpne⟩
        have hres_eq : fanPhiA K δ c i j p + fanPhiL K δ c i j p 0 =
            fanRes K δ p.1 p.2 (fanChart K δ c i j 0 0) := by
          dsimp [fanPhiA, fanPhiL]
          rw [if_neg hpne, if_neg hpne]
          exact (fanOtherRes_eq K δ c i j p.1 p.2 hδ hα (0 : Vec 2)).symm
        have hL_eq : fanPhiL K δ c i j p h = fanOtherL K δ c i j p.1 p.2 h := by
          dsimp [fanPhiL]; rw [if_neg hpne]
        have hF_eq : F p = -(qR (fanRes K δ p.1 p.2 (fanChart K δ c i j 0 0)) *
            fanOtherL K δ c i j p.1 p.2 h) := by
          dsimp [F]; rw [hres_eq, hL_eq]
        rw [hF_eq, abs_neg, abs_mul]
        exact hother p hmem h hh0 hh1
      calc ∑ p ∈ (pref k).filter (fun p => p.1 ≠ c), |F p|
          ≤ ∑ p ∈ (pref k).filter (fun p => p.1 ≠ c),
              (1 / (1000 * ((K : ℝ) + 1))) := Finset.sum_le_sum hpoint
        _ = ((pref k).filter (fun p => p.1 ≠ c)).card *
              (1 / (1000 * ((K : ℝ) + 1))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K : ℝ) * (1 / (1000 * ((K : ℝ) + 1))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hcard : ((pref k).filter (fun p => p.1 ≠ c)).card ≤ k := by
              have h1 := Finset.card_filter_le (pref k) (fun p : Fin 3 × ℤ => p.1 ≠ c)
              rwa [card_pref] at h1
            exact_mod_cast le_trans hcard hkK
        _ ≤ 1 / 1000 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    have hsame_abs : |∑ p ∈ (pref k).filter (fun p => p.1 = c), F p| ≤ 1 / 1000 := by
      let Ssame : Finset (Fin 3 × ℤ) := (pref k).filter (fun p => p.1 = c)
      have hSsame_eq : Ssame = (ivs k c).image (fun l : ℤ => (c, l)) := by
        ext p; constructor
        · intro hp
          have hp1 : p ∈ pref k := (Finset.mem_filter.mp hp).1
          have hpc : p.1 = c := (Finset.mem_filter.mp hp).2
          have hp_eq : p = (c, p.2) := Prod.ext hpc rfl
          rw [hp_eq] at hp1
          have hmem : p.2 ∈ ivs k c := (mem_pref k c p.2).mp hp1
          exact Finset.mem_image.mpr ⟨p.2, hmem, hp_eq.symm⟩
        · intro hp
          rcases Finset.mem_image.mp hp with ⟨l, hl, rfl⟩
          exact Finset.mem_filter.mpr ⟨(mem_pref k c l).mpr hl, rfl⟩
      have hreindex : ∑ p ∈ Ssame, F p = ∑ l ∈ ivs k c, F (c, l) := by
        rw [hSsame_eq]
        exact Finset.sum_image (s := ivs k c) (f := F) (g := fun l : ℤ => (c, l))
          (by intro a ha b hb h; exact (Prod.mk.inj h).2)
      have hsum_abs : |∑ p ∈ Ssame, F p| ≤ ∑ l ∈ ivs k c, |F (c, l)| := by
        rw [hreindex]
        exact Finset.abs_sum_le_sum_abs _ _
      have hF_c : ∀ l : ℤ, F (c, l) =
          -(qR (fanRes K δ c l (fanChart K δ c i j 0 0)) *
            fanSameL K δ c i j l h) := by
        intro l
        dsimp [F, fanPhiA, fanPhiL]
        rw [if_pos rfl, if_pos rfl]
        have hres : fanSameA K δ c i j l + fanSameL K δ c i j l 0 =
            fanRes K δ c l (fanChart K δ c i j 0 0) := by
          simpa using (fanSameRes_eq K δ c i j l hδ hα (0 : Vec 2)).symm
        rw [hres]
      have hlabel_split : (ivs k c) = ({i, j} : Finset ℤ) ∪
          ((ivs k c).filter (fun l => l ≠ i ∧ l ≠ j)) := by
        ext l; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter]
        constructor
        · intro hl
          by_cases hli : l = i
          · exact Or.inl (Or.inl hli)
          · by_cases hlj : l = j
            · exact Or.inl (Or.inr hlj)
            · exact Or.inr ⟨hl, hli, hlj⟩
        · intro hh; rcases hh with (rfl | rfl) | hh
          · exact hik
          · exact hjk
          · exact hh.1
      have hdisj_labels : Disjoint ({i, j} : Finset ℤ)
          ((ivs k c).filter (fun l => l ≠ i ∧ l ≠ j)) := by
        rw [Finset.disjoint_left]; intro l hl h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        simp only [Finset.mem_filter] at h2
        rcases hl with rfl | rfl
        · exact h2.2.1 rfl
        · exact h2.2.2 rfl
      have hpair : ∑ l ∈ ({i, j} : Finset ℤ), |F (c, l)| = |F (c, i)| + |F (c, j)| := by
        rw [Finset.sum_insert (by simp [hij.ne]), Finset.sum_singleton]
      have hFi_zero : F (c, i) = 0 := by
        rw [hF_c i, fanChart_res_i K δ c i j 0 0 hδ hα]
        have hLi := fanSameL_self_i K hK hiK hjK hij δ h
        rw [hLi]
        dsimp [qR]; simp
      have hFj_zero : F (c, j) = 0 := by
        rw [hF_c j, fanChart_res_j K δ c i j 0 0 hδ hα]
        have hLj := fanSameL_self_j K hK hiK hjK hij δ h
        rw [hLj]
        dsimp [qR]; simp
      have htail_abs : ∑ l ∈ (ivs k c).filter (fun l => l ≠ i ∧ l ≠ j), |F (c, l)| ≤ 1 / 1000 := by
        have hsub : (ivs k c).filter (fun l => l ≠ i ∧ l ≠ j) ⊆
            (ivs K c).filter (fun l => l ≠ i ∧ l ≠ j) := by
          intro l hl
          rw [Finset.mem_filter] at hl
          exact Finset.mem_filter.mpr ⟨(fan_ivs_subset hkK c) hl.1, hl.2⟩
        have hF_abs : ∀ l : ℤ, |F (c, l)| =
            |qR (fanRes K δ c l (fanChart K δ c i j 0 0))| *
              |fanSameL K δ c i j l h| := by
          intro l; rw [hF_c l, abs_neg, abs_mul]
        have hpoint : ∀ l ∈ (ivs k c).filter (fun l => l ≠ i ∧ l ≠ j), |F (c, l)| ≤
            |qR (fanRes K δ c l (fanChart K δ c i j 0 0))| *
              |fanSameB K δ c i j l * h 0 + fanSameC K δ c i j l * h 1| := by
          intro l hl
          rw [hF_abs l, fanSameL_apply]
        calc ∑ l ∈ (ivs k c).filter (fun l => l ≠ i ∧ l ≠ j), |F (c, l)|
            ≤ ∑ l ∈ (ivs k c).filter (fun l => l ≠ i ∧ l ≠ j),
                |qR (fanRes K δ c l (fanChart K δ c i j 0 0))| *
                  |fanSameB K δ c i j l * h 0 + fanSameC K δ c i j l * h 1| :=
              Finset.sum_le_sum hpoint
          _ ≤ ∑ l ∈ (ivs K c).filter (fun l => l ≠ i ∧ l ≠ j),
                |qR (fanRes K δ c l (fanChart K δ c i j 0 0))| *
                  |fanSameB K δ c i j l * h 0 + fanSameC K δ c i j l * h 1| := by
              apply Finset.sum_le_sum_of_subset_of_nonneg hsub
              intro l hl hnot; positivity
          _ ≤ 1 / 1000 := by
              have h := fan_same_tail_grad_le hK hiK hjK hij (by norm_num : |(0:Vec 2) 0| ≤ 1/10)
                (by norm_num : |(0:Vec 2) 1| ≤ 1/10) hD herr0 hh0 hh1
              simpa using h
      have hsum_split : ∑ l ∈ ivs k c, |F (c, l)| =
          |F (c, i)| + |F (c, j)| + ∑ l ∈ (ivs k c).filter (fun l => l ≠ i ∧ l ≠ j), |F (c,l)| := by
        conv_lhs => rw [hlabel_split]
        rw [Finset.sum_union hdisj_labels, hpair]
      calc |∑ p ∈ (pref k).filter (fun p => p.1 = c), F p|
          ≤ ∑ l ∈ ivs k c, |F (c, l)| := hsum_abs
        _ = |F (c, i)| + |F (c, j)| + ∑ l ∈ (ivs k c).filter (fun l => l ≠ i ∧ l ≠ j), |F (c,l)| := hsum_split
        _ = ∑ l ∈ (ivs k c).filter (fun l => l ≠ i ∧ l ≠ j), |F (c,l)| := by
            rw [hFi_zero, hFj_zero]; simp
        _ ≤ 1 / 1000 := htail_abs
    calc |∑ p ∈ pref k, F p|
        = |∑ p ∈ (pref k).filter (fun p => p.1 = c), F p +
            ∑ p ∈ (pref k).filter (fun p => p.1 ≠ c), F p| := by
            rw [fan_sum_pref_split_family K k c F]
      _ ≤ |∑ p ∈ (pref k).filter (fun p => p.1 = c), F p| +
          |∑ p ∈ (pref k).filter (fun p => p.1 ≠ c), F p| := abs_add_le _ _
      _ ≤ 1 / 1000 + 1 / 1000 := by linarith [hsame_abs, hother_sum]
      _ ≤ 1 / 500 := by norm_num
  exact hbound_total

lemma fan_pair_eventually {K : ℕ} (hK : 1 ≤ K) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K)
    {c : Fin 3} {i j : ℤ} (hik : i ∈ ivs k c) (hjk : j ∈ ivs k c) (hij : i < j) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∃ x : Vec 2, IsNondegMode (fanSum K δ k) x ∧
        |fanRes K δ c i x| ≤ 1 / 10 ∧ |fanRes K δ c j x| ≤ 1 / 10 ∧
        ∀ p : Fin 3 × ℤ, p ∈ pref k → p ≠ (c, i) → p ≠ (c, j) →
          1 ≤ |fanRes K δ p.1 p.2 x| := by
  classical
  have hiK : i ∈ ivs K c := fan_ivs_subset hkK c hik
  have hjK : j ∈ ivs K c := fan_ivs_subset hkK c hjk
  have hαne : fanAlpha K c j - fanAlpha K c i ≠ 0 :=
    ne_of_gt (fanDelta_pos hK hiK hjK hij)
  obtain ⟨δD, hδDpos, hDall⟩ := fanChartDi_bounds hK c
  have herr_event : ∃ δE > 0, ∀ δ : ℝ, 0 < δ → δ < δE →
      ∀ l ∈ ivs K c, ∀ y ∈ fanBox,
        |fanSameResChart K δ c i j l y - fanS K c i j l (y 0) (y 1)| ≤ 1 / 8 := by
    apply exists_pos_forall_finset (ivs K c)
      (fun l δ => ∀ y ∈ fanBox,
        |fanSameResChart K δ c i j l y - fanS K c i j l (y 0) (y 1)| ≤ 1 / 8)
    intro l hl
    obtain ⟨δ1, hδ1pos, hδ1⟩ := fan_same_err_small c i j l hαne
    refine ⟨δ1, hδ1pos, ?_⟩
    intro δ hδpos hδlt y hy
    exact hδ1 δ (le_of_lt hδpos) hδlt y hy
  obtain ⟨δE, hδEpos, hE⟩ := herr_event
  let Sother : Finset (Fin 3 × ℤ) := (pref K).filter (fun p => p.1 ≠ c)
  have hother_event : ∃ δO > 0, ∀ δ : ℝ, 0 < δ → δ < δO → ∀ p ∈ Sother,
      (∀ y ∈ fanBox, 1 ≤ |fanRes K δ p.1 p.2 (fanChart K δ c i j (y 0) (y 1))|) ∧
      (∀ y ∈ fanBox, ∀ h : Vec 2, |h 0| ≤ 1 / 10 → |h 1| ≤ 1 / 10 →
        |qR (fanRes K δ p.1 p.2 (fanChart K δ c i j (y 0) (y 1)))| *
          |fanOtherL K δ c i j p.1 p.2 h| ≤ 1 / (1000 * ((K : ℝ) + 1))) ∧
      (∀ y ∈ fanBox, ∀ v : Vec 2,
        |psiR (fanRes K δ p.1 p.2 (fanChart K δ c i j (y 0) (y 1)))| *
          (fanOtherL K δ c i j p.1 p.2 v) ^ 2 ≤
            (1 / (20 * ((K : ℝ) + 1))) * (v 0 ^ 2 + v 1 ^ 2)) := by
    apply exists_pos_forall_finset Sother (fun p δ =>
      (∀ y ∈ fanBox, 1 ≤ |fanRes K δ p.1 p.2 (fanChart K δ c i j (y 0) (y 1))|) ∧
      (∀ y ∈ fanBox, ∀ h : Vec 2, |h 0| ≤ 1 / 10 → |h 1| ≤ 1 / 10 →
        |qR (fanRes K δ p.1 p.2 (fanChart K δ c i j (y 0) (y 1)))| *
          |fanOtherL K δ c i j p.1 p.2 h| ≤ 1 / (1000 * ((K : ℝ) + 1))) ∧
      (∀ y ∈ fanBox, ∀ v : Vec 2,
        |psiR (fanRes K δ p.1 p.2 (fanChart K δ c i j (y 0) (y 1)))| *
          (fanOtherL K δ c i j p.1 p.2 v) ^ 2 ≤
            (1 / (20 * ((K : ℝ) + 1))) * (v 0 ^ 2 + v 1 ^ 2)))
    intro p hp
    have hpne : p.1 ≠ c := (Finset.mem_filter.mp hp).2
    exact fan_other_label_all hK hiK hjK hij p.1 hpne p.2
  obtain ⟨δO, hδOpos, hO⟩ := hother_event
  let X : ℝ := min δE δO
  let δ0 : ℝ := min δD X
  have hδ0pos : 0 < δ0 := lt_min hδDpos (lt_min hδEpos hδOpos)
  have hmem : Set.Ioo (0 : ℝ) δ0 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ0pos
  refine Filter.eventually_of_mem hmem ?_
  intro δ hδmem
  have hδpos : 0 < δ := hδmem.1
  have hδlt : δ < δ0 := hδmem.2
  have hleD : δ0 ≤ δD := min_le_left _ _
  have hleX : δ0 ≤ X := min_le_right _ _
  have hδltD : δ < δD := lt_of_lt_of_le hδlt hleD
  have hδltE : δ < δE := lt_of_lt_of_le hδlt (le_trans hleX (min_le_left _ _))
  have hδltO : δ < δO := lt_of_lt_of_le hδlt (le_trans hleX (min_le_right _ _))
  have hδne : δ ≠ 0 := ne_of_gt hδpos
  have hD : ∀ l ∈ ivs K c, 1 ≤ fanChartDi K δ c l ∧ fanChartDi K δ c l ≤ 2 :=
    hDall δ hδpos hδltD
  have herrY : ∀ l ∈ ivs K c, ∀ y ∈ fanBox,
      |fanRes K δ c l (fanChart K δ c i j (y 0) (y 1)) -
        fanS K c i j l (y 0) (y 1)| ≤ 1 / 8 := by
    intro l hl y hy
    have h := hE δ hδpos hδltE l hl y hy
    rwa [fanSameResChart_eq K δ c i j l hδne hαne y] at h
  have hother : ∀ p ∈ Sother,
      (∀ y ∈ fanBox, 1 ≤ |fanRes K δ p.1 p.2 (fanChart K δ c i j (y 0) (y 1))|) ∧
      (∀ y ∈ fanBox, ∀ h : Vec 2, |h 0| ≤ 1 / 10 → |h 1| ≤ 1 / 10 →
        |qR (fanRes K δ p.1 p.2 (fanChart K δ c i j (y 0) (y 1)))| *
          |fanOtherL K δ c i j p.1 p.2 h| ≤ 1 / (1000 * ((K : ℝ) + 1))) ∧
      (∀ y ∈ fanBox, ∀ v : Vec 2,
        |psiR (fanRes K δ p.1 p.2 (fanChart K δ c i j (y 0) (y 1)))| *
          (fanOtherL K δ c i j p.1 p.2 v) ^ 2 ≤
            (1 / (20 * ((K : ℝ) + 1))) * (v 0 ^ 2 + v 1 ^ 2)) :=
    hO δ hδpos hδltO
  have hzero_mem : (0 : Vec 2) ∈ fanBox := by
    intro kk hkk; change (0 : ℝ) ∈ Set.Icc (-(1 / 10)) (1 / 10); norm_num
  let Φ : Vec 2 → ℝ := fun y => fanSum K δ k (fanChart K δ c i j (y 0) (y 1))
  have hchart_contdiff : ContDiff ℝ 2 (fun y : Vec 2 => fanChart K δ c i j (y 0) (y 1)) := by
    have hfun : (fun y : Vec 2 => fanChart K δ c i j (y 0) (y 1)) =
        fun y : Vec 2 => fanChart K δ c i j 0 0 + fanChartT K δ c i j y := by
      funext y; exact fanChart_eq_base_add K δ c i j hδne hαne y
    rw [hfun]
    exact contDiff_const.add ((fanChartT K δ c i j).contDiff (n := 2))
  have hΦ_contdiff : ContDiff ℝ 2 Φ := by
    dsimp [Φ]
    exact (fanSum_contDiff K δ k).comp hchart_contdiff
  have hΦ_diff : Differentiable ℝ Φ := hΦ_contdiff.differentiable (by norm_num)
  have hΦ_diff2 : Differentiable ℝ (fderiv ℝ Φ) := by
    have hh : ContDiff ℝ (1 : WithTop ℕ∞) (fderiv ℝ Φ) :=
      hΦ_contdiff.fderiv_right (m := 1) (by norm_num)
    exact hh.differentiable (by norm_num)
  have hbox_hess : ∀ y ∈ Set.univ.pi
      (fun i : Fin 2 => Set.Icc ((0 : Fin 2 → ℝ) i - (1 / 10 : ℝ)) ((0 : Fin 2 → ℝ) i + (1 / 10 : ℝ))),
      ∀ v : Vec 2,
        (fderiv ℝ (fderiv ℝ Φ) y v) v ≤ -∑ i : Fin 2, (1 / 2 : ℝ) * (v i) ^ 2 := by
    intro y hy v
    have hybox : y ∈ fanBox := by
      intro kk hkk
      have h := hy (i := kk) (by simp)
      simp only [Set.mem_Icc, Pi.zero_apply] at h ⊢
      constructor <;> linarith [h.1, h.2]
    have hother_hess : ∀ p, p ∈ (pref K).filter (fun p => p.1 ≠ c) → ∀ v : Vec 2,
        |psiR (fanRes K δ p.1 p.2 (fanChart K δ c i j (y 0) (y 1)))| *
          (fanOtherL K δ c i j p.1 p.2 v) ^ 2 ≤
            (1 / (20 * ((K : ℝ) + 1))) * (v 0 ^ 2 + v 1 ^ 2) := by
      intro p hp v
      have hpS : p ∈ Sother := hp
      exact (hother p hpS).2.2 y hybox v
    have hh := fanPhi_hessian_le hK hkK hiK hjK hik hjk hij hδne hαne hybox hD
      (fun l hl => herrY l hl y hybox) hother_hess v
    rw [Fin.sum_univ_two]
    calc (fderiv ℝ (fderiv ℝ Φ) y v) v ≤ -(1 / 2) * (v 0 ^ 2 + v 1 ^ 2) := hh
      _ = -((1 / 2) * v 0 ^ 2 + (1 / 2) * v 1 ^ 2) := by ring
  have hgrad_bound : ∀ h : Vec 2,
      (∀ i : Fin 2, |h i| ≤ (1 / 10 : ℝ)) → |fderiv ℝ Φ 0 h| ≤ 1 / 500 := by
    intro h hh
    have hh0 : |h 0| ≤ 1 / 10 := hh 0
    have hh1 : |h 1| ≤ 1 / 10 := hh 1
    have herr0 : ∀ l ∈ ivs K c, |fanRes K δ c l (fanChart K δ c i j 0 0) -
        fanS K c i j l 0 0| ≤ 1 / 8 := by
      intro l hl
      have h := herrY l hl 0 hzero_mem
      simpa using h
    have hother_h : ∀ p, p ∈ (pref K).filter (fun p => p.1 ≠ c) → ∀ h : Vec 2,
        |h 0| ≤ 1 / 10 → |h 1| ≤ 1 / 10 →
          |qR (fanRes K δ p.1 p.2 (fanChart K δ c i j 0 0))| *
            |fanOtherL K δ c i j p.1 p.2 h| ≤ 1 / (1000 * ((K : ℝ) + 1)) := by
      intro p hp h h0 h1
      have hpS : p ∈ Sother := hp
      have hb := (hother p hpS).2.1 0 hzero_mem h h0 h1
      simpa using hb
    have hgrad := fanPhi_grad_le hK hkK hiK hjK hik hjk hij hδne hαne hD
      herr0 hother_h hh0 hh1
    simpa [Φ] using hgrad
  obtain ⟨y, hyint, hymodeΦ⟩ := box_crit_persist (n := 2) Φ
    (0 : Fin 2 → ℝ) (fun _ : Fin 2 => (1 / 10 : ℝ)) (fun _ : Fin 2 => (1 / 2 : ℝ))
    hΦ_diff hΦ_diff2 (by intro i; norm_num) (by intro i; norm_num)
    hbox_hess (1 / 500) hgrad_bound (by intro i; norm_num)
  let x : Vec 2 := fanChart K δ c i j (y 0) (y 1)
  have hy0abs : |y 0| ≤ 1 / 10 := by
    have h := hyint 0
    have h' : |y 0| < 1 / 10 := by simpa using h
    exact le_of_lt h'
  have hy1abs : |y 1| ≤ 1 / 10 := by
    have h := hyint 1
    have h' : |y 1| < 1 / 10 := by simpa using h
    exact le_of_lt h'
  have hybox : y ∈ fanBox := by
    intro kk hkk
    have h := hyint kk
    have h' : |y kk| < 1 / 10 := by simpa using h
    have hlt := abs_lt.mp h'
    exact ⟨by linarith [hlt.1], le_of_lt hlt.2⟩
  have hΦbase_eq : (fun z : Vec 2 => fanSum K δ k (fanChart K δ c i j 0 0 + fanChartT K δ c i j z)) = Φ := by
    funext z
    dsimp [Φ]
    rw [fanChart_eq_base_add K δ c i j hδne hαne z]
  have hΦbase_cont : ContDiff ℝ 2 (fun z : Vec 2 => fanSum K δ k (fanChart K δ c i j 0 0 + fanChartT K δ c i j z)) := by
    rw [hΦbase_eq]; exact hΦ_contdiff
  have hΦbase_mode : IsNondegMode (fun z : Vec 2 => fanSum K δ k (fanChart K δ c i j 0 0 + fanChartT K δ c i j z)) y := by
    rw [hΦbase_eq]; exact hymodeΦ
  have hmode_base := fan_affine_mode_transfer (fanSum K δ k) (fanChartT K δ c i j)
    (fanChart K δ c i j 0 0) y (fanChartT_surjective K δ c i j hδne hαne)
    (fanSum_contDiff K δ k) hΦbase_cont hΦbase_mode
  have hx_eq : fanChart K δ c i j 0 0 + fanChartT K δ c i j y = x := by
    dsimp [x]; rw [fanChart_eq_base_add K δ c i j hδne hαne y]
  have hmode_x : IsNondegMode (fanSum K δ k) x := by
    rw [← hx_eq]; exact hmode_base
  have hres_i : |fanRes K δ c i x| ≤ 1 / 10 := by
    have h := fanChart_res_i K δ c i j (y 0) (y 1) hδne hαne
    dsimp [x]; rw [h]; exact hy0abs
  have hres_j : |fanRes K δ c j x| ≤ 1 / 10 := by
    have h := fanChart_res_j K δ c i j (y 0) (y 1) hδne hαne
    dsimp [x]; rw [h]; exact hy1abs
  have hsep : ∀ p : Fin 3 × ℤ, p ∈ pref k → p ≠ (c, i) → p ≠ (c, j) →
      1 ≤ |fanRes K δ p.1 p.2 x| := by
    intro p hp hpnei hpnej
    by_cases hpc : p.1 = c
    · have hp2 : p.2 ∈ ivs k c := by
        have hmem := (mem_pref k p.1 p.2).mp hp
        simpa [hpc] using hmem
      have hlne : p.2 ≠ i ∧ p.2 ≠ j := by
        constructor
        · intro hpi; apply hpnei; exact Prod.ext hpc hpi
        · intro hpj; apply hpnej; exact Prod.ext hpc hpj
      have hlivsK : p.2 ∈ ivs K c := fan_ivs_subset hkK c hp2
      have herr_l := herrY p.2 hlivsK y hybox
      have hS := fanS_abs_ge_nine_eighth hK hiK hjK hlivsK hij hlne hy0abs hy1abs
      have h1 : (1 : ℝ) ≤ |fanRes K δ c p.2 (fanChart K δ c i j (y 0) (y 1))| :=
        fan_abs_ge_of_abs_sub_le herr_l (by linarith)
      dsimp [x]
      rw [hpc]
      exact h1
    · have hpS : p ∈ Sother := Finset.mem_filter.mpr ⟨fan_pref_mono hkK hp, hpc⟩
      have hsep_p := (hother p hpS).1 y hybox
      dsimp [x]
      exact hsep_p
  exact ⟨x, hmode_x, hres_i, hres_j, hsep⟩

theorem fan_pair_modes (K : ℕ) (hK : 1 ≤ K) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ k : ℕ, 1 ≤ k → k ≤ K →
        ∀ (c : Fin 3) (i j : ℤ), i < j → i ∈ ivs k c → j ∈ ivs k c →
          ∃ x : Vec 2, IsNondegMode (fanSum K δ k) x ∧
            |fanRes K δ c i x| ≤ 1 / 10 ∧ |fanRes K δ c j x| ≤ 1 / 10 ∧
            ∀ (p : Fin 3 × ℤ), p ∈ pref k → p ≠ (c, i) → p ≠ (c, j) →
              1 ≤ |fanRes K δ p.1 p.2 x| := by
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ k ∈ Finset.Icc 1 K, ∀ c : Fin 3,
        ∀ i ∈ ivs k c, ∀ j ∈ ivs k c, i < j →
          ∃ x : Vec 2, IsNondegMode (fanSum K δ k) x ∧
            |fanRes K δ c i x| ≤ 1 / 10 ∧ |fanRes K δ c j x| ≤ 1 / 10 ∧
            ∀ (p : Fin 3 × ℤ), p ∈ pref k → p ≠ (c, i) → p ≠ (c, j) →
              1 ≤ |fanRes K δ p.1 p.2 x| := by
    rw [Filter.eventually_all_finset]
    intro k hk
    rw [Filter.eventually_all]
    intro c
    rw [Filter.eventually_all_finset]
    intro i hi
    rw [Filter.eventually_all_finset]
    intro j hj
    by_cases hij : i < j
    · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
      filter_upwards [fan_pair_eventually hK hk1 hkK hi hj hij] with δ hδ
      intro _; exact hδ
    · exact Filter.Eventually.of_forall (fun δ h => absurd h hij)
  rw [Filter.eventually_iff] at hev
  obtain ⟨ε, hεpos, hε⟩ := (Metric.mem_nhdsWithin_iff.mp hev)
  refine ⟨ε, hεpos, ?_⟩
  intro δ hδpos hδε k hk1 hkK c i j hij hik hjk
  have hk_mem : k ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hk1, hkK⟩
  have hmem : δ ∈ Metric.ball (0 : ℝ) ε ∩ Set.Ioi (0 : ℝ) := by
    constructor
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδpos]
      exact hδε
    · exact hδpos
  have h := hε hmem k hk_mem c i hik j hjk hij
  simpa using h

end GmmUniversal
