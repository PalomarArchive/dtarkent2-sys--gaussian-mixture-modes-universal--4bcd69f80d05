module

public import Lemmas.Planar.TgAltNew
public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3000000
open Filter
open scoped Topology

namespace GmmUniversal

lemma detTg_mul_D_eq (K : ℕ) (δ : ℝ) (p q : Fin 3 × ℤ) :
    detTg K δ p q * (tgD K δ p.1 p.2 * tgD K δ q.1 q.2) =
      (dirn p.1 0 * dirn q.1 1 - dirn q.1 0 * dirn p.1 1) +
      ((fanAlpha K q.1 q.2 * (dirn p.1 0 * dirt q.1 1 - dirt q.1 0 * dirn p.1 1) +
        fanAlpha K p.1 p.2 * (dirt p.1 0 * dirn q.1 1 - dirn q.1 0 * dirt p.1 1)) * δ) +
      (fanAlpha K p.1 p.2 * fanAlpha K q.1 q.2 *
        (dirt p.1 0 * dirt q.1 1 - dirt q.1 0 * dirt p.1 1)) * δ ^ 2 := by
  unfold detTg tgN tgSlope
  field_simp [tgD_ne K δ p.1 p.2, tgD_ne K δ q.1 q.2]
  ring

lemma dirn_dirt_det_one (c : Fin 3) :
    dirn c 0 * dirt c 1 - dirt c 0 * dirn c 1 = 1 := by
  fin_cases c <;> simp [dirn, dirt] <;> ring_nf <;>
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] <;> norm_num

lemma dirn_dirn_det_ne (c c' : Fin 3) (h : c ≠ c') :
    dirn c 0 * dirn c' 1 - dirn c' 0 * dirn c 1 ≠ 0 := by
  have hs : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  fin_cases c <;> fin_cases c' <;> simp at h <;> simp [dirn] <;>
    field_simp [hs] <;> norm_num

lemma fanAlpha_lt_ivs (K : ℕ) (hK : 1 ≤ K) (c : Fin 3) {i j : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hij : i < j) :
    fanAlpha K c i < fanAlpha K c j := by
  have hB : 1 < 20 * (K : ℝ) := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  simp only [ivs, Finset.mem_Icc] at hi hj
  unfold fanAlpha
  apply pow_lt_pow_right₀ hB
  have h1 : ((i - (iv K c).1).toNat : ℤ) = i - (iv K c).1 :=
    Int.toNat_of_nonneg (by omega)
  have h2 : ((j - (iv K c).1).toNat : ℤ) = j - (iv K c).1 :=
    Int.toNat_of_nonneg (by omega)
  omega

lemma fanAlpha_ne_ivs (K : ℕ) (hK : 1 ≤ K) (c : Fin 3) {i j : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hij : i ≠ j) :
    fanAlpha K c i ≠ fanAlpha K c j := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ne_of_lt (fanAlpha_lt_ivs K hK c hi hj hlt)
  · exact ne_of_gt (fanAlpha_lt_ivs K hK c hj hi hgt)

noncomputable def tgBadPoly (K : ℕ) (p q : Fin 3 × ℤ) : Polynomial ℝ :=
  Polynomial.C (dirn p.1 0 * dirn q.1 1 - dirn q.1 0 * dirn p.1 1) +
  Polynomial.C ((fanAlpha K q.1 q.2 * (dirn p.1 0 * dirt q.1 1 - dirt q.1 0 * dirn p.1 1) +
    fanAlpha K p.1 p.2 * (dirt p.1 0 * dirn q.1 1 - dirn q.1 0 * dirt p.1 1))) * Polynomial.X +
  Polynomial.C (fanAlpha K p.1 p.2 * fanAlpha K q.1 q.2 *
    (dirt p.1 0 * dirt q.1 1 - dirt q.1 0 * dirt p.1 1)) * Polynomial.X ^ 2

lemma tgBadPoly_eval (K : ℕ) (p q : Fin 3 × ℤ) (δ : ℝ) :
    (tgBadPoly K p q).eval δ =
      (dirn p.1 0 * dirn q.1 1 - dirn q.1 0 * dirn p.1 1) +
      ((fanAlpha K q.1 q.2 * (dirn p.1 0 * dirt q.1 1 - dirt q.1 0 * dirn p.1 1) +
        fanAlpha K p.1 p.2 * (dirt p.1 0 * dirn q.1 1 - dirn q.1 0 * dirt p.1 1)) * δ) +
      (fanAlpha K p.1 p.2 * fanAlpha K q.1 q.2 *
        (dirt p.1 0 * dirt q.1 1 - dirt q.1 0 * dirt p.1 1)) * δ ^ 2 := by
  simp [tgBadPoly]

lemma tgBadPoly_ne {K : ℕ} (hK : 1 ≤ K) {p q : Fin 3 × ℤ}
    (hp : p ∈ pref K) (hq : q ∈ pref K) (hpq : p ≠ q) : tgBadPoly K p q ≠ 0 := by
  intro hzero
  have hdet0 := congrArg (fun P : Polynomial ℝ => P.eval 0) hzero
  rw [tgBadPoly_eval] at hdet0
  norm_num at hdet0
  have hdet1 := congrArg (fun P : Polynomial ℝ => P.eval 1) hzero
  rw [tgBadPoly_eval] at hdet1
  norm_num at hdet1
  by_cases hcc : p.1 = q.1
  · have hij : p.2 ≠ q.2 := by
      intro hij
      apply hpq
      exact Prod.ext hcc hij
    have hpmem : p.2 ∈ ivs K p.1 := (mem_pref K p.1 p.2).mp hp
    have hqmem : q.2 ∈ ivs K p.1 := by
      simpa [hcc] using (mem_pref K q.1 q.2).mp hq
    have hαne := fanAlpha_ne_ivs K hK p.1 hpmem hqmem hij
    have hdir : dirn p.1 0 * dirn q.1 1 - dirn q.1 0 * dirn p.1 1 = 0 := by
      simp [hcc]
    have hdirt : dirt p.1 0 * dirt q.1 1 - dirt q.1 0 * dirt p.1 1 = 0 := by
      simp [hcc]
    have hdir_dirt : dirn p.1 0 * dirt q.1 1 - dirt q.1 0 * dirn p.1 1 = 1 := by
      simpa [hcc] using dirn_dirt_det_one p.1
    have hdirt_dirn : dirt p.1 0 * dirn q.1 1 - dirn q.1 0 * dirt p.1 1 = -1 := by
      have h := dirn_dirt_det_one p.1
      rw [hcc] at h ⊢
      linarith
    have hb : (fanAlpha K q.1 q.2 * (dirn p.1 0 * dirt q.1 1 - dirt q.1 0 * dirn p.1 1) +
        fanAlpha K p.1 p.2 * (dirt p.1 0 * dirn q.1 1 - dirn q.1 0 * dirt p.1 1)) =
        fanAlpha K q.1 q.2 - fanAlpha K p.1 p.2 := by
      rw [hdir_dirt, hdirt_dirn, mul_one, mul_neg_one]
      ring
    have hc2 : fanAlpha K p.1 p.2 * fanAlpha K q.1 q.2 *
        (dirt p.1 0 * dirt q.1 1 - dirt q.1 0 * dirt p.1 1) = 0 := by
      rw [hdirt]
      simp
    rw [hdir, hb, hc2] at hdet1
    norm_num at hdet1
    have hαeq : fanAlpha K p.1 p.2 = fanAlpha K q.1 q.2 := by linarith
    exact hαne (by simpa [hcc] using hαeq)
  · exact dirn_dirn_det_ne p.1 q.1 hcc hdet0

end GmmUniversal
