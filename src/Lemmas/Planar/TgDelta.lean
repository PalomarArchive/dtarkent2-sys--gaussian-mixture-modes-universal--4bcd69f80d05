module

public import Lemmas.Planar.Defs
public import Lemmas.Planar.RidgeDefs
public import Lemmas.Planar.List
public import Lemmas.Planar.FanConv
public import Lemmas.Analysis.ModePersist
public import Lemmas.Planar.ToGaussian
public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter
open scoped Topology

namespace GmmUniversal

noncomputable def det2 (u v : Vec 2) : ℝ := u 0 * v 1 - u 1 * v 0

theorem det2_add_smul (u v u' v' : Vec 2) (s t : ℝ) :
    det2 (fun j => u j + s * v j) (fun j => u' j + t * v' j) =
      det2 u u' + t * det2 u v' + s * det2 v u' + s * t * det2 v v' := by
  simp [det2]
  ring

theorem det2_self (u : Vec 2) : det2 u u = 0 := by
  simp [det2]; ring

theorem det2_dirn_dirt (c : Fin 3) : det2 (dirn c) (dirt c) = 1 := by
  fin_cases c <;> simp [det2, dirn, dirt] <;>
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

theorem det2_dirt_dirn (c : Fin 3) : det2 (dirt c) (dirn c) = -1 := by
  fin_cases c <;> simp [det2, dirn, dirt] <;>
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

theorem det2_dirn_dirn_ne (c c' : Fin 3) (h : c ≠ c') :
    det2 (dirn c) (dirn c') ≠ 0 := by
  fin_cases c <;> fin_cases c'
  all_goals
    simp_all [det2, dirn]
    try (intro hh; nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)])

theorem det2_dirt_dirt_ne (c c' : Fin 3) (h : c ≠ c') :
    det2 (dirt c) (dirt c') ≠ 0 := by
  fin_cases c <;> fin_cases c'
  all_goals
    simp_all [det2, dirt]
    try (intro hh; nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)])

theorem fanAlpha_pos (K : ℕ) (hK : 1 ≤ K) (c : Fin 3) (i : ℤ) : 0 < fanAlpha K c i := by
  unfold fanAlpha
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  positivity

theorem fanAlpha_ne (K : ℕ) (hK : 1 ≤ K) (c : Fin 3) {i j : ℤ}
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c) (hij : i ≠ j) :
    fanAlpha K c i ≠ fanAlpha K c j := by
  intro heq
  unfold fanAlpha at heq
  have hb0 : 0 < (20 * (K : ℝ)) := by
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    positivity
  have hb1 : (20 * (K : ℝ)) ≠ 1 := by
    have hK' : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    nlinarith
  have hinj : Function.Injective (fun n : ℕ => (20 * (K : ℝ)) ^ n) :=
    pow_right_injective₀ hb0 hb1
  have hexp := hinj heq
  have hi_ge : (iv K c).1 ≤ i :=
    (Finset.mem_Icc.mp (by simpa [ivs] using hi)).1
  have hj_ge : (iv K c).1 ≤ j :=
    (Finset.mem_Icc.mp (by simpa [ivs] using hj)).1
  have hito : (((i - (iv K c).1).toNat : ℤ)) = i - (iv K c).1 := by
    apply Int.toNat_of_nonneg; omega
  have hjto : (((j - (iv K c).1).toNat : ℤ)) = j - (iv K c).1 := by
    apply Int.toNat_of_nonneg; omega
  have hexpZ : ((i - (iv K c).1).toNat : ℤ) = ((j - (iv K c).1).toNat : ℤ) := by
    exact_mod_cast hexp
  omega

noncomputable def tgNum (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (c' : Fin 3) (j : ℤ) : ℝ :=
  det2 (fun l => dirn c l + (δ * fanAlpha K c i) * dirt c l)
       (fun l => dirn c' l + (δ * fanAlpha K c' j) * dirt c' l)

noncomputable def detPoly (K : ℕ) (c : Fin 3) (i : ℤ) (c' : Fin 3) (j : ℤ) : Polynomial ℝ :=
  Polynomial.monomial 0 (det2 (dirn c) (dirn c')) +
    Polynomial.monomial 1 (fanAlpha K c i * det2 (dirt c) (dirn c') +
      fanAlpha K c' j * det2 (dirn c) (dirt c')) +
    Polynomial.monomial 2 (fanAlpha K c i * fanAlpha K c' j * det2 (dirt c) (dirt c'))

theorem tgNum_eq_detPoly (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (c' : Fin 3) (j : ℤ) :
    tgNum K δ c i c' j = (detPoly K c i c' j).eval δ := by
  simp only [tgNum, detPoly, det2, Polynomial.eval_add, Polynomial.eval_monomial]
  ring

theorem det2_tgN_eq (K : ℕ) (δ : ℝ) (c : Fin 3) (i : ℤ) (c' : Fin 3) (j : ℤ) :
    det2 (tgN K δ c i) (tgN K δ c' j) =
      tgNum K δ c i c' j / (tgD K δ c i * tgD K δ c' j) := by
  simp only [det2, tgN, tgNum, tgSlope]
  field_simp [tgD_ne]

theorem detPoly_ne_zero (K : ℕ) (hK : 1 ≤ K) (c : Fin 3) (i : ℤ) (c' : Fin 3) (j : ℤ)
    (hi : i ∈ ivs K c) (hj : j ∈ ivs K c') (hpq : (c, i) ≠ (c', j)) :
    detPoly K c i c' j ≠ 0 := by
  by_cases hcc : c = c'
  · subst hcc
    have hij : i ≠ j := by intro h; apply hpq; rw [h]
    have hα : fanAlpha K c i ≠ fanAlpha K c j := fanAlpha_ne K hK c hi hj hij
    intro hpzero
    have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff 1) hpzero
    simp [detPoly, Polynomial.coeff_monomial, det2_dirn_dirt, det2_dirt_dirn] at hcoeff
    apply hα
    linarith
  · intro hpzero
    have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff 2) hpzero
    simp [detPoly, Polynomial.coeff_monomial] at hcoeff
    have hprod : fanAlpha K c i * fanAlpha K c' j * det2 (dirt c) (dirt c') = 0 := by
      rcases hcoeff with (h | h) | h <;> simp [h]
    have hC2 : fanAlpha K c i * fanAlpha K c' j * det2 (dirt c) (dirt c') ≠ 0 :=
      mul_ne_zero (mul_ne_zero (ne_of_gt (fanAlpha_pos K hK c i))
        (ne_of_gt (fanAlpha_pos K hK c' j))) (det2_dirt_dirt_ne c c' hcc)
    exact hC2 hprod

lemma pref_zero_eq_empty : pref 0 = ∅ := by
  ext p
  obtain ⟨c, i⟩ := p
  simp [mem_pref, ivs, iv]

theorem exists_generic_delta (K : ℕ) (delta0 eps : ℝ)
    (hdelta0 : 0 < delta0) (heps : 0 < eps) :
    ∃ delta : ℝ, delta0 < delta ∧ delta < delta0 + eps ∧
      (∀ p ∈ pref K, ∀ q ∈ pref K, p ≠ q →
        det2 (tgN K delta p.1 p.2) (tgN K delta q.1 q.2) ≠ 0) ∧
      ∃ theta : ℝ, 0 < theta ∧
        ∀ p ∈ pref K, ∀ q ∈ pref K, p ≠ q →
          theta ≤ |det2 (tgN K delta p.1 p.2) (tgN K delta q.1 q.2)| := by
  by_cases hK0 : K = 0
  · subst hK0
    refine ⟨delta0 + eps / 2, by linarith, by linarith, ?_, ?_⟩
    · intro p hp
      simp [pref_zero_eq_empty] at hp
    · refine ⟨1, one_pos, ?_⟩
      intro p hp
      simp [pref_zero_eq_empty] at hp
  · have hK : 1 ≤ K := by omega
    let Pairs : Finset ((Fin 3 × ℤ) × (Fin 3 × ℤ)) :=
      ((pref K) ×ˢ (pref K)).filter (fun r => r.1 ≠ r.2)
    let Bad : Set ℝ := {δ | ∃ r ∈ Pairs,
      (detPoly K r.1.1 r.1.2 r.2.1 r.2.2).IsRoot δ}
    have hBad : Bad.Finite := by
      let T : ((Fin 3 × ℤ) × (Fin 3 × ℤ)) → Set ℝ :=
        fun r => {δ | (detPoly K r.1.1 r.1.2 r.2.1 r.2.2).IsRoot δ}
      have hT : ∀ r ∈ (Pairs : Set _), (T r).Finite := by
        intro r hr
        have hrP : r ∈ Pairs := hr
        have hr' := Finset.mem_filter.mp hrP
        have hprod := Finset.mem_product.mp hr'.1
        obtain ⟨p, q⟩ := r
        have hpiv : p.2 ∈ ivs K p.1 := (mem_pref K p.1 p.2).mp hprod.1
        have hqiv : q.2 ∈ ivs K q.1 := (mem_pref K q.1 q.2).mp hprod.2
        exact Polynomial.finite_setOfPred_isRoot
          (detPoly_ne_zero K hK p.1 p.2 q.1 q.2 hpiv hqiv hr'.2)
      have hunion : (⋃ r ∈ (Pairs : Set _), T r).Finite :=
        (Finset.finite_toSet Pairs).biUnion hT
      convert hunion using 1
      ext δ
      simp only [Bad, T, Set.mem_iUnion, Finset.mem_coe, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨r, hr, h⟩; exact ⟨r, hr, h⟩
      · rintro ⟨r, hr, h⟩; exact ⟨r, hr, h⟩
    have hnotsub : ¬ (Set.Ioo delta0 (delta0 + eps)) ⊆ Bad := by
      intro hsub
      exact (Set.Ioo_infinite (show delta0 < delta0 + eps by linarith))
        (hBad.subset hsub)
    rw [Set.not_subset] at hnotsub
    obtain ⟨δ, hδIoo, hδnot⟩ := hnotsub
    have hδgt : delta0 < δ := hδIoo.1
    have hδlt : δ < delta0 + eps := hδIoo.2
    have hδpos : 0 < δ := lt_trans hdelta0 hδgt
    have hdetpos : ∀ p ∈ pref K, ∀ q ∈ pref K, p ≠ q →
        0 < |det2 (tgN K δ p.1 p.2) (tgN K δ q.1 q.2)| := by
      intro p hp q hq hpq
      have hpiv : p.2 ∈ ivs K p.1 := (mem_pref K p.1 p.2).mp hp
      have hqiv : q.2 ∈ ivs K q.1 := (mem_pref K q.1 q.2).mp hq
      have hpolyroot : ¬ (detPoly K p.1 p.2 q.1 q.2).IsRoot δ := by
        intro hroot
        apply hδnot
        refine ⟨(p, q), ?_, hroot⟩
        simp [Pairs, hp, hq, hpq]
      have hnum_ne : tgNum K δ p.1 p.2 q.1 q.2 ≠ 0 := by
        intro hzero
        apply hpolyroot
        change (detPoly K p.1 p.2 q.1 q.2).eval δ = 0
        rw [← tgNum_eq_detPoly]
        exact hzero
      rw [det2_tgN_eq K δ p.1 p.2 q.1 q.2]
      have hden : tgD K δ p.1 p.2 * tgD K δ q.1 q.2 ≠ 0 :=
        mul_ne_zero (tgD_ne K δ p.1 p.2) (tgD_ne K δ q.1 q.2)
      exact abs_pos.mpr (div_ne_zero hnum_ne hden)
    refine ⟨δ, hδgt, hδlt, ?_, ?_⟩
    · intro p hp q hq hpq
      exact abs_pos.mp (hdetpos p hp q hq hpq)
    · by_cases hPairs : Pairs.Nonempty
      · let val : ((Fin 3 × ℤ) × (Fin 3 × ℤ)) → ℝ := fun r =>
          |det2 (tgN K δ r.1.1 r.1.2) (tgN K δ r.2.1 r.2.2)|
        refine ⟨Pairs.inf' hPairs val, ?_, ?_⟩
        · rw [Finset.lt_inf'_iff hPairs]
          intro r hr
          have hr' := Finset.mem_filter.mp (hr : r ∈ Pairs)
          have hprod := Finset.mem_product.mp hr'.1
          exact hdetpos r.1 hprod.1 r.2 hprod.2 hr'.2
        · intro p hp q hq hpq
          have hmem : (p, q) ∈ Pairs := by
            simp [Pairs, hp, hq, hpq]
          exact Finset.inf'_le val hmem
      · refine ⟨1, one_pos, ?_⟩
        intro p hp q hq hpq
        have hmem : (p, q) ∈ Pairs := by
          simp [Pairs, hp, hq, hpq]
        exact absurd ⟨(p, q), hmem⟩ hPairs

theorem continuous_fderiv_fanExp_shift (K : ℕ) (c : Fin 3) (i : ℤ) (delta0 : ℝ) :
    Continuous (fun z : ℝ × Vec 2 => fderiv ℝ (fanExp K (delta0 + z.1) c i) z.2) := by
  have h1 : Continuous (fun z : ℝ × Vec 2 => fderiv ℝ (fanExp K z.1 c i) z.2) :=
    continuous_fderiv_fanExp K c i
  have hmap : Continuous (fun z : ℝ × Vec 2 => (delta0 + z.1, z.2)) :=
    Continuous.prodMk (continuous_const.add continuous_fst) continuous_snd
  simpa [Function.comp_def] using h1.comp hmap

theorem continuous_hessian_fanExp_apply_shift (K : ℕ) (c : Fin 3) (i : ℤ) (a : Fin 2)
    (delta0 : ℝ) :
    Continuous (fun z : ℝ × Vec 2 =>
      (fderiv ℝ (fderiv ℝ (fanExp K (delta0 + z.1) c i)) z.2) (Pi.single a (1 : ℝ))) := by
  have h1 := continuous_hessian_fanExp_apply K c i a
  have hmap : Continuous (fun z : ℝ × Vec 2 => (delta0 + z.1, z.2)) :=
    Continuous.prodMk (continuous_const.add continuous_fst) continuous_snd
  simpa [Function.comp_def] using h1.comp hmap

theorem shift_uniform_sum_fderiv (K k : ℕ) (delta0 : ℝ) (x0 : Vec 2) (R : ℝ) :
    ∀ η > 0, ∀ᶠ δ in nhds (0 : ℝ), ∀ x : Vec 2, dist x x0 ≤ R →
      ‖fderiv ℝ (fanSum K (delta0 + δ) k) x - fderiv ℝ (fanSum K delta0 k) x‖ ≤ η := by
  intro η hη
  let G1 : (Fin 3 × ℤ) → ℝ → Vec 2 → (Vec 2 →L[ℝ] ℝ) :=
    fun p δ x => fderiv ℝ (fanExp K (delta0 + δ) p.1 p.2) x -
      fderiv ℝ (fanExp K delta0 p.1 p.2) x
  have hG1 : ∀ p : Fin 3 × ℤ, Continuous (fun z : ℝ × Vec 2 => G1 p z.1 z.2) := by
    intro p
    have h1 : Continuous (fun z : ℝ × Vec 2 =>
        fderiv ℝ (fanExp K (delta0 + z.1) p.1 p.2) z.2) :=
      continuous_fderiv_fanExp_shift K p.1 p.2 delta0
    have h2 : Continuous (fun z : ℝ × Vec 2 =>
        fderiv ℝ (fanExp K delta0 p.1 p.2) z.2) := by
      have hg : Continuous (fun z : ℝ × Vec 2 => ((delta0 : ℝ), z.2)) :=
        Continuous.prodMk (continuous_const : Continuous (fun _ : ℝ × Vec 2 => (delta0 : ℝ)))
          continuous_snd
      have h := (continuous_fderiv_fanExp K p.1 p.2).comp hg
      simpa [Function.comp_def] using h
    exact h1.sub h2
  have hG10 : ∀ p x, dist x x0 ≤ R → G1 p 0 x = 0 := by
    intro p x hx
    simp [G1]
  have hper : ∀ (p : Fin 3 × ℤ), ∀ ε : ℝ, 0 < ε → ∀ᶠ δ in nhds (0 : ℝ),
      ∀ x : Vec 2, dist x x0 ≤ R → ‖G1 p δ x‖ ≤ ε := by
    intro p ε hε
    exact fan_uniform_zero (fun δ x => G1 p δ x) (hG1 p) x0 R (hG10 p) ε hε
  let ε : ℝ := η / ((pref k).card + 1)
  have hεpos : 0 < ε := by
    apply div_pos hη
    have : (0 : ℝ) ≤ (pref k).card := Nat.cast_nonneg _
    linarith
  have hev : ∀ᶠ δ in nhds (0 : ℝ), ∀ p ∈ pref k, ∀ x : Vec 2, dist x x0 ≤ R →
      ‖G1 p δ x‖ ≤ ε := by
    rw [eventually_all_finset]
    intro p hp
    exact hper p ε hεpos
  filter_upwards [hev] with δ hδ
  intro x hx
  have hdiff : fderiv ℝ (fanSum K (delta0 + δ) k) x - fderiv ℝ (fanSum K delta0 k) x =
      ∑ p ∈ pref k, G1 p δ x := by
    rw [fanSum_fderiv K (delta0 + δ) k x, fanSum_fderiv K delta0 k x, Finset.sum_sub_distrib]
  rw [hdiff]
  calc ‖∑ p ∈ pref k, G1 p δ x‖
      ≤ ∑ p ∈ pref k, ‖G1 p δ x‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ pref k, ε := Finset.sum_le_sum (fun p hp => hδ p hp x hx)
    _ = ((pref k).card : ℝ) * ε := by
        rw [Finset.sum_const, nsmul_eq_mul]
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

theorem shift_uniform_sum_hessian (K k : ℕ) (delta0 : ℝ) (x0 : Vec 2) (R : ℝ) :
    ∀ η > 0, ∀ᶠ δ in nhds (0 : ℝ), ∀ x : Vec 2, dist x x0 ≤ R →
      ‖fderiv ℝ (fderiv ℝ (fanSum K (delta0 + δ) k)) x -
        fderiv ℝ (fderiv ℝ (fanSum K delta0 k)) x‖ ≤ η := by
  intro η hη
  let G2 : (Fin 3 × ℤ) → Fin 2 → ℝ → Vec 2 → (Vec 2 →L[ℝ] ℝ) :=
    fun p a δ x => (fderiv ℝ (fderiv ℝ (fanExp K (delta0 + δ) p.1 p.2)) x) (Pi.single a (1 : ℝ)) -
      (fderiv ℝ (fderiv ℝ (fanExp K delta0 p.1 p.2)) x) (Pi.single a (1 : ℝ))
  have hG2 : ∀ p a, Continuous (fun z : ℝ × Vec 2 => G2 p a z.1 z.2) := by
    intro p a
    have h1 : Continuous (fun z : ℝ × Vec 2 =>
        (fderiv ℝ (fderiv ℝ (fanExp K (delta0 + z.1) p.1 p.2)) z.2)
          (Pi.single a (1 : ℝ))) :=
      continuous_hessian_fanExp_apply_shift K p.1 p.2 a delta0
    have hg : Continuous (fun z : ℝ × Vec 2 => ((delta0 : ℝ), z.2)) :=
      Continuous.prodMk (continuous_const : Continuous (fun _ : ℝ × Vec 2 => (delta0 : ℝ)))
        continuous_snd
    have h2 : Continuous (fun z : ℝ × Vec 2 =>
        (fderiv ℝ (fderiv ℝ (fanExp K delta0 p.1 p.2)) z.2)
          (Pi.single a (1 : ℝ))) := by
      have h := (continuous_hessian_fanExp_apply K p.1 p.2 a).comp hg
      simpa [Function.comp_def] using h
    exact h1.sub h2
  have hG20 : ∀ p a x, dist x x0 ≤ R → G2 p a 0 x = 0 := by
    intro p a x hx
    simp [G2]
  have hper : ∀ (p : Fin 3 × ℤ) (a : Fin 2), ∀ ε : ℝ, 0 < ε → ∀ᶠ δ in nhds (0 : ℝ),
      ∀ x : Vec 2, dist x x0 ≤ R → ‖G2 p a δ x‖ ≤ ε := by
    intro p a ε hε
    exact fan_uniform_zero (fun δ x => G2 p a δ x) (hG2 p a) x0 R (hG20 p a) ε hε
  let ε : ℝ := η / (2 * ((pref k).card + 1))
  have hεpos : 0 < ε := by
    apply div_pos hη
    have hcard : (0 : ℝ) ≤ (pref k).card := Nat.cast_nonneg _
    linarith
  have hev : ∀ᶠ δ in nhds (0 : ℝ), ∀ p ∈ pref k, ∀ a : Fin 2,
      ∀ x : Vec 2, dist x x0 ≤ R → ‖G2 p a δ x‖ ≤ ε := by
    rw [eventually_all_finset]
    intro p hp
    have he0 : ∀ᶠ δ in nhds (0 : ℝ), ∀ x : Vec 2, dist x x0 ≤ R →
        ‖G2 p (0 : Fin 2) δ x‖ ≤ ε := hper p (0 : Fin 2) ε hεpos
    have he1 : ∀ᶠ δ in nhds (0 : ℝ), ∀ x : Vec 2, dist x x0 ≤ R →
        ‖G2 p (1 : Fin 2) δ x‖ ≤ ε := hper p (1 : Fin 2) ε hεpos
    filter_upwards [he0, he1] with δ hδ0 hδ1
    intro a x hx
    fin_cases a
    · exact hδ0 x hx
    · exact hδ1 x hx
  filter_upwards [hev] with δ hδ
  intro x hx
  have hdiff : fderiv ℝ (fderiv ℝ (fanSum K (delta0 + δ) k)) x -
        fderiv ℝ (fderiv ℝ (fanSum K delta0 k)) x =
      ∑ p ∈ pref k, (fderiv ℝ (fderiv ℝ (fanExp K (delta0 + δ) p.1 p.2)) x -
        fderiv ℝ (fderiv ℝ (fanExp K delta0 p.1 p.2)) x) := by
    rw [fanSum_hessian K (delta0 + δ) k x, fanSum_hessian K delta0 k x]
    exact (Finset.sum_sub_distrib (s := pref k)
      (f := fun p : Fin 3 × ℤ => fderiv ℝ (fderiv ℝ (fanExp K (delta0 + δ) p.1 p.2)) x)
      (g := fun p : Fin 3 × ℤ => fderiv ℝ (fderiv ℝ (fanExp K delta0 p.1 p.2)) x)).symm
  rw [hdiff]
  calc ‖∑ p ∈ pref k, (fderiv ℝ (fderiv ℝ (fanExp K (delta0 + δ) p.1 p.2)) x -
        fderiv ℝ (fderiv ℝ (fanExp K delta0 p.1 p.2)) x)‖
      ≤ ∑ p ∈ pref k, ‖fderiv ℝ (fderiv ℝ (fanExp K (delta0 + δ) p.1 p.2)) x -
          fderiv ℝ (fderiv ℝ (fanExp K delta0 p.1 p.2)) x‖ :=
        norm_sum_le (pref k) (fun p : Fin 3 × ℤ =>
          fderiv ℝ (fderiv ℝ (fanExp K (delta0 + δ) p.1 p.2)) x -
            fderiv ℝ (fderiv ℝ (fanExp K delta0 p.1 p.2)) x)
    _ ≤ ∑ p ∈ pref k, (2 * ε) := by
        apply Finset.sum_le_sum
        intro p hp
        let Hp : Vec 2 →L[ℝ] (Vec 2 →L[ℝ] ℝ) :=
          fderiv ℝ (fderiv ℝ (fanExp K (delta0 + δ) p.1 p.2)) x -
            fderiv ℝ (fderiv ℝ (fanExp K delta0 p.1 p.2)) x
        have hb := hessian_norm_le_basis Hp
        have h0 : ‖Hp (Pi.single (0 : Fin 2) (1 : ℝ))‖ ≤ ε := by
          have h := hδ p hp (0 : Fin 2) x hx
          have heq : G2 p (0 : Fin 2) δ x = Hp (Pi.single (0 : Fin 2) (1 : ℝ)) := by
            simp [G2, Hp]
          rwa [← heq]
        have h1 : ‖Hp (Pi.single (1 : Fin 2) (1 : ℝ))‖ ≤ ε := by
          have h := hδ p hp (1 : Fin 2) x hx
          have heq : G2 p (1 : Fin 2) δ x = Hp (Pi.single (1 : Fin 2) (1 : ℝ)) := by
            simp [G2, Hp]
          rwa [← heq]
        linarith
    _ = ((pref k).card : ℝ) * (2 * ε) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ η := by
        have hcard : (0 : ℝ) ≤ (pref k).card := Nat.cast_nonneg _
        have hcardpos : (0 : ℝ) < (pref k).card + 1 := by linarith
        calc ((pref k).card : ℝ) * (2 * ε)
            = η * (((pref k).card : ℝ) / ((pref k).card + 1)) := by
              dsimp [ε]
              field_simp
          _ ≤ η * 1 := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hη)
              rw [div_le_one hcardpos]
              linarith
          _ = η := by ring

theorem fanSum_mode_persists_delta (K k : ℕ) (delta0 : ℝ) (x0 : Vec 2)
    (h0 : IsNondegMode (fanSum K delta0 k) x0) :
    ∀ r > 0, ∀ᶠ delta in nhds delta0, ∃ x : Vec 2,
      IsNondegMode (fanSum K delta k) x ∧ dist x x0 < r := by
  intro r hr
  have hres : ∀ᶠ t in nhds (0 : ℝ), ∃ x : Vec 2,
      IsNondegMode (fanSum K (delta0 + t) k) x ∧ dist x x0 < r :=
    mode_persists_of_c2_uniform (l := nhds (0 : ℝ))
      (f := fun t : ℝ => fanSum K (delta0 + t) k)
      (f0 := fanSum K delta0 k) (x0 := x0) (R := 1) one_pos
      (fanSum_contDiff K delta0 k)
      (fun t => fanSum_contDiff K (delta0 + t) k)
      h0
      (shift_uniform_sum_fderiv K k delta0 x0 1)
      (shift_uniform_sum_hessian K k delta0 x0 1)
      r hr
  have hsub : Tendsto (fun δ : ℝ => δ - delta0) (nhds delta0) (nhds (0 : ℝ)) := by
    have h := (tendsto_id.sub_const delta0 :
      Tendsto (fun δ : ℝ => δ - delta0) (nhds delta0) (nhds (delta0 - delta0)))
    simpa using h
  filter_upwards [hsub.eventually hres] with δ hδ
  have hδ' : delta0 + (δ - delta0) = δ := by ring
  simpa [hδ'] using hδ

end GmmUniversal
