module

public import Lemmas.Pang.LiftTransfer
public import Lemmas.Pang.LiftAnalytic
public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
open Set Filter
open scoped Topology

namespace GmmUniversal

lemma exists_separating_radius {s n : ℕ} (p : Fin n → Vec s) (hp : Function.Injective p) :
    ∃ ρ > 0, ∀ m m' : Fin n, m ≠ m' →
      ∃ t : Fin s, 2 * ρ < |p m t - p m' t| := by
  classical
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter (fun q => q.1 ≠ q.2)
  by_cases hne : pairs.Nonempty
  · obtain ⟨q0, hq0mem, hq0min⟩ :=
      Finset.exists_min_image pairs (fun q => ‖p q.1 - p q.2‖) hne
    have hq0ne : q0.1 ≠ q0.2 := (Finset.mem_filter.mp hq0mem).2
    have hq0pos : 0 < ‖p q0.1 - p q0.2‖ := by
      rw [norm_pos_iff, sub_ne_zero]
      intro h
      exact hq0ne (hp h)
    refine ⟨‖p q0.1 - p q0.2‖ / 3, by positivity, ?_⟩
    intro m m' hmm
    have hmem : (m, m') ∈ pairs := by simp [pairs, hmm]
    have hminle : ‖p q0.1 - p q0.2‖ ≤ ‖p m - p m'‖ := hq0min (m, m') hmem
    have hnormgt : 2 * (‖p q0.1 - p q0.2‖ / 3) < ‖p m - p m'‖ := by nlinarith
    by_contra hno
    push Not at hno
    have hnormle : ‖p m - p m'‖ ≤ 2 * (‖p q0.1 - p q0.2‖ / 3) := by
      apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * (‖p q0.1 - p q0.2‖ / 3))).2
      intro t
      have ht := hno t
      have hle : |p m t - p m' t| ≤ 2 * (‖p q0.1 - p q0.2‖ / 3) := ht
      simpa [Pi.sub_apply, Real.norm_eq_abs] using hle
    linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro m m' hmm
    exfalso
    have hmem : (m, m') ∈ pairs := by simp [pairs, hmm]
    exact hne ⟨(m, m'), hmem⟩

theorem pang_lift (s K : ℕ) (g : ℕ → GaussianTerm s) (N : ℕ → ℕ)
    (h : ∀ k, 1 ≤ k → k ≤ K →
      HasAtLeastModes (fun x => ∑ i ∈ Finset.range k, (g i).eval x) (N k)) :
    ∃ G : ℕ → GaussianTerm (s + 1), ∀ k, 1 ≤ k → k ≤ K →
      HasAtLeastModes (fun x => ∑ i ∈ Finset.range k, (G i).eval x)
        (∑ j ∈ Finset.Icc 1 k, N j) := by
  classical
  let J : Finset ℕ := Finset.Icc 1 K
  let modeFun : (j : ℕ) → (Fin (N j) → Vec s) := fun j =>
    if hj : j ∈ J then
      Classical.choose (h j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
    else fun _ => 0
  have hmodeFun : ∀ j (hj1 : 1 ≤ j) (hjK : j ≤ K),
      Function.Injective (modeFun j) ∧ ∀ m, IsNondegMode (Pfun g j) (modeFun j m) := by
    intro j hj1 hjK
    have hj : j ∈ J := Finset.mem_Icc.mpr ⟨hj1, hjK⟩
    have hspec := Classical.choose_spec (h j hj1 hjK)
    constructor
    · simp only [modeFun, dif_pos hj]
      exact hspec.1
    · intro m
      simp only [modeFun, dif_pos hj]
      have hm := hspec.2 m
      change IsNondegMode (fun x => ∑ i ∈ Finset.range j, (g i).eval x)
        (Classical.choose (h j hj1 hjK) m)
      exact hm
  let rhoFun : ℕ → ℝ := fun j =>
    if hj : j ∈ J then
      Classical.choose (exists_separating_radius (modeFun j)
        (hmodeFun j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).1)
    else 1
  have hrhoFun : ∀ j (hj1 : 1 ≤ j) (hjK : j ≤ K),
      0 < rhoFun j ∧ ∀ m m' : Fin (N j), m ≠ m' →
        ∃ t : Fin s, 2 * rhoFun j < |modeFun j m t - modeFun j m' t| := by
    intro j hj1 hjK
    have hj : j ∈ J := Finset.mem_Icc.mpr ⟨hj1, hjK⟩
    have hsep := Classical.choose_spec (exists_separating_radius (modeFun j)
      (hmodeFun j hj1 hjK).1)
    have hrweq : rhoFun j = Classical.choose (exists_separating_radius (modeFun j)
      (hmodeFun j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).1) := by
      simp only [rhoFun, dif_pos hj]
    rw [hrweq]
    exact hsep
  have hev_mode : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ∀ j ∈ J, ∀ kk ∈ Finset.Icc j K, ∀ m : Fin (N j),
        ∃ p : Vec (s + 1), IsNondegMode (Sfun g eps (j - 1) kk) p ∧
          |p 0| < 1 / 4 ∧
          (∀ t : Fin s, |p t.succ - modeFun j m t| < rhoFun j) := by
    rw [Finset.eventually_all]
    intro j hj
    rw [Finset.eventually_all]
    intro kk hkk
    rw [Filter.eventually_all]
    intro m
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
    have hkk1 : j ≤ kk := (Finset.mem_Icc.mp hkk).1
    have hrk : j - 1 < kk := by omega
    have hmode : IsNondegMode (Pfun g (j - 1 + 1)) (modeFun j m) := by
      have h := (hmodeFun j hj1 hjK).2 m
      rwa [show j - 1 + 1 = j by omega]
    have hrho : 0 < rhoFun j := (hrhoFun j hj1 hjK).1
    exact lift_mode_eventually g (j - 1) kk hrk (modeFun j m) hmode hrho
  have hev_pos : ∀ᶠ eps in 𝓝[>] (0 : ℝ), 0 < eps := self_mem_nhdsWithin
  have hev_half : ∀ᶠ eps in 𝓝[>] (0 : ℝ), eps ≤ 1 / 2 := by
    have hmem : Set.Iio ((1 / 2 : ℝ)) ∈ 𝓝[>] (0 : ℝ) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hmem] with eps he
    exact le_of_lt he
  have hev_all : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      0 < eps ∧ eps ≤ 1 / 2 ∧
      (∀ j ∈ J, ∀ kk ∈ Finset.Icc j K, ∀ m : Fin (N j),
        ∃ p : Vec (s + 1), IsNondegMode (Sfun g eps (j - 1) kk) p ∧
          |p 0| < 1 / 4 ∧
          (∀ t : Fin s, |p t.succ - modeFun j m t| < rhoFun j)) := by
    filter_upwards [hev_pos, hev_half, hev_mode] with eps hp hh hm
    exact ⟨hp, hh, hm⟩
  haveI : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot (0 : ℝ)
  obtain ⟨eps, heps_pos, heps_half, hmode_ev⟩ := hev_all.exists
  let G : ℕ → GaussianTerm (s + 1) := fun i => liftTerm eps heps_pos (g i) i
  refine ⟨G, ?_⟩
  intro k hk1 hkK
  let Sk : Finset ℕ := Finset.Icc 1 k
  let α := Σ j : {j : ℕ // j ∈ Sk}, Fin (N j)
  have hcard : Fintype.card α = ∑ j ∈ Sk, N j := by
    dsimp [α]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.sum_coe_sort Sk (fun j => N j)
  let e : α ≃ Fin (∑ j ∈ Sk, N j) := Fintype.equivFinOfCardEq hcard
  have hSkJ : ∀ j ∈ Sk, j ∈ J := by
    intro j hj
    have := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨this.1, le_trans this.2 hkK⟩
  let uSigma : α → Vec (s + 1) := fun x =>
    Classical.choose (hmode_ev x.1.val (hSkJ x.1.val x.1.property) k
      (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp x.1.property).2, hkK⟩) x.2)
  have huSigma_spec : ∀ x : α,
      IsNondegMode (Sfun g eps (x.1.val - 1) k) (uSigma x) ∧
        |(uSigma x) 0| < 1 / 4 ∧
        (∀ t : Fin s, |(uSigma x) t.succ - modeFun x.1.val x.2 t| < rhoFun x.1.val) := by
    intro x
    dsimp [uSigma]
    exact Classical.choose_spec (hmode_ev x.1.val (hSkJ x.1.val x.1.property) k
      (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp x.1.property).2, hkK⟩) x.2)
  let pSigma : α → Vec (s + 1) := fun x =>
    let r : ℕ := x.1.val - 1
    let a : ℝ := eps ^ (3 * r + 1)
    Fin.cons a (fun _ => 0) +
      diagScaleCLE (s := s) a (ne_of_gt (pow_pos heps_pos _)) (uSigma x)
  have hpSigma_form : ∀ x : α,
      pSigma x = Fin.cons (eps ^ (3 * (x.1.val - 1) + 1) *
        (1 + (uSigma x) 0)) (tailVec (uSigma x)) := by
    intro x
    dsimp [pSigma]
    funext i
    induction i using Fin.cases with
    | zero =>
        simp [diagScaleCLE_apply, diagScaleFun]
        ring
    | succ t =>
        have hne : t.succ ≠ (0 : Fin (s + 1)) := by simp
        simp [diagScaleCLE_apply, diagScaleFun, hne, tailVec]
  have hpSigma_mode : ∀ x : α,
      IsNondegMode (fun y => ∑ i ∈ Finset.range k, (G i).eval y) (pSigma x) := by
    intro x
    dsimp [pSigma, G]
    exact S_mode_to_prefix_mode g eps heps_pos (x.1.val - 1) k (uSigma x)
      (huSigma_spec x).1
  have hpSigma_inj : Function.Injective pSigma := by
    intro x y hxy
    rcases x with ⟨jx, mx⟩
    rcases y with ⟨jy, my⟩
    by_cases hjval : jx.val = jy.val
    · have hsub : jx = jy := Subtype.ext hjval
      subst jx
      have hm_eq : mx = my := by
        by_contra hmm
        have hj1x : 1 ≤ jy.val := (Finset.mem_Icc.mp jy.property).1
        have hkKx : jy.val ≤ K := le_trans (Finset.mem_Icc.mp jy.property).2 hkK
        have hsep := (hrhoFun jy.val hj1x hkKx).2 mx my hmm
        obtain ⟨t, ht⟩ := hsep
        have htail_eq : (uSigma (Sigma.mk jy mx)) t.succ =
            (uSigma (Sigma.mk jy my)) t.succ := by
          have hc := congr_fun hxy t.succ
          have hxf := congr_fun (hpSigma_form (Sigma.mk jy mx)) t.succ
          have hyf := congr_fun (hpSigma_form (Sigma.mk jy my)) t.succ
          simp only [Fin.cons_succ] at hxf hyf
          rw [hxf, hyf] at hc
          simpa [tailVec] using hc
        have hx_abs := (huSigma_spec (Sigma.mk jy mx)).2.2 t
        have hy_abs := (huSigma_spec (Sigma.mk jy my)).2.2 t
        have hx_abs' : |modeFun jy.val mx t -
            (uSigma (Sigma.mk jy mx)) t.succ| < rhoFun jy.val := by
          simpa [abs_sub_comm] using hx_abs
        have hy_abs' : |(uSigma (Sigma.mk jy mx)) t.succ -
            modeFun jy.val my t| < rhoFun jy.val := by
          rw [htail_eq]
          exact hy_abs
        have htri : |modeFun jy.val mx t - modeFun jy.val my t| <
            2 * rhoFun jy.val := by
          have h1 := abs_sub_le (modeFun jy.val mx t)
            ((uSigma (Sigma.mk jy mx)) t.succ) (modeFun jy.val my t)
          have h2 : |modeFun jy.val mx t - (uSigma (Sigma.mk jy mx)) t.succ| +
              |(uSigma (Sigma.mk jy mx)) t.succ - modeFun jy.val my t| <
              rhoFun jy.val + rhoFun jy.val :=
            add_lt_add hx_abs' hy_abs'
          have h3 : rhoFun jy.val + rhoFun jy.val = 2 * rhoFun jy.val := by ring
          linarith
        linarith [ht, htri]
      rw [hm_eq]
    · have hne : jx.val ≠ jy.val := hjval
      have hjx1 : 1 ≤ jx.val := (Finset.mem_Icc.mp jx.property).1
      have hjy1 : 1 ≤ jy.val := (Finset.mem_Icc.mp jy.property).1
      have hjxK : jx.val ≤ K := le_trans (Finset.mem_Icc.mp jx.property).2 hkK
      have hjyK : jy.val ≤ K := le_trans (Finset.mem_Icc.mp jy.property).2 hkK
      have hx0 := congr_fun hxy 0
      have hxf := congr_fun (hpSigma_form (Sigma.mk jx mx)) 0
      have hyf := congr_fun (hpSigma_form (Sigma.mk jy my)) 0
      simp only [Fin.cons_zero] at hxf hyf
      have hux := (huSigma_spec (Sigma.mk jx mx)).2.1
      have huy := (huSigma_spec (Sigma.mk jy my)).2.1
      have hax_pos : 0 < eps ^ (3 * (jx.val - 1) + 1) := pow_pos heps_pos _
      have hay_pos : 0 < eps ^ (3 * (jy.val - 1) + 1) := pow_pos heps_pos _
      have hux_low : (3 / 4 : ℝ) < 1 + (uSigma (Sigma.mk jx mx)) 0 := by
        have h := abs_lt.mp hux; linarith [h.1]
      have hux_high : 1 + (uSigma (Sigma.mk jx mx)) 0 < 5 / 4 := by
        have h := abs_lt.mp hux; linarith [h.2]
      have huy_low : (3 / 4 : ℝ) < 1 + (uSigma (Sigma.mk jy my)) 0 := by
        have h := abs_lt.mp huy; linarith [h.1]
      have huy_high : 1 + (uSigma (Sigma.mk jy my)) 0 < 5 / 4 := by
        have h := abs_lt.mp huy; linarith [h.2]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have ha_rel : eps ^ (3 * (jy.val - 1) + 1) ≤
            eps ^ (3 * (jx.val - 1) + 1) * (1 / 8) := by
          have hd : 1 ≤ jy.val - jx.val := by omega
          have hE : eps ^ (3 * (jy.val - 1) + 1) =
              eps ^ (3 * (jx.val - 1) + 1) * eps ^ (3 * (jy.val - jx.val)) := by
            rw [← pow_add]; congr 1; omega
          rw [hE]
          have hpowb : eps ^ (3 * (jy.val - jx.val)) ≤ 1 / 8 := by
            have h3 : 3 ≤ 3 * (jy.val - jx.val) := by omega
            have hle : eps ^ (3 * (jy.val - jx.val)) ≤ eps ^ 3 :=
              pow_le_pow_of_le_one (le_of_lt heps_pos) (by linarith) h3
            have hcube : eps ^ 3 ≤ 1 / 8 := by
              have := pow_le_pow_left₀ (le_of_lt heps_pos) heps_half 3
              norm_num at this; linarith
            linarith
          have hmul := mul_le_mul_of_nonneg_left hpowb (le_of_lt hax_pos)
          simpa [mul_assoc, mul_comm, mul_left_comm] using hmul
        have hy_upper : eps ^ (3 * (jy.val - 1) + 1) *
            (1 + (uSigma (Sigma.mk jy my)) 0) <
            (5 / 4) * (eps ^ (3 * (jx.val - 1) + 1) * (1 / 8)) := by
          have h1 : (1 + (uSigma (Sigma.mk jy my)) 0) < 5 / 4 := huy_high
          have h2 := mul_lt_mul_of_pos_left h1 hay_pos
          have h3 := mul_le_mul_of_nonneg_right ha_rel (by norm_num : (0:ℝ) ≤ 5/4)
          nlinarith [h2, h3]
        have hx_lower : (3 / 4) * eps ^ (3 * (jx.val - 1) + 1) <
            eps ^ (3 * (jx.val - 1) + 1) *
              (1 + (uSigma (Sigma.mk jx mx)) 0) := by
          have := mul_lt_mul_of_pos_left hux_low hax_pos; nlinarith
        have hcontr : eps ^ (3 * (jy.val - 1) + 1) *
            (1 + (uSigma (Sigma.mk jy my)) 0) <
            eps ^ (3 * (jx.val - 1) + 1) *
              (1 + (uSigma (Sigma.mk jx mx)) 0) := by
          have hmid : (5 / 4) * (eps ^ (3 * (jx.val - 1) + 1) * (1 / 8)) <
              (3 / 4) * eps ^ (3 * (jx.val - 1) + 1) := by nlinarith [hax_pos]
          linarith
        rw [hxf, hyf] at hx0
        linarith
      · have ha_rel : eps ^ (3 * (jx.val - 1) + 1) ≤
            eps ^ (3 * (jy.val - 1) + 1) * (1 / 8) := by
          have hd : 1 ≤ jx.val - jy.val := by omega
          have hE : eps ^ (3 * (jx.val - 1) + 1) =
              eps ^ (3 * (jy.val - 1) + 1) * eps ^ (3 * (jx.val - jy.val)) := by
            rw [← pow_add]; congr 1; omega
          rw [hE]
          have hpowb : eps ^ (3 * (jx.val - jy.val)) ≤ 1 / 8 := by
            have h3 : 3 ≤ 3 * (jx.val - jy.val) := by omega
            have hle : eps ^ (3 * (jx.val - jy.val)) ≤ eps ^ 3 :=
              pow_le_pow_of_le_one (le_of_lt heps_pos) (by linarith) h3
            have hcube : eps ^ 3 ≤ 1 / 8 := by
              have := pow_le_pow_left₀ (le_of_lt heps_pos) heps_half 3
              norm_num at this; linarith
            linarith
          have hmul := mul_le_mul_of_nonneg_left hpowb (le_of_lt hay_pos)
          simpa [mul_assoc, mul_comm, mul_left_comm] using hmul
        have hx_upper : eps ^ (3 * (jx.val - 1) + 1) *
            (1 + (uSigma (Sigma.mk jx mx)) 0) <
            (5 / 4) * (eps ^ (3 * (jy.val - 1) + 1) * (1 / 8)) := by
          have h1 : (1 + (uSigma (Sigma.mk jx mx)) 0) < 5 / 4 := hux_high
          have h2 := mul_lt_mul_of_pos_left h1 hax_pos
          have h3 := mul_le_mul_of_nonneg_right ha_rel (by norm_num : (0:ℝ) ≤ 5/4)
          nlinarith [h2, h3]
        have hy_lower : (3 / 4) * eps ^ (3 * (jy.val - 1) + 1) <
            eps ^ (3 * (jy.val - 1) + 1) *
              (1 + (uSigma (Sigma.mk jy my)) 0) := by
          have := mul_lt_mul_of_pos_left huy_low hay_pos; nlinarith
        have hcontr : eps ^ (3 * (jx.val - 1) + 1) *
            (1 + (uSigma (Sigma.mk jx mx)) 0) <
            eps ^ (3 * (jy.val - 1) + 1) *
              (1 + (uSigma (Sigma.mk jy my)) 0) := by
          have hmid : (5 / 4) * (eps ^ (3 * (jy.val - 1) + 1) * (1 / 8)) <
              (3 / 4) * eps ^ (3 * (jy.val - 1) + 1) := by nlinarith [hay_pos]
          linarith
        rw [hxf, hyf] at hx0
        linarith
  let pFin : Fin (∑ j ∈ Sk, N j) → Vec (s + 1) := fun i => pSigma (e.symm i)
  refine ⟨pFin, ?_, ?_⟩
  · intro i j hij
    have h1 : pSigma (e.symm i) = pSigma (e.symm j) := hij
    have h2 : e.symm i = e.symm j := hpSigma_inj h1
    exact e.symm.injective h2
  · intro i
    exact hpSigma_mode (e.symm i)

end GmmUniversal
