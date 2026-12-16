module

public import Lemmas.Planar.TgAltUtil
public import Lemmas.Planar.ToGaussian
public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
open Filter Set
open scoped Topology

namespace GmmUniversal

lemma hasAtLeastModes_append_of_disjoint {m n : ℕ} {f : Vec 2 → ℝ}
    (old : Fin m → Vec 2) (new : Fin n → Vec 2)
    (holdinj : Function.Injective old) (hnewinj : Function.Injective new)
    (hmodeold : ∀ j, IsNondegMode f (old j))
    (hmodenew : ∀ i, IsNondegMode f (new i))
    (hdisj : ∀ j i, old j ≠ new i) :
    HasAtLeastModes f (m + n) := by
  classical
  let g : Fin m ⊕ Fin n → Vec 2 := Sum.elim old new
  have hginj : Function.Injective g := by
    intro x y hxy
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        apply congrArg Sum.inl
        exact holdinj (by simpa [g] using hxy)
      | inr b =>
        exfalso
        exact hdisj a b (by simpa [g] using hxy)
    | inr a =>
      cases y with
      | inl b =>
        exfalso
        have hxy' : new a = old b := by simpa [g] using hxy
        exact hdisj b a hxy'.symm
      | inr b =>
        apply congrArg Sum.inr
        exact hnewinj (by simpa [g] using hxy)
  let modes : Fin (m + n) → Vec 2 := fun a => g (finSumFinEquiv.symm a)
  refine ⟨modes, ?_, ?_⟩
  · intro a b hab
    apply finSumFinEquiv.symm.injective
    exact hginj hab
  · intro a
    rcases h : finSumFinEquiv.symm a with j | i
    · have hmodes_eq : modes a = old j := by
        change g (finSumFinEquiv.symm a) = old j
        rw [h]
        rfl
      rw [hmodes_eq]
      exact hmodeold j
    · have hmodes_eq : modes a = new i := by
        change g (finSumFinEquiv.symm a) = new i
        rw [h]
        rfl
      rw [hmodes_eq]
      exact hmodenew i

theorem gaussian_transfer_alt (K : ℕ) (hK : 1 ≤ K) (δ : ℝ) (hδ : 0 < δ)
    (N : ℕ → ℕ)
    (hN : ∀ k, 1 ≤ k → k ≤ K → HasAtLeastModes (fanSum K δ k) (N k)) :
    ∃ G : ℕ → GaussianTerm 2, ∀ k, 1 ≤ k → k ≤ K →
      HasAtLeastModes (fun x => ∑ i ∈ Finset.range k, (G i).eval x) (N k + k) := by
  classical
  obtain ⟨e, he_inj, he_img⟩ := pref_enum
  let oldPts : (k : ℕ) → Fin (N k) → Vec 2 := fun k =>
    if h : 1 ≤ k ∧ k ≤ K then Classical.choose (hN k h.1 h.2) else fun _ => 0
  have oldPts_spec : ∀ k (hk1 : 1 ≤ k) (hkK : k ≤ K),
      Function.Injective (oldPts k) ∧ ∀ j, IsNondegMode (fanSum K δ k) (oldPts k j) := by
    intro k hk1 hkK
    have h : 1 ≤ k ∧ k ≤ K := ⟨hk1, hkK⟩
    dsimp [oldPts]
    rw [dif_pos h]
    exact Classical.choose_spec (hN k hk1 hkK)
  let rOld : ℕ → ℝ := fun k =>
    if h : 1 ≤ k ∧ k ≤ K then
      Classical.choose (exists_disjoint_radius (oldPts k) (oldPts_spec k h.1 h.2).1)
    else 1 / 4
  have rOld_spec : ∀ k (hk1 : 1 ≤ k) (hkK : k ≤ K),
      0 < rOld k ∧ rOld k ≤ 1 / 4 ∧
      ∀ i j : Fin (N k), i ≠ j → 2 * rOld k < dist (oldPts k i) (oldPts k j) := by
    intro k hk1 hkK
    have h : 1 ≤ k ∧ k ≤ K := ⟨hk1, hkK⟩
    dsimp [rOld]
    rw [dif_pos h]
    exact Classical.choose_spec (exists_disjoint_radius (oldPts k) (oldPts_spec k hk1 hkK).1)
  let oldR : ℝ := 1 + ∑ k ∈ Finset.Icc 1 K,
    ∑ j : Fin (N k), Real.sqrt (TgAltSlab.distSq (ptOf (oldPts k j)) (0, 0))
  have oldR_ge : ∀ k (hk1 : 1 ≤ k) (hkK : k ≤ K) (j : Fin (N k)),
      Real.sqrt (TgAltSlab.distSq (ptOf (oldPts k j)) (0, 0)) ≤ oldR := by
    intro k hk1 hkK j
    have hk_mem : k ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hk1, hkK⟩
    have hinner : Real.sqrt (TgAltSlab.distSq (ptOf (oldPts k j)) (0, 0)) ≤
        ∑ j' : Fin (N k), Real.sqrt (TgAltSlab.distSq (ptOf (oldPts k j')) (0, 0)) :=
      Finset.single_le_sum (f := fun j' : Fin (N k) =>
        Real.sqrt (TgAltSlab.distSq (ptOf (oldPts k j')) (0, 0)))
        (fun j' _ => Real.sqrt_nonneg _) (Finset.mem_univ j)
    have houter : (∑ j' : Fin (N k), Real.sqrt (TgAltSlab.distSq (ptOf (oldPts k j')) (0, 0))) ≤
        ∑ k' ∈ Finset.Icc 1 K,
          ∑ j' : Fin (N k'), Real.sqrt (TgAltSlab.distSq (ptOf (oldPts k' j')) (0, 0)) :=
      Finset.single_le_sum (f := fun k' : ℕ =>
        ∑ j' : Fin (N k'), Real.sqrt (TgAltSlab.distSq (ptOf (oldPts k' j')) (0, 0)))
        (fun k' _ => Finset.sum_nonneg fun j' _ => Real.sqrt_nonneg _) hk_mem
    have hsum_nn : 0 ≤ ∑ k' ∈ Finset.Icc 1 K,
        ∑ j' : Fin (N k'), Real.sqrt (TgAltSlab.distSq (ptOf (oldPts k' j')) (0, 0)) :=
      Finset.sum_nonneg (fun k' _ => Finset.sum_nonneg (fun j' _ => Real.sqrt_nonneg _))
    dsimp [oldR]
    linarith
  have hEvOld : ∀ᶠ δ' in nhds δ, ∀ k ∈ Finset.Icc 1 K, ∀ j : Fin (N k),
      ∃ p : Vec 2, IsNondegMode (fanSum K δ' k) p ∧ dist p (oldPts k j) < rOld k := by
    rw [eventually_all_finset]
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hEvEach : ∀ j : Fin (N k), ∀ᶠ δ' in nhds δ,
        ∃ p : Vec 2, IsNondegMode (fanSum K δ' k) p ∧ dist p (oldPts k j) < rOld k :=
      fun j => fanSum_param_persist K k δ (oldPts k j) 1 (by norm_num)
        ((oldPts_spec k hk1 hkK).2 j) (rOld k) (rOld_spec k hk1 hkK).1
    rw [eventually_all]
    exact hEvEach
  have hEvOld_mem : {δ' : ℝ | ∀ k ∈ Finset.Icc 1 K, ∀ j : Fin (N k),
      ∃ p : Vec 2, IsNondegMode (fanSum K δ' k) p ∧ dist p (oldPts k j) < rOld k} ∈ nhds δ :=
    hEvOld
  rw [Metric.mem_nhds_iff] at hEvOld_mem
  obtain ⟨ε0, hε0pos, hε0ball⟩ := hEvOld_mem
  obtain ⟨δ', hδ'pos, hδ'dist, hgood⟩ := exists_good_delta_near hK hδ hε0pos
  have hδ'mem : δ' ∈ Metric.ball δ ε0 := by
    simpa [Metric.mem_ball, Real.dist_eq] using hδ'dist
  have hEvAt := hε0ball hδ'mem
  let oldPts' : (k : ℕ) → Fin (N k) → Vec 2 := fun k =>
    if h : 1 ≤ k ∧ k ≤ K then
      fun j => Classical.choose (hEvAt k (Finset.mem_Icc.mpr h) j)
    else fun _ => 0
  have oldPts'_spec : ∀ k (hk1 : 1 ≤ k) (hkK : k ≤ K) (j : Fin (N k)),
      IsNondegMode (fanSum K δ' k) (oldPts' k j) ∧
      dist (oldPts' k j) (oldPts k j) < rOld k := by
    intro k hk1 hkK j
    have h : 1 ≤ k ∧ k ≤ K := ⟨hk1, hkK⟩
    dsimp [oldPts']
    rw [dif_pos h]
    exact Classical.choose_spec (hEvAt k (Finset.mem_Icc.mpr h) j)
  have oldPts'_inj : ∀ k (hk1 : 1 ≤ k) (hkK : k ≤ K), Function.Injective (oldPts' k) := by
    intro k hk1 hkK i j heq
    by_contra hij
    have hsep := (rOld_spec k hk1 hkK).2.2 i j hij
    have hci := (oldPts'_spec k hk1 hkK i).2
    have hcj := (oldPts'_spec k hk1 hkK j).2
    have htri : dist (oldPts k i) (oldPts k j) ≤
        dist (oldPts k i) (oldPts' k i) + dist (oldPts' k i) (oldPts' k j) +
          dist (oldPts' k j) (oldPts k j) := by
      calc dist (oldPts k i) (oldPts k j)
          ≤ dist (oldPts k i) (oldPts' k i) + dist (oldPts' k i) (oldPts k j) :=
            dist_triangle _ _ _
        _ ≤ dist (oldPts k i) (oldPts' k i) +
              (dist (oldPts' k i) (oldPts' k j) + dist (oldPts' k j) (oldPts k j)) := by
            gcongr
            exact dist_triangle _ _ _
        _ = dist (oldPts k i) (oldPts' k i) + dist (oldPts' k i) (oldPts' k j) +
              dist (oldPts' k j) (oldPts k j) := by ring
    have hd1 : dist (oldPts k i) (oldPts' k i) < rOld k := by
      rw [dist_comm]; exact hci
    have hd2 : dist (oldPts' k i) (oldPts' k j) = 0 := by
      rw [heq, dist_self]
    have hd3 : dist (oldPts' k j) (oldPts k j) < rOld k := hcj
    linarith
  let rU : ℕ → ℝ := fun k =>
    if h : 1 ≤ k ∧ k ≤ K then
      Classical.choose (exists_disjoint_radius (oldPts' k) (oldPts'_inj k h.1 h.2))
    else 1 / 4
  have rU_spec : ∀ k (hk1 : 1 ≤ k) (hkK : k ≤ K),
      0 < rU k ∧ rU k ≤ 1 / 4 ∧
      ∀ i j : Fin (N k), i ≠ j → 2 * rU k < dist (oldPts' k i) (oldPts' k j) := by
    intro k hk1 hkK
    have h : 1 ≤ k ∧ k ≤ K := ⟨hk1, hkK⟩
    dsimp [rU]
    rw [dif_pos h]
    exact Classical.choose_spec (exists_disjoint_radius (oldPts' k) (oldPts'_inj k hk1 hkK))
  have hEvUall : ∀ᶠ u in nhds (0 : ℝ), ∀ k ∈ Finset.Icc 1 K, ∀ j : Fin (N k),
      ∃ p : Vec 2, IsNondegMode (tgSumU K δ' k u) p ∧
        dist p (oldPts' k j) < rU k := by
    rw [eventually_all_finset]
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    rw [eventually_all]
    intro j
    have hModeFan := (oldPts'_spec k hk1 hkK j).1
    have hModeLim : IsNondegMode (tgLimitSum K δ' k) (oldPts' k j) := by
      have hscaled := isNondegMode_const_mul
        (by positivity : 0 < Real.exp (-(1 / 2 : ℝ)))
        (fanSum_contDiff K δ' k) hModeFan
      have hfun : tgLimitSum K δ' k =
          fun x => Real.exp (-(1 / 2 : ℝ)) * fanSum K δ' k x := by
        funext x
        exact tgLimitSum_eq K δ' k x
      rwa [hfun]
    exact tgSumU_persist K δ' k (oldPts' k j) 1 (by norm_num) hModeLim
      (rU k) (rU_spec k hk1 hkK).1
  let s : ℝ := tgSmin K δ'
  let d : ℝ := tgDmax K δ'
  have hs_pos : 0 < s := tgSmin_pos hgood
  have hd_pos : 0 < d := tgDmax_pos K δ'
  let bCoff : ℝ := (4 * d + 2) / s
  let bB1 : ℝ := 384 * (K : ℝ) / (s ^ 2 / 16) ^ 3 + 1
  let bB2 : ℝ := 768 * (K : ℝ) / (s ^ 2 / 8) ^ 3 + 1
  let σ0 : ℝ := max 1 (max bCoff (max bB1 (max bB2 (oldR + 3))))
  have hEvSigmaOld : ∀ᶠ σ in atTop, ∀ k ∈ Finset.Icc 1 K, ∀ j : Fin (N k),
      ∃ p : Vec 2, IsNondegMode (tgSumU K δ' k (1 / σ)) p ∧
        dist p (oldPts' k j) < rU k := by
    have ht0 : Tendsto (fun σ : ℝ => σ⁻¹) atTop (nhds (0 : ℝ)) := tendsto_inv_atTop_zero
    have ht : Tendsto (fun σ : ℝ => (1 : ℝ) / σ) atTop (nhds (0 : ℝ)) := by
      simpa [one_div] using ht0
    exact ht.eventually hEvUall
  have hEvSigmaGe : ∀ᶠ σ in atTop, σ0 ≤ σ := eventually_ge_atTop σ0
  obtain ⟨σ, hOldEv, hσge⟩ := (hEvSigmaOld.and hEvSigmaGe).exists
  have hbounds : 1 ≤ σ ∧ bCoff ≤ σ ∧ bB1 ≤ σ ∧ bB2 ≤ σ ∧ oldR + 3 ≤ σ := by
    have h := hσge
    unfold σ0 at h
    rw [max_le_iff] at h
    rcases h with ⟨h1, hrest⟩
    rw [max_le_iff] at hrest
    rcases hrest with ⟨hcoff, hrest2⟩
    rw [max_le_iff] at hrest2
    rcases hrest2 with ⟨hb1, hrest3⟩
    rw [max_le_iff] at hrest3
    rcases hrest3 with ⟨hb2, hold⟩
    exact ⟨h1, hcoff, hb1, hb2, hold⟩
  obtain ⟨hσ1, hcoffB, hb1B, hb2B, holdR⟩ := hbounds
  have hσpos : 0 < σ := by linarith
  have hCoff : 2 * d + 1 ≤ s * σ / 2 := by
    have hmul : 4 * d + 2 ≤ σ * s := (div_le_iff₀ hs_pos).mp hcoffB
    nlinarith
  have hB1K : 384 * (K : ℝ) / (s ^ 2 / 16) ^ 3 < σ := by linarith
  have hB2K : 768 * (K : ℝ) / (s ^ 2 / 8) ^ 3 < σ := by linarith
  have hModeAll : ∀ k, 1 ≤ k → k ≤ K →
      HasAtLeastModes (tgSumU K δ' k (1 / σ)) (N k + k) := by
    intro k hk1 hkK
    have hk_mem : k ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hk1, hkK⟩
    let oldU : Fin (N k) → Vec 2 := fun j =>
      Classical.choose (hOldEv k hk_mem j)
    have oldU_spec : ∀ j : Fin (N k),
        IsNondegMode (tgSumU K δ' k (1 / σ)) (oldU j) ∧
        dist (oldU j) (oldPts' k j) < rU k :=
      fun j => Classical.choose_spec (hOldEv k hk_mem j)
    have oldU_inj : Function.Injective oldU := by
      intro i j heq
      by_contra hij
      have hsep := (rU_spec k hk1 hkK).2.2 i j hij
      have hci := (oldU_spec i).2
      have hcj := (oldU_spec j).2
      have htri : dist (oldPts' k i) (oldPts' k j) ≤
          dist (oldPts' k i) (oldU i) + dist (oldU i) (oldU j) +
            dist (oldU j) (oldPts' k j) := by
        calc dist (oldPts' k i) (oldPts' k j)
            ≤ dist (oldPts' k i) (oldU i) + dist (oldU i) (oldPts' k j) :=
              dist_triangle _ _ _
          _ ≤ dist (oldPts' k i) (oldU i) +
                (dist (oldU i) (oldU j) + dist (oldU j) (oldPts' k j)) := by
              gcongr
              exact dist_triangle _ _ _
          _ = dist (oldPts' k i) (oldU i) + dist (oldU i) (oldU j) +
                dist (oldU j) (oldPts' k j) := by ring
      have hd1 : dist (oldPts' k i) (oldU i) < rU k := by
        rw [dist_comm]; exact hci
      have hd2 : dist (oldU i) (oldU j) = 0 := by
        rw [heq, dist_self]
      have hd3 : dist (oldU j) (oldPts' k j) < rU k := hcj
      linarith
    have hB1k : 384 * (k : ℝ) / (s ^ 2 / 16) ^ 3 < σ := by
      have hkR : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK
      have hden : 0 < (s ^ 2 / 16) ^ 3 := by positivity
      have hle : 384 * (k : ℝ) / (s ^ 2 / 16) ^ 3 ≤
          384 * (K : ℝ) / (s ^ 2 / 16) ^ 3 := by gcongr
      linarith
    have hB2k : 768 * (k : ℝ) / (s ^ 2 / 8) ^ 3 < σ := by
      have hkR : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK
      have hden : 0 < (s ^ 2 / 8) ^ 3 := by positivity
      have hle : 768 * (k : ℝ) / (s ^ 2 / 8) ^ 3 ≤
          768 * (K : ℝ) / (s ^ 2 / 8) ^ 3 := by gcongr
      linarith
    obtain ⟨newModes, hnewInj, hnewMode, hnewDisk⟩ :=
      tgSumU_outer_modes e he_inj he_img hk1 hkK hgood hσ1 hCoff hB1k hB2k
    have hOldBound : ∀ j : Fin (N k),
        Real.sqrt (TgAltSlab.distSq (ptOf (oldU j)) (0, 0)) ≤ oldR + 1 := by
      intro j
      have hbase := oldR_ge k hk1 hkK j
      have hlt1 : dist (oldU j) (oldPts' k j) < 1 / 4 := by
        have := (oldU_spec j).2
        have hrle := (rU_spec k hk1 hkK).2.1
        linarith
      have hlt2 : dist (oldPts' k j) (oldPts k j) < 1 / 4 := by
        have := (oldPts'_spec k hk1 hkK j).2
        have hrle := (rOld_spec k hk1 hkK).2.1
        linarith
      have he1 : Real.sqrt (TgAltSlab.distSq (ptOf (oldU j)) (ptOf (oldPts' k j))) < 1 / 2 := by
        have h := euc_le_two_dist (oldU j) (oldPts' k j)
        linarith
      have he2 : Real.sqrt (TgAltSlab.distSq (ptOf (oldPts' k j)) (ptOf (oldPts k j))) < 1 / 2 := by
        have h := euc_le_two_dist (oldPts' k j) (oldPts k j)
        linarith
      have htri1 := TgAltSlab.distSq_triangle (ptOf (oldU j)) (ptOf (oldPts' k j)) (0, 0)
      have htri2 := TgAltSlab.distSq_triangle (ptOf (oldPts' k j)) (ptOf (oldPts k j)) (0, 0)
      linarith
    have hNewBound : ∀ i : Fin k,
        oldR + 1 < Real.sqrt (TgAltSlab.distSq (ptOf (newModes i)) (0, 0)) := by
      intro i
      let center := TgAltSlab.liftedMean (enumSlab K δ' e k i) σ
      have hcenter : σ ≤ Real.sqrt (TgAltSlab.distSq center (0, 0)) :=
        liftedMean_euc_ge (enumSlab K δ' e k i) hσpos
      have hdisk := hnewDisk i
      have hlt : Real.sqrt (TgAltSlab.distSq center (ptOf (newModes i))) < 1 / 2 := by
        rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 2)]
        simpa [TgAltSlab.distSq_comm] using hdisk
      have htri := TgAltSlab.distSq_triangle center (ptOf (newModes i)) (0, 0)
      linarith
    have hdisj : ∀ j i, oldU j ≠ newModes i := by
      intro j i heq
      have ho := hOldBound j
      have hn := hNewBound i
      rw [heq] at ho
      linarith
    exact hasAtLeastModes_append_of_disjoint oldU newModes oldU_inj hnewInj
      (fun j => (oldU_spec j).1) (fun i => hnewMode i) hdisj
  let G : ℕ → GaussianTerm 2 := fun i =>
    tgTerm K δ' σ hσpos (e i).1 (e i).2
  refine ⟨G, ?_⟩
  intro k hk1 hkK
  have hfun : (fun x : Vec 2 => ∑ i ∈ Finset.range k, (G i).eval x) =
      tgSumU K δ' k (1 / σ) := by
    funext x
    have hleft : (∑ i ∈ Finset.range k, (G i).eval x) =
        ∑ i ∈ Finset.range k, tgPhi K δ' (e i).1 (e i).2 (1 / σ) x := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      exact tgTerm_eval_phi K δ' σ hσpos (e i).1 (e i).2 x
    rw [hleft]
    unfold tgSumU tgPhif
    exact sum_range_image_eq e he_inj
      (fun p : Fin 3 × ℤ => tgPhi K δ' p.1 p.2 (1 / σ) x) k (pref k) (he_img k)
  have hM := hModeAll k hk1 hkK
  rw [hfun]
  exact hM

end GmmUniversal
