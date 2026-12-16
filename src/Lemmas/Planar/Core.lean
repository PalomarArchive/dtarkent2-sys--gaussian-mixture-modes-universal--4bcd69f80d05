module

public import Lemmas.Defs
public import Lemmas.Planar.Defs
public import Lemmas.Planar.RidgeDefs
public import Lemmas.Planar.List
public import Lemmas.Planar.CoreInject
public import Lemmas.Planar.FanMode
public import Lemmas.Planar.ToGaussian
public import Lemmas.Planar.GaussianTransferAlt
public import Lemmas.Planar.GaussTerms
public import Lemmas.Planar.Enum
public import Mathlib

@[expose] public section

set_option autoImplicit false
open Filter
open scoped Topology

namespace GmmUniversal

def coreN (k : ℕ) : ℕ := k.choose 2 + triCount k

theorem planar_core_bound (K : ℕ) :
    ∃ g : ℕ → GaussianTerm 2, ∀ k, 1 ≤ k → k ≤ K →
      HasAtLeastModes (fun x => ∑ i ∈ Finset.range k, (g i).eval x)
        (binomB 2 k + excess 2 k) := by
  classical
  by_cases hK : K = 0
  · subst hK
    obtain ⟨g0, _⟩ := ridge_gaussian_term_exists 1 (by norm_num) (0 : Fin 3) (0 : ℤ)
    refine ⟨fun _ => g0, ?_⟩
    intro k hk1 hkK
    omega
  · have hKpos : 1 ≤ K := Nat.pos_of_ne_zero hK
    obtain ⟨δ0, hδ0pos, hpair⟩ := fan_pair_modes K hKpos
    have hev_global := ridge_modes_eventually K
    have hev_delta : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < δ0 :=
      nhdsWithin_le_nhds (Iio_mem_nhds hδ0pos)
    have hev_pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
    have hev_g : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ∀ k, 1 ≤ k → k ≤ K →
          (∀ q : CrossPair k, ∃ x : Vec 2, IsNondegMode (fanSum K δ k) x ∧
            ∀ p ∈ pref k,
              |fanRes K δ p.1 p.2 x - ridgeRes p.1 p.2 (crossRidgeMode k q)| < 1 / 50) ∧
          (∀ t : TriIdx k, ∃ x : Vec 2, IsNondegMode (fanSum K δ k) x ∧
            ∀ p ∈ pref k,
              |fanRes K δ p.1 p.2 x - ridgeRes p.1 p.2 (triRidgeMode k t)| < 1 / 50) :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds hev_global
    haveI : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot (0 : ℝ)
    obtain ⟨δ, hδall⟩ := (hev_pos.and (hev_delta.and hev_g)).exists
    obtain ⟨hδpos, hδlt, hδglob⟩ := hδall
    have hN : ∀ k, 1 ≤ k → k ≤ K → HasAtLeastModes (fanSum K δ k) (coreN k) := by
      intro k hk1 hkK
      have hkEv := hδglob k hk1 hkK
      obtain ⟨hcrossEv, htriEv⟩ := hkEv
      have hsameEv : ∀ q : SamePair k, ∃ x : Vec 2,
          IsNondegMode (fanSum K δ k) x ∧
          |fanRes K δ q.val.1.1 q.val.1.2 x| ≤ 1 / 10 ∧
          |fanRes K δ q.val.2.1 q.val.2.2 x| ≤ 1 / 10 ∧
          ∀ p ∈ pref k, p ≠ q.val.1 → p ≠ q.val.2 →
            1 ≤ |fanRes K δ p.1 p.2 x| := by
        rintro ⟨⟨⟨c, i⟩, ⟨c', j⟩⟩, hq⟩
        change ∃ x : Vec 2, IsNondegMode (fanSum K δ k) x ∧
          |fanRes K δ c i x| ≤ 1 / 10 ∧ |fanRes K δ c' j x| ≤ 1 / 10 ∧
          ∀ p ∈ pref k, p ≠ (c, i) → p ≠ (c', j) → 1 ≤ |fanRes K δ p.1 p.2 x|
        have hmem := (mem_sameIdx_iff k ((c, i), (c', j))).mp hq
        simp only [Prod.fst, Prod.snd] at hmem
        obtain ⟨h1pref, h2pref, hcc, hij⟩ := hmem
        subst hcc
        have hi : i ∈ ivs k c := (mem_pref k c i).mp h1pref
        have hj : j ∈ ivs k c := (mem_pref k c j).mp h2pref
        exact hpair δ hδpos hδlt k hk1 hkK c i j hij hi hj
      let P : FinalIdx k → Vec 2 := fun idx =>
        match idx with
        | Sum.inl (Sum.inl q) => Classical.choose (hcrossEv q)
        | Sum.inl (Sum.inr q) => Classical.choose (hsameEv q)
        | Sum.inr t => Classical.choose (htriEv t)
      have hP_cross : ∀ q : CrossPair k, P (Sum.inl (Sum.inl q)) =
          Classical.choose (hcrossEv q) := by intro q; rfl
      have hP_same : ∀ q : SamePair k, P (Sum.inl (Sum.inr q)) =
          Classical.choose (hsameEv q) := by intro q; rfl
      have hP_tri : ∀ t : TriIdx k, P (Sum.inr t) =
          Classical.choose (htriEv t) := by intro t; rfl
      have hP_sig_cross : ∀ q : CrossPair k,
          modeSig K δ k (P (Sum.inl (Sum.inl q))) = {q.val.1, q.val.2} := by
        intro q
        rw [hP_cross q]
        exact cross_point_sig K δ k q (Classical.choose (hcrossEv q))
          (Classical.choose_spec (hcrossEv q)).2
      have hP_sig_same : ∀ q : SamePair k,
          modeSig K δ k (P (Sum.inl (Sum.inr q))) = {q.val.1, q.val.2} := by
        intro q
        rw [hP_same q]
        have hspec := Classical.choose_spec (hsameEv q)
        exact same_point_sig K δ k q (Classical.choose (hsameEv q))
          hspec.2.1 hspec.2.2.1 hspec.2.2.2
      have hP_sig_tri : ∀ t : TriIdx k,
          modeSig K δ k (P (Sum.inr t)) =
            {(0, t.val.1.1), (1, t.val.1.2), (2, t.val.2)} := by
        intro t
        rw [hP_tri t]
        exact tri_point_sig K δ k t (Classical.choose (htriEv t))
          (Classical.choose_spec (htriEv t)).2
      have hP_mode : ∀ idx : FinalIdx k,
          IsNondegMode (fanSum K δ k) (P idx) := by
        intro idx
        rcases idx with (q | q) | t
        · rw [hP_cross q]
          exact (Classical.choose_spec (hcrossEv q)).1
        · rw [hP_same q]
          exact (Classical.choose_spec (hsameEv q)).1
        · rw [hP_tri t]
          exact (Classical.choose_spec (htriEv t)).1
      have hP_inj : Function.Injective P :=
        final_injective K δ k P hP_sig_cross hP_sig_same hP_sig_tri
      have hcard : Fintype.card (FinalIdx k) = coreN k := by
        dsimp [FinalIdx, coreN]
        rw [Fintype.card_sum, Fintype.card_sum]
        rw [Fintype.card_coe, Fintype.card_coe, Fintype.card_coe]
        exact card_idx_total k
      let e : FinalIdx k ≃ Fin (coreN k) := Fintype.equivFinOfCardEq hcard
      refine ⟨fun i => P (e.symm i), ?_, ?_⟩
      · intro i j hij
        have h1 : P (e.symm i) = P (e.symm j) := hij
        exact e.symm.injective (hP_inj h1)
      · intro i
        exact hP_mode (e.symm i)
    obtain ⟨G, hG⟩ := gaussian_transfer_alt K hKpos δ hδpos coreN hN
    refine ⟨G, ?_⟩
    intro k hk1 hkK
    have h := hG k hk1 hkK
    have heq : coreN k + k = binomB 2 k + excess 2 k := by
      dsimp [coreN]
      rw [binom_excess k, Nat.choose_two_right, triCount_eq_triangles]
    rwa [heq] at h

end GmmUniversal
