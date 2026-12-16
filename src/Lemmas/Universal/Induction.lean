module

public import Lemmas.Defs

@[expose] public section

set_option autoImplicit false

namespace GmmUniversal

private lemma sum_Icc_one_eq_range (f : ℕ → ℕ) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, f j = ∑ i ∈ Finset.range k, f (i + 1) := by
  refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    simp only [Finset.mem_range]
    omega
  · intro a ha b hb hab
    simp only [Finset.mem_Icc] at ha hb
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    refine ⟨i + 1, ?_, by simp⟩
    simp only [Finset.mem_Icc]
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    have h : j - 1 + 1 = j := by omega
    rw [h]

private lemma hockey (d k : ℕ) (hd : 2 ≤ d) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 k, binomB d j = binomB (d + 1) k := by
  have hcongr : ∀ j ∈ Finset.Icc 1 k,
      binomB d j = (j + (d - 2) + 1).choose ((d - 2) + 2) := by
    intro j _
    unfold binomB
    have e1 : j + d - 1 = j + (d - 2) + 1 := by omega
    rw [e1]
    congr 1
    omega
  rw [Finset.sum_congr rfl hcongr]
  rw [sum_Icc_one_eq_range]
  rw [show k = (k - 1) + 1 by omega]
  have hcongr2 : ∀ i ∈ Finset.range ((k - 1) + 1),
      (i + 1 + (d - 2) + 1).choose ((d - 2) + 2) = (i + ((d - 2) + 2)).choose ((d - 2) + 2) := by
    intro i _
    have e : i + 1 + (d - 2) + 1 = i + ((d - 2) + 2) := by omega
    rw [e]
  rw [Finset.sum_congr rfl hcongr2, Nat.sum_range_add_choose (k - 1) ((d - 2) + 2)]
  unfold binomB
  have e1 : k - 1 + ((d - 2) + 2) + 1 = k + (d + 1) - 1 := by omega
  have e2 : ((d - 2) + 2) + 1 = d + 1 := by omega
  rw [e1, e2]
  congr 1
  omega

private lemma excess_sum_step (d k : ℕ) (hd : 2 ≤ d) :
    (∑ j ∈ Finset.Icc 1 k, excess d j) = excess (d + 1) k := by
  have h : d + 1 - 2 = (d - 2) + 1 := by omega
  simp only [excess]
  rw [h, excessAux]

theorem universal_from_components
    (hplanar : ∀ K : ℕ, ∃ g : ℕ → GaussianTerm 2, ∀ k, 1 ≤ k → k ≤ K →
      HasAtLeastModes (fun x => ∑ i ∈ Finset.range k, (g i).eval x)
        (binomB 2 k + excess 2 k))
    (hpang : ∀ (s K : ℕ) (g : ℕ → GaussianTerm s) (N : ℕ → ℕ),
      (∀ k, 1 ≤ k → k ≤ K →
        HasAtLeastModes (fun x => ∑ i ∈ Finset.range k, (g i).eval x) (N k)) →
      ∃ G : ℕ → GaussianTerm (s + 1), ∀ k, 1 ≤ k → k ≤ K →
        HasAtLeastModes (fun x => ∑ i ∈ Finset.range k, (G i).eval x)
          (∑ j ∈ Finset.Icc 1 k, N j))
    (d : ℕ) (hd : 2 ≤ d) (K : ℕ) :
    ∃ g : ℕ → GaussianTerm d, ∀ k, 1 ≤ k → k ≤ K →
      HasAtLeastModes (fun x => ∑ i ∈ Finset.range k, (g i).eval x)
        (binomB d k + excess d k) := by
  have key : ∀ d : ℕ, 2 ≤ d → ∀ K : ℕ,
      ∃ g : ℕ → GaussianTerm d, ∀ k, 1 ≤ k → k ≤ K →
        HasAtLeastModes (fun x => ∑ i ∈ Finset.range k, (g i).eval x)
          (binomB d k + excess d k) := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base => exact hplanar
    | succ m hm ih =>
      intro K
      obtain ⟨g, hg⟩ := ih K
      obtain ⟨G, hG⟩ := hpang m K g (fun j => binomB m j + excess m j) (by
        intro k hk1 hkK
        exact hg k hk1 hkK)
      refine ⟨G, ?_⟩
      intro k hk1 hkK
      have hsum : (∑ j ∈ Finset.Icc 1 k, (binomB m j + excess m j))
          = binomB (m + 1) k + excess (m + 1) k := by
        rw [Finset.sum_add_distrib, hockey m k hm hk1, excess_sum_step m k hm]
      rw [← hsum]
      exact hG k hk1 hkK
  exact key d hd K

end GmmUniversal
