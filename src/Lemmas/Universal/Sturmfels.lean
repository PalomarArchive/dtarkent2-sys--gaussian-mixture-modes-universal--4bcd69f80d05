module

public import Lemmas.Defs
public import Lemmas.Arithmetic
public import Lemmas.Universal.ToMixture

@[expose] public section

set_option autoImplicit false

namespace GmmUniversal

private lemma hasAtLeastModes_of_le {d : ℕ} {f : Vec d → ℝ} {N N' : ℕ} (hNN : N' ≤ N)
    (h : HasAtLeastModes f N) : HasAtLeastModes f N' := by
  obtain ⟨p, hinj, hmode⟩ := h
  refine ⟨fun j => p (Fin.castLE hNN j), ?_, fun j => hmode (Fin.castLE hNN j)⟩
  intro a b hab
  apply Fin.castLE_injective hNN
  exact hinj hab

private lemma ceilDiv3_le_of_le_mul_three {n e : ℕ} (h : n ≤ 3 * e) : ceilDiv3 n ≤ e := by
  unfold ceilDiv3
  have hlt : (n + 2) / 3 < e + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 3)]
    omega
  omega

theorem sturmfels_from_universal
    (huniv : ∀ (d : ℕ), 2 ≤ d → ∀ (K : ℕ), ∃ g : ℕ → GaussianTerm d,
      ∀ k, 1 ≤ k → k ≤ K →
        HasAtLeastModes (fun x => ∑ i ∈ Finset.range k, (g i).eval x)
          (binomB d k + excess d k))
    (d k : ℕ) (hd : 2 ≤ d) (hk : 3 ≤ k) :
    ∃ M : GaussianMixture d k,
      HasAtLeastModes M.eval (binomB d k + ceilDiv3 ((k + d - 3).choose d)) := by
  obtain ⟨g, hg⟩ := huniv d hd k
  have hk1 : 1 ≤ k := by omega
  have hmodes := hg k hk1 (le_refl k)
  have hlow := excess_lower d k hd hk
  have hceil : ceilDiv3 ((k + d - 3).choose d) ≤ excess d k :=
    ceilDiv3_le_of_le_mul_three hlow
  have hmodes' : HasAtLeastModes (fun x => ∑ i ∈ Finset.range k, (g i).eval x)
      (binomB d k + ceilDiv3 ((k + d - 3).choose d)) :=
    hasAtLeastModes_of_le (Nat.add_le_add_left hceil (binomB d k)) hmodes
  exact term_sum_to_mixture d k (binomB d k + ceilDiv3 ((k + d - 3).choose d)) hk1 g hmodes'

end GmmUniversal
