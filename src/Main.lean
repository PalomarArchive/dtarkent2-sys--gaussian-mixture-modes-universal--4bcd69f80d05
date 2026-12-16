module

public import Lemmas.Arithmetic
public import Lemmas.Asymptotic
public import Lemmas.Planar.Core
public import Lemmas.Pang.Lifting
public import Lemmas.Universal.Induction
public import Lemmas.Universal.Sturmfels

@[expose] public section

set_option autoImplicit false

namespace GmmUniversal

theorem planar_simultaneous_prefix_bound (K : ℕ) :
    ∃ g : ℕ → GaussianTerm 2, ∀ k, 1 ≤ k → k ≤ K →
      HasAtLeastModes (fun x => ∑ i ∈ Finset.range k, (g i).eval x)
        (binomB 2 k + excess 2 k) :=
  planar_core_bound K

theorem pang_dimension_lifting (s K : ℕ) (g : ℕ → GaussianTerm s) (N : ℕ → ℕ)
    (h : ∀ k, 1 ≤ k → k ≤ K →
      HasAtLeastModes (fun x => ∑ i ∈ Finset.range k, (g i).eval x) (N k)) :
    ∃ G : ℕ → GaussianTerm (s + 1), ∀ k, 1 ≤ k → k ≤ K →
      HasAtLeastModes (fun x => ∑ i ∈ Finset.range k, (G i).eval x)
        (∑ j ∈ Finset.Icc 1 k, N j) :=
  pang_lift s K g N h

theorem universal_lower_bound (d : ℕ) (hd : 2 ≤ d) (K : ℕ) :
    ∃ g : ℕ → GaussianTerm d, ∀ k, 1 ≤ k → k ≤ K →
      HasAtLeastModes (fun x => ∑ i ∈ Finset.range k, (g i).eval x)
        (binomB d k + excess d k) :=
  universal_from_components (fun K => planar_core_bound K)
    (fun s K g N h => pang_lift s K g N h) d hd K

theorem sturmfels_conjecture_fails (d k : ℕ) (hd : 2 ≤ d) (hk : 3 ≤ k) :
    ∃ M : GaussianMixture d k,
      HasAtLeastModes M.eval (binomB d k + ceilDiv3 ((k + d - 3).choose d)) :=
  sturmfels_from_universal (fun d' hd' K' =>
    universal_from_components (fun K => planar_core_bound K)
      (fun s K g N h => pang_lift s K g N h) d' hd' K') d k hd hk

theorem lower_bound_asymptotic_ratio (d : ℕ) (hd : 2 ≤ d) :
    Filter.Tendsto (fun k : ℕ => ((binomB d k + excess d k : ℕ) : ℝ) / (binomB d k : ℝ))
      Filter.atTop (nhds (4 / 3)) :=
  asymptotic_ratio d hd

end GmmUniversal
