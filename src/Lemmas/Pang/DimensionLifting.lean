module

public import Lemmas.Pang.Lifting

@[expose] public section

set_option autoImplicit false

namespace GmmUniversal

theorem pang_dimension_lifting (s K : ℕ) (g : ℕ → GaussianTerm s) (N : ℕ → ℕ)
    (h : ∀ k, 1 ≤ k → k ≤ K →
      HasAtLeastModes (fun x => ∑ i ∈ Finset.range k, (g i).eval x) (N k)) :
    ∃ G : ℕ → GaussianTerm (s + 1), ∀ k, 1 ≤ k → k ≤ K →
      HasAtLeastModes (fun x => ∑ i ∈ Finset.range k, (G i).eval x)
        (∑ j ∈ Finset.Icc 1 k, N j) :=
  pang_lift s K g N h

end GmmUniversal
