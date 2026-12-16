module

public import Lemmas.Asymptotic

@[expose] public section

set_option autoImplicit false

namespace GmmUniversal

theorem lower_bound_asymptotic_ratio (d : ℕ) (hd : 2 ≤ d) :
    Filter.Tendsto (fun k : ℕ => ((binomB d k + excess d k : ℕ) : ℝ) / (binomB d k : ℝ))
      Filter.atTop (nhds (4 / 3)) :=
  asymptotic_ratio d hd

end GmmUniversal
