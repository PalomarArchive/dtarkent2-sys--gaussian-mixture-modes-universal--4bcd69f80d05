module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace GmmUniversal

abbrev Vec (d : ℕ) := Fin d → ℝ

noncomputable def quadForm {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (v : Vec d) : ℝ :=
  ∑ i, ∑ j, v i * P i j * v j

structure PosDefMat (d : ℕ) where
  mat : Matrix (Fin d) (Fin d) ℝ
  symm : ∀ i j, mat i j = mat j i
  pos : ∀ v : Vec d, (∃ i, v i ≠ 0) → 0 < quadForm mat v

noncomputable def gaussianDensity (d : ℕ) (μ : Vec d) (P : PosDefMat d) (x : Vec d) : ℝ :=
  (1 / (2 * Real.pi) ^ ((d : ℝ) / 2)) * Real.sqrt P.mat.det *
    Real.exp (-(1 / 2 : ℝ) * quadForm P.mat (fun i => x i - μ i))

structure GaussianTerm (d : ℕ) where
  mean : Vec d
  prec : PosDefMat d
  coeff : ℝ
  coeff_pos : 0 < coeff

noncomputable def GaussianTerm.eval {d : ℕ} (g : GaussianTerm d) (x : Vec d) : ℝ :=
  g.coeff * Real.exp (-(1 / 2 : ℝ) * quadForm g.prec.mat (fun i => x i - g.mean i))

structure GaussianMixture (d k : ℕ) where
  mean : Fin k → Vec d
  prec : Fin k → PosDefMat d
  weight : Fin k → ℝ
  weight_pos : ∀ i, 0 < weight i
  weight_sum : ∑ i, weight i = 1

noncomputable def GaussianMixture.eval {d k : ℕ} (M : GaussianMixture d k) (x : Vec d) : ℝ :=
  ∑ i, M.weight i * gaussianDensity d (M.mean i) (M.prec i) x

def IsNondegMode {d : ℕ} (f : Vec d → ℝ) (x : Vec d) : Prop :=
  DifferentiableAt ℝ f x ∧ fderiv ℝ f x = 0 ∧ DifferentiableAt ℝ (fderiv ℝ f) x ∧
    ∀ v : Vec d, v ≠ 0 → (fderiv ℝ (fderiv ℝ f) x v) v < 0

def HasAtLeastModes {d : ℕ} (f : Vec d → ℝ) (N : ℕ) : Prop :=
  ∃ p : Fin N → Vec d, Function.Injective p ∧ ∀ j, IsNondegMode f (p j)

def binomB (d k : ℕ) : ℕ := (k + d - 1).choose d

def triangles (k : ℕ) : ℕ := k ^ 2 / 2 - (k ^ 2 + 2) / 3

def excessAux : ℕ → ℕ → ℕ
  | 0, k => triangles k
  | r + 1, k => ∑ j ∈ Finset.Icc 1 k, excessAux r j

def excess (d k : ℕ) : ℕ := excessAux (d - 2) k

def ceilDiv3 (n : ℕ) : ℕ := (n + 2) / 3

theorem excess_lower (d k : ℕ) (hd : 2 ≤ d) (hk : 3 ≤ k) :
    (k + d - 3).choose d ≤ 3 * excess d k := by sorry

theorem excess_upper (d k : ℕ) (hd : 2 ≤ d) (hk : 1 ≤ k) :
    3 * excess d k ≤ binomB d k := by sorry

theorem planar_simultaneous_prefix_bound (K : ℕ) :
    ∃ g : ℕ → GaussianTerm 2, ∀ k, 1 ≤ k → k ≤ K →
      HasAtLeastModes (fun x => ∑ i ∈ Finset.range k, (g i).eval x)
        (binomB 2 k + excess 2 k) := by sorry

theorem pang_dimension_lifting (s K : ℕ) (g : ℕ → GaussianTerm s) (N : ℕ → ℕ)
    (h : ∀ k, 1 ≤ k → k ≤ K →
      HasAtLeastModes (fun x => ∑ i ∈ Finset.range k, (g i).eval x) (N k)) :
    ∃ G : ℕ → GaussianTerm (s + 1), ∀ k, 1 ≤ k → k ≤ K →
      HasAtLeastModes (fun x => ∑ i ∈ Finset.range k, (G i).eval x)
        (∑ j ∈ Finset.Icc 1 k, N j) := by sorry

theorem universal_lower_bound (d : ℕ) (hd : 2 ≤ d) (K : ℕ) :
    ∃ g : ℕ → GaussianTerm d, ∀ k, 1 ≤ k → k ≤ K →
      HasAtLeastModes (fun x => ∑ i ∈ Finset.range k, (g i).eval x)
        (binomB d k + excess d k) := by sorry

theorem sturmfels_conjecture_fails (d k : ℕ) (hd : 2 ≤ d) (hk : 3 ≤ k) :
    ∃ M : GaussianMixture d k,
      HasAtLeastModes M.eval (binomB d k + ceilDiv3 ((k + d - 3).choose d)) := by sorry

theorem lower_bound_asymptotic_ratio (d : ℕ) (hd : 2 ≤ d) :
    Filter.Tendsto (fun k : ℕ => ((binomB d k + excess d k : ℕ) : ℝ) / (binomB d k : ℝ))
      Filter.atTop (nhds (4 / 3)) := by sorry

end GmmUniversal
