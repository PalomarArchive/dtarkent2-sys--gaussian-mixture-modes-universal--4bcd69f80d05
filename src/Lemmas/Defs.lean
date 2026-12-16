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

end GmmUniversal
