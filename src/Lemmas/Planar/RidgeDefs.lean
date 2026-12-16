module

public import Lemmas.Defs
public import Lemmas.Planar.Defs
public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace GmmUniversal

noncomputable def ridgeOff (c : Fin 3) (i : ℤ) : ℝ :=
  L0 * ((i : ℝ) + if c = 2 then (1 / 2 : ℝ) else 0)

noncomputable def ridgeRes (c : Fin 3) (i : ℤ) (x : Vec 2) : ℝ :=
  dot2 (dirn c) x - ridgeOff c i

noncomputable def ridgeFn (c : Fin 3) (i : ℤ) (x : Vec 2) : ℝ :=
  gf (ridgeRes c i x)

def ivStep (m : ℕ) (s : Fin 3 → ℤ × ℤ) : Fin 3 → ℤ × ℤ :=
  let c : Fin 3 := Fin.mk (m % 3) (Nat.mod_lt _ (by decide))
  if m % 2 = 1 ∧ m ≠ 1 then Function.update s c ((s c).1 - 1, (s c).2)
  else Function.update s c ((s c).1, (s c).2 + 1)

def iv : ℕ → Fin 3 → ℤ × ℤ
  | 0 => fun _ => (0, -1)
  | k + 1 => ivStep k (iv k)

def famLen (k : ℕ) (c : Fin 3) : ℕ :=
  ((iv k c).2 - (iv k c).1 + 1).toNat

def pref (k : ℕ) : Finset (Fin 3 × ℤ) :=
  Finset.univ.biUnion fun c =>
    (Finset.Icc (iv k c).1 (iv k c).2).image (fun i => (c, i))

noncomputable def ridgeSum (k : ℕ) (x : Vec 2) : ℝ :=
  Finset.sum (pref k) fun p => ridgeFn p.1 p.2 x

def triCount (k : ℕ) : ℕ :=
  Finset.sum (Finset.product (Finset.Icc (iv k 0).1 (iv k 0).2)
      (Finset.Icc (iv k 1).1 (iv k 1).2)) fun p =>
    (if (-(p.1 + p.2)) ∈ Finset.Icc (iv k 2).1 (iv k 2).2 then 1 else 0) +
    (if (-(p.1 + p.2) - 1) ∈ Finset.Icc (iv k 2).1 (iv k 2).2 then 1 else 0)

end GmmUniversal
