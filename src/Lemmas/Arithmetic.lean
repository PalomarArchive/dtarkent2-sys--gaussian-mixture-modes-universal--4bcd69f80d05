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

private lemma sum_Icc_three_eq_range (f : ℕ → ℕ) (k : ℕ) :
    ∑ j ∈ Finset.Icc 3 k, f j = ∑ i ∈ Finset.range (k - 2), f (i + 3) := by
  refine Finset.sum_bij (fun j _ => j - 3) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    simp only [Finset.mem_range]
    omega
  · intro a ha b hb hab
    simp only [Finset.mem_Icc] at ha hb
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    refine ⟨i + 3, ?_, by simp⟩
    simp only [Finset.mem_Icc]
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    have h : j - 3 + 3 = j := by omega
    rw [h]

private lemma Icc_one_split (k : ℕ) (hk : 3 ≤ k) :
    Finset.Icc 1 k = ({1, 2} : Finset ℕ) ∪ Finset.Icc 3 k := by
  ext j
  simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  omega

private lemma sum_Icc_one_split (f : ℕ → ℕ) (k : ℕ) (hk : 3 ≤ k) :
    ∑ j ∈ Finset.Icc 1 k, f j = f 1 + f 2 + ∑ j ∈ Finset.Icc 3 k, f j := by
  rw [Icc_one_split k hk, Finset.sum_union]
  · simp [add_assoc]
  · simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    intro x hx h3
    rcases hx with rfl | rfl <;> omega

private lemma hockey_upper (r k : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 k, (j + r + 1).choose (r + 2) = (k + r + 2).choose (r + 3) := by
  rw [sum_Icc_one_eq_range]
  rw [show k = (k - 1) + 1 by omega]
  have hcongr : ∀ i ∈ Finset.range ((k - 1) + 1),
      (i + 1 + r + 1).choose (r + 2) = (i + (r + 2)).choose (r + 2) := by
    intro i _
    have e : i + 1 + r + 1 = i + (r + 2) := by omega
    rw [e]
  rw [Finset.sum_congr rfl hcongr, Nat.sum_range_add_choose (k - 1) (r + 2)]
  congr 1
  omega

private lemma excessAux_one_two (r : ℕ) : excessAux r 1 = 0 ∧ excessAux r 2 = 0 := by
  induction r with
  | zero => decide
  | succ r ih =>
    constructor
    · have h : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
      rw [excessAux, h, Finset.sum_singleton, ih.1]
    · have h : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
      rw [excessAux, h]
      simp [ih.1, ih.2]

private lemma lower_shift (r n : ℕ) :
    (n + (r + 2)).choose (r + 2) ≤ 3 * excessAux r (n + 3) := by
  induction r generalizing n with
  | zero =>
    rw [show n + (0 + 2) = n + 2 by omega, Nat.choose_two_right,
      show n + 2 - 1 = n + 1 by omega, excessAux, triangles]
    ring_nf
    omega
  | succ r ih =>
    rw [show n + (r + 1 + 2) = n + (r + 2) + 1 by omega,
      show (r + 1) + 2 = r + 3 by omega,
      ← Nat.sum_range_add_choose n (r + 2), excessAux]
    have hsplit : ∑ j ∈ Finset.Icc 1 (n + 3), excessAux r j
        = ∑ i ∈ Finset.range (n + 1), excessAux r (i + 3) := by
      rw [sum_Icc_one_split (fun j => excessAux r j) (n + 3) (by omega),
        (excessAux_one_two r).1, (excessAux_one_two r).2, zero_add, zero_add,
        sum_Icc_three_eq_range]
      have h : n + 3 - 2 = n + 1 := by omega
      rw [h]
    rw [hsplit, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => ih i)

private lemma upper_shift (r n : ℕ) :
    3 * excessAux r (n + 1) ≤ (n + r + 2).choose (r + 2) := by
  induction r generalizing n with
  | zero =>
    rw [excessAux, triangles, show n + 0 + 2 = n + 2 by omega, Nat.choose_two_right,
      show n + 2 - 1 = n + 1 by omega]
    ring_nf
    omega
  | succ r ih =>
    rw [excessAux]
    have hstep : 3 * ∑ j ∈ Finset.Icc 1 (n + 1), excessAux r j
        = ∑ j ∈ Finset.Icc 1 (n + 1), 3 * excessAux r j := by
      rw [Finset.mul_sum]
    rw [hstep]
    have hle : ∑ j ∈ Finset.Icc 1 (n + 1), 3 * excessAux r j
        ≤ ∑ j ∈ Finset.Icc 1 (n + 1), (j + r + 1).choose (r + 2) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have h := ih (j - 1)
      have e1 : (j - 1) + 1 = j := by omega
      have e2 : (j - 1) + r + 2 = j + r + 1 := by omega
      rw [e1, e2] at h
      exact h
    refine le_trans hle ?_
    rw [hockey_upper r (n + 1) (by omega)]
    have e1 : n + 1 + r + 2 = n + (r + 1) + 2 := by omega
    have e2 : r + 3 = (r + 1) + 2 := by omega
    rw [e1, e2]

theorem excess_lower (d k : ℕ) (hd : 2 ≤ d) (hk : 3 ≤ k) :
    (k + d - 3).choose d ≤ 3 * excess d k := by
  have h := lower_shift (d - 2) (k - 3)
  have hL : (k + d - 3).choose d = ((k - 3) + ((d - 2) + 2)).choose ((d - 2) + 2) := by
    congr 1 <;> omega
  have hR : excess d k = excessAux (d - 2) (k - 3 + 3) := by
    unfold excess
    congr 1
    omega
  rw [hL, hR]
  exact h

theorem excess_upper (d k : ℕ) (hd : 2 ≤ d) (hk : 1 ≤ k) :
    3 * excess d k ≤ binomB d k := by
  have h := upper_shift (d - 2) (k - 1)
  have hL : excess d k = excessAux (d - 2) (k - 1 + 1) := by
    unfold excess
    congr 1
    omega
  have hR : binomB d k = ((k - 1) + (d - 2) + 2).choose ((d - 2) + 2) := by
    unfold binomB
    congr 1 <;> omega
  rw [hL, hR]
  exact h

end GmmUniversal
