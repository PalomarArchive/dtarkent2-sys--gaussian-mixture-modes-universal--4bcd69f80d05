module

public import Mathlib

@[expose] public section
set_option autoImplicit false
open Set Filter

namespace TestX

lemma pi_single_sum {n : ℕ} (v : Fin n → ℝ) :
    v = ∑ i, v i • (Pi.single i (1 : ℝ)) := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

lemma clm_expand {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (C : (Fin n → ℝ) →L[ℝ] F) (v : Fin n → ℝ) :
    C v = ∑ i, v i • C (Pi.single i (1 : ℝ)) := by
  conv_lhs => rw [pi_single_sum v]
  simp [map_sum, map_smul]

lemma clm_expand_real {n : ℕ} (B : (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ) :
    B v = ∑ i, v i * B (Pi.single i (1 : ℝ)) := by
  rw [clm_expand B v]
  simp [smul_eq_mul]

lemma bilinear_expand {n : ℕ}
    (B : (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ)) (v : Fin n → ℝ) :
    (B v) v = ∑ i, ∑ j, v i * v j * ((B (Pi.single i 1)) (Pi.single j 1)) := by
  classical
  have h1 : B v = ∑ i, v i • B (Pi.single i 1) := clm_expand B v
  calc (B v) v = (∑ i, v i • B (Pi.single i 1)) v := by rw [h1]
    _ = ∑ i, v i * ((B (Pi.single i 1)) v) := by
        simp [smul_apply, smul_eq_mul]
    _ = ∑ i, v i * (∑ j, v j * ((B (Pi.single i 1)) (Pi.single j 1))) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [clm_expand_real]
    _ = ∑ i, ∑ j, v i * v j * ((B (Pi.single i 1)) (Pi.single j 1)) := by
        simp [Finset.mul_sum, mul_assoc]

lemma sum_abs_mul_le {n : ℕ} (v : Fin n → ℝ) :
    (∑ i, ∑ j, |v i| * |v j|) ≤ (n : ℝ) * ∑ i, (v i) ^ 2 := by
  have hpoint : ∀ i j : Fin n, |v i| * |v j| ≤ ((v i) ^ 2 + (v j) ^ 2) / 2 := by
    intro i j
    have hsq : 0 ≤ (|v i| - |v j|) ^ 2 := sq_nonneg _
    have hi : |v i| ^ 2 = (v i) ^ 2 := sq_abs _
    have hj : |v j| ^ 2 = (v j) ^ 2 := sq_abs _
    nlinarith [hsq]
  have hinner : ∀ i : Fin n,
      (∑ j : Fin n, ((v i) ^ 2 + (v j) ^ 2) / 2) =
        (n : ℝ) * ((v i) ^ 2 / 2) + (∑ j : Fin n, (v j) ^ 2) / 2 := by
    intro i
    calc (∑ j : Fin n, ((v i) ^ 2 + (v j) ^ 2) / 2)
        = ∑ j : Fin n, ((v i) ^ 2 / 2 + (v j) ^ 2 / 2) := by
          refine Finset.sum_congr rfl ?_
          intro j hj; ring
      _ = ∑ j : Fin n, (v i) ^ 2 / 2 + ∑ j : Fin n, (v j) ^ 2 / 2 := by
          rw [Finset.sum_add_distrib]
      _ = (n : ℝ) * ((v i) ^ 2 / 2) + (∑ j : Fin n, (v j) ^ 2) / 2 := by
          congr 1
          · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          · rw [Finset.sum_div]
  have hsum_pair :
      (∑ i : Fin n, ∑ j : Fin n, ((v i) ^ 2 + (v j) ^ 2) / 2) =
        (n : ℝ) * ∑ i : Fin n, (v i) ^ 2 := by
    calc (∑ i : Fin n, ∑ j : Fin n, ((v i) ^ 2 + (v j) ^ 2) / 2)
        = ∑ i : Fin n, ((n : ℝ) * ((v i) ^ 2 / 2) +
            (∑ j : Fin n, (v j) ^ 2) / 2) := by
          exact Finset.sum_congr rfl (fun i _ => hinner i)
      _ = (∑ i : Fin n, (n : ℝ) * ((v i) ^ 2 / 2)) +
          (∑ i : Fin n, (∑ j : Fin n, (v j) ^ 2) / 2) := by
          rw [Finset.sum_add_distrib]
      _ = (n : ℝ) * (∑ i : Fin n, (v i) ^ 2 / 2) +
          (n : ℝ) * ((∑ j : Fin n, (v j) ^ 2) / 2) := by
          congr 1
          · rw [Finset.mul_sum]
          · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (n : ℝ) * ∑ i : Fin n, (v i) ^ 2 := by
          have hh : (∑ i : Fin n, (v i) ^ 2 / 2) = (∑ i, (v i) ^ 2) / 2 := by
            rw [Finset.sum_div]
          rw [hh]
          ring
  calc (∑ i : Fin n, ∑ j : Fin n, |v i| * |v j|)
      ≤ ∑ i : Fin n, ∑ j : Fin n, ((v i) ^ 2 + (v j) ^ 2) / 2 := by
        refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpoint i j))
    _ = (n : ℝ) * ∑ i : Fin n, (v i) ^ 2 := hsum_pair

end TestX
