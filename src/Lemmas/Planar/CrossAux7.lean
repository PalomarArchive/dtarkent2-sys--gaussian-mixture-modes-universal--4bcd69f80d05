module

public import Lemmas.Planar.CrossAux6

@[expose] public section

set_option autoImplicit false
open Filter
open scoped Topology

namespace GmmUniversal

lemma int_cast_abs_eq_natAbs_aux (m : ℤ) : |(m : ℝ)| = (m.natAbs : ℝ) := by
  rcases Int.natAbs_eq m with h | h
  · rw [h]
    norm_num
  · rw [h]
    push_cast
    rw [abs_neg]
    norm_num

lemma int_abs_ge_one {m : ℤ} (hm : m ≠ 0) : (1 : ℝ) ≤ |(m : ℝ)| := by
  have hnat : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm
  rw [int_cast_abs_eq_natAbs_aux]
  exact_mod_cast hnat

lemma int_half_abs_ge (k : ℤ) : (1 / 2 : ℝ) ≤ |(k : ℝ) + 1 / 2| := by
  by_cases h : (0 : ℤ) ≤ k
  · have hkr : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1 / 2)]
    linarith
  · have hk1 : k ≤ -1 := by omega
    have hkr : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
    rw [abs_of_nonpos (by linarith : (k : ℝ) + 1 / 2 ≤ 0)]
    linarith

lemma dot2_sub_left (u v w : Vec 2) : dot2 (u - v) w = dot2 u w - dot2 v w := by
  simp [dot2, sub_mul, Finset.sum_sub_distrib]

lemma fin3_eq_triple (c c' c'' : Fin 3) (hc : c ≠ c') (h1 : c'' ≠ c) (h2 : c'' ≠ c')
    (x : Fin 3) : x = c ∨ x = c' ∨ x = c'' := by
  fin_cases c <;> fin_cases c' <;> fin_cases c'' <;> simp at hc h1 h2
  all_goals fin_cases x <;> simp

lemma same_fam_res_abs_ge_one {c : Fin 3} {i l : ℤ} {x : Vec 2} {u : ℝ}
    (hres : ridgeRes c i x = u) (hu : |u| ≤ 9 / 50) (hl : l ≠ i) :
    1 ≤ |ridgeRes c l x| := by
  rw [ridgeRes_same_family, hres]
  set m : ℤ := i - l with hmdef
  have hmne : m ≠ 0 := by dsimp [m]; omega
  have hmabs : (1 : ℝ) ≤ |(m : ℝ)| := int_abs_ge_one hmne
  have hL0pos : 0 < L0 := by unfold L0; norm_num
  have hL0m : |L0 * (m : ℝ)| = L0 * |(m : ℝ)| := by
    rw [abs_mul, abs_of_pos hL0pos]
  have htri : |L0 * (m : ℝ)| - |u| ≤ |u + L0 * (m : ℝ)| := by
    have h := abs_sub_abs_le_abs_sub (L0 * (m : ℝ)) (-u)
    have heq : L0 * (m : ℝ) - (-u) = u + L0 * (m : ℝ) := by ring
    rw [heq, abs_neg] at h
    exact h
  have hL0ge : L0 ≤ L0 * |(m : ℝ)| := by
    have h := mul_le_mul_of_nonneg_left hmabs (le_of_lt hL0pos)
    simpa using h
  rw [hL0m] at htri
  have hval : (1 : ℝ) ≤ L0 * |(m : ℝ)| - |u| := by
    unfold L0 at hL0ge
    unfold L0
    linarith [hL0ge, hu]
  linarith

lemma third_res_abs_ge_one {c c' c'' : Fin 3} (hc : c ≠ c') (h1 : c'' ≠ c) (h2 : c'' ≠ c')
    (i j l : ℤ) {x : Vec 2} {u v : ℝ}
    (huc : ridgeRes c i x = u) (hvc : ridgeRes c' j x = v)
    (hu : |u| ≤ 9 / 50) (hv : |v| ≤ 9 / 50) :
    1 ≤ |ridgeRes c'' l x| := by
  rw [third_res_eq hc h1 h2 i j l x u v huc hvc]
  set A : ℝ := (((i + j + l : ℤ) : ℝ) + 1 / 2) with hAdef
  have hk : (1 / 2 : ℝ) ≤ |A| := int_half_abs_ge (i + j + l)
  have hL0pos : 0 < L0 := by unfold L0; norm_num
  have hL0A : |L0 * A| = L0 * |A| := by rw [abs_mul, abs_of_pos hL0pos]
  have htri : |L0 * A| - |u + v| ≤ |L0 * A + (u + v)| := by
    have h := abs_sub_abs_le_abs_sub (L0 * A) (-(u + v))
    have heq : L0 * A - (-(u + v)) = L0 * A + (u + v) := by ring
    rw [heq, abs_neg] at h
    exact h
  have hneg : |-L0 * A - (u + v)| = |L0 * A + (u + v)| := by
    rw [show -L0 * A - (u + v) = -(L0 * A + (u + v)) by ring, abs_neg]
  rw [hneg]
  have hsumabs : |u + v| ≤ |u| + |v| := abs_add_le u v
  have hprod : L0 * (1 / 2) ≤ L0 * |A| :=
    mul_le_mul_of_nonneg_left hk (le_of_lt hL0pos)
  have hval : (1 : ℝ) ≤ L0 * |A| - |u + v| := by
    unfold L0 at hprod
    unfold L0
    linarith [hprod, hu, hv, hsumabs]
  linarith [htri, hL0A, hval]

lemma exists_small_gt_of_fderiv_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) {y h : E} (hd : HasFDerivAt F (fderiv ℝ F y) y)
    (hpos : 0 < fderiv ℝ F y h) {eps : ℝ} (heps : 0 < eps) :
    ∃ t : ℝ, 0 < t ∧ t < eps ∧ F (y + t • h) > F y := by
  have hline : HasDerivAt (fun t : ℝ => y + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add y
  have hd' : HasFDerivAt F (fderiv ℝ F y) (y + (0 : ℝ) • h) := by simpa using hd
  have hderiv : HasDerivAt (fun t : ℝ => F (y + t • h)) (fderiv ℝ F y h) 0 :=
    hd'.comp_hasDerivAt 0 hline
  have htend := hderiv.tendsto_slope_zero_right
  have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 (fderiv ℝ F y h) := isOpen_Ioi.mem_nhds hpos
  have hev1 := htend.eventually hmem
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < eps :=
    nhdsWithin_le_nhds (Iio_mem_nhds heps)
  have hevpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : ℝ) < t := self_mem_nhdsWithin
  obtain ⟨t, hv1, hv2, hvpos⟩ := (hev1.and (hev2.and hevpos)).exists
  refine ⟨t, hvpos, hv2, ?_⟩
  have hv1' : 0 < t⁻¹ * (F (y + t • h) - F y) := by
    simpa [smul_eq_mul, add_zero, zero_smul] using hv1
  have hdiff : 0 < F (y + t • h) - F y :=
    pos_of_mul_pos_right hv1' (le_of_lt (inv_pos.mpr hvpos))
  linarith

end GmmUniversal
