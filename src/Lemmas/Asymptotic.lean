module

public import Mathlib
public import Lemmas.Arithmetic

@[expose] public section

set_option autoImplicit false

namespace GmmUniversal

private lemma tendsto_nat_shift_sub (d : ℕ) (hd : 2 ≤ d) :
    Filter.Tendsto (fun k : ℕ => k + d - 3) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨b + 3, ?_⟩
  intro a ha
  omega

private lemma tendsto_shift (c : ℕ) :
    Filter.Tendsto (fun k : ℕ => k + c) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨b, ?_⟩
  intro a ha
  omega

private lemma choose_ratio_tendsto (d : ℕ) (hd : 2 ≤ d) :
    Filter.Tendsto (fun k : ℕ =>
      ((k + d - 3).choose d : ℝ) / ((k + d - 1).choose d : ℝ))
      Filter.atTop (nhds 1) := by
  have hnonzero : ∀ᶠ n : ℕ in Filter.atTop,
      ((n : ℝ) ^ d / (d.factorial : ℝ)) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hf : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
    positivity
  have heq : Filter.Tendsto (fun n : ℕ =>
      ((n.choose d : ℝ) / ((n : ℝ) ^ d / (d.factorial : ℝ)))) Filter.atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hnonzero).mp (isEquivalent_choose d)
  have hA : Filter.Tendsto (fun k : ℕ =>
      ((k + d - 3).choose d : ℝ) /
        ((((k + d - 3 : ℕ) : ℝ) ^ d) / (d.factorial : ℝ)))
      Filter.atTop (nhds 1) := heq.comp (tendsto_nat_shift_sub d hd)
  have hshift1 : Filter.Tendsto (fun k : ℕ => k + d - 1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, ?_⟩
    intro a ha
    omega
  have hB : Filter.Tendsto (fun k : ℕ =>
      ((k + d - 1).choose d : ℝ) /
        ((((k + d - 1 : ℕ) : ℝ) ^ d) / (d.factorial : ℝ)))
      Filter.atTop (nhds 1) := heq.comp hshift1

  have hbase : Filter.Tendsto (fun k : ℕ =>
      ((k + d - 3 : ℕ) : ℝ) / ((k + d - 1 : ℕ) : ℝ)) Filter.atTop (nhds 1) := by
    have h2 : Filter.Tendsto (fun k : ℕ => (2 : ℝ) / ((k + (d - 1) : ℕ) : ℝ))
        Filter.atTop (nhds 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp (tendsto_shift (d - 1))
    have h1 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) - (2 : ℝ) / ((k + (d - 1) : ℕ) : ℝ))
        Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub h2
    rw [sub_zero] at h1
    have h_eq : (fun k : ℕ => (1 : ℝ) - (2 : ℝ) / ((k + (d - 1) : ℕ) : ℝ))
        =ᶠ[Filter.atTop] (fun k : ℕ => ((k + d - 3 : ℕ) : ℝ) / ((k + d - 1 : ℕ) : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hsub : ((k + d - 3 : ℕ) : ℝ) = ((k + d - 1 : ℕ) : ℝ) - 2 := by
        have h3 : k + d - 3 + 2 = k + d - 1 := by omega
        have hc := congrArg (fun m : ℕ => (m : ℝ)) h3
        push_cast at hc
        linarith
      have h4 : k + d - 1 = k + (d - 1) := by omega
      rw [hsub, h4]
      have hpos : ((k + (d - 1) : ℕ) : ℝ) ≠ 0 := by
        have : 0 < k + (d - 1) := by omega
        exact_mod_cast (ne_of_gt this)
      field_simp
    exact Filter.Tendsto.congr' h_eq h1

  have hpow : Filter.Tendsto (fun k : ℕ =>
      ((((k + d - 3 : ℕ) : ℝ) ^ d) / (((k + d - 1 : ℕ) : ℝ) ^ d)))
      Filter.atTop (nhds 1) := by
    have h := hbase.pow d
    have h1 : (1 : ℝ) ^ d = 1 := one_pow d
    rw [h1] at h
    refine h.congr' ?_
    filter_upwards with k
    rw [div_pow]
  have hcomb : Filter.Tendsto (fun k : ℕ =>
      (((k + d - 3).choose d : ℝ) /
          ((((k + d - 3 : ℕ) : ℝ) ^ d) / (d.factorial : ℝ))) *
        (((((k + d - 3 : ℕ) : ℝ) ^ d) / (((k + d - 1 : ℕ) : ℝ) ^ d))) /
        (((k + d - 1).choose d : ℝ) /
          ((((k + d - 1 : ℕ) : ℝ) ^ d) / (d.factorial : ℝ))))
      Filter.atTop (nhds 1) := by
    have h := (hA.mul hpow).div hB (by norm_num : (1 : ℝ) ≠ 0)
    have hlim : (1 * 1 / 1 : ℝ) = 1 := by norm_num
    rw [hlim] at h
    exact h
  refine Filter.Tendsto.congr' ?_ hcomb
  filter_upwards [Filter.eventually_ge_atTop 3] with k hk
  have h1pos : (0 : ℝ) < ((k + d - 3 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < k + d - 3)
  have h2pos : (0 : ℝ) < ((k + d - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < k + d - 1)
  have hfpos : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hBpos : (0 : ℝ) < ((k + d - 1).choose d : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : d ≤ k + d - 1)
  have hApos : (0 : ℝ) < ((k + d - 3).choose d : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : d ≤ k + d - 3)
  have hd1 : (d.factorial : ℝ) ≠ 0 := hfpos.ne'
  have h1nz : ((k + d - 3 : ℕ) : ℝ) ≠ 0 := h1pos.ne'
  have h2nz : ((k + d - 1 : ℕ) : ℝ) ≠ 0 := h2pos.ne'
  have hBnz : ((k + d - 1).choose d : ℝ) ≠ 0 := hBpos.ne'
  field_simp

theorem asymptotic_ratio (d : ℕ) (hd : 2 ≤ d) :
    Filter.Tendsto (fun k : ℕ => ((binomB d k + excess d k : ℕ) : ℝ) / (binomB d k : ℝ))
      Filter.atTop (nhds (4 / 3)) := by
  have hr := choose_ratio_tendsto d hd
  have hEB : Filter.Tendsto (fun k : ℕ => ((excess d k : ℕ) : ℝ) / (binomB d k : ℝ))
      Filter.atTop (nhds (1 / 3)) := by
    have hg : Filter.Tendsto (fun k : ℕ =>
        (1 / 3 : ℝ) * (((k + d - 3).choose d : ℝ) / (binomB d k : ℝ)))
        Filter.atTop (nhds (1 / 3)) := by
      have h := hr.const_mul (1 / 3 : ℝ)
      have h1 : (1 / 3 : ℝ) * 1 = 1 / 3 := by norm_num
      rw [h1] at h
      simpa [binomB] using h
    have hupper : Filter.Tendsto (fun _k : ℕ => (1 / 3 : ℝ)) Filter.atTop (nhds (1 / 3)) :=
      tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (f := fun k : ℕ => ((excess d k : ℕ) : ℝ) / (binomB d k : ℝ))
      (g := fun k : ℕ => (1 / 3 : ℝ) * (((k + d - 3).choose d : ℝ) / (binomB d k : ℝ)))
      (h := fun _k : ℕ => (1 / 3 : ℝ)) hg hupper ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 3] with k hk
      have hBpos : (0 : ℝ) < (binomB d k : ℝ) := by
        unfold binomB
        exact_mod_cast Nat.choose_pos (by omega : d ≤ k + d - 1)
      have hlow := excess_lower d k hd hk
      have hC : ((k + d - 3).choose d : ℝ) ≤ 3 * ((excess d k : ℕ) : ℝ) :=
        by exact_mod_cast hlow
      calc (1 / 3 : ℝ) * (((k + d - 3).choose d : ℝ) / (binomB d k : ℝ))
          = (((k + d - 3).choose d : ℝ) / 3) / (binomB d k : ℝ) := by ring
        _ ≤ ((excess d k : ℕ) : ℝ) / (binomB d k : ℝ) := by
            apply div_le_div_of_nonneg_right _ hBpos.le
            linarith
    · filter_upwards [Filter.eventually_ge_atTop 3] with k hk
      have hBpos : (0 : ℝ) < (binomB d k : ℝ) := by
        unfold binomB
        exact_mod_cast Nat.choose_pos (by omega : d ≤ k + d - 1)
      have hup := excess_upper d k hd (by omega : 1 ≤ k)
      have h3E : (3 : ℝ) * ((excess d k : ℕ) : ℝ) ≤ (binomB d k : ℝ) :=
        by exact_mod_cast hup
      rw [div_le_iff₀ hBpos]
      linarith
  have hmain : Filter.Tendsto
      (fun k : ℕ => (1 : ℝ) + ((excess d k : ℕ) : ℝ) / (binomB d k : ℝ))
      Filter.atTop (nhds (4 / 3)) := by
    have hc : Filter.Tendsto (fun _k : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
    have h := hc.add hEB
    have h1 : (1 : ℝ) + 1 / 3 = 4 / 3 := by norm_num
    rw [h1] at h
    exact h
  refine Filter.Tendsto.congr' ?_ hmain
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hBpos : (0 : ℝ) < (binomB d k : ℝ) := by
    unfold binomB
    exact_mod_cast Nat.choose_pos (by omega : d ≤ k + d - 1)
  have hBnz : (binomB d k : ℝ) ≠ 0 := hBpos.ne'
  push_cast
  field_simp

end GmmUniversal
