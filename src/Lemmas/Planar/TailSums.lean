module

public import Lemmas.Planar.Defs
public import Lemmas.Planar.RidgeDefs
public import Lemmas.Planar.Tail
public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace GmmUniversal

private lemma int_cast_abs_eq_natAbs (m : ℤ) : |(m : ℝ)| = (m.natAbs : ℝ) := by
  rcases Int.natAbs_eq m with h | h
  · rw [h]
    norm_num
  · rw [h]
    push_cast
    rw [abs_neg]
    norm_num

private lemma geom_tail_range (N : ℕ) :
    ∑ i ∈ Finset.range N, (1 / 800 : ℝ) ^ (i + 1) ≤ 1 / 799 := by
  set r : ℝ := 1 / 800 with hrdef
  have hr0 : 0 ≤ r := by rw [hrdef]; norm_num
  have hrne : r ≠ 1 := by rw [hrdef]; norm_num
  have hsum : ∑ i ∈ Finset.range N, r ^ (i + 1) = r * ∑ i ∈ Finset.range N, r ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [pow_succ']
  rw [hsum, geom_sum_eq hrne N]
  have hpow : 0 ≤ r ^ N := pow_nonneg hr0 N
  have heq : r * ((r ^ N - 1) / (r - 1)) = (1 - r ^ N) / 799 := by
    rw [hrdef]
    field_simp
    ring
  rw [heq]
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

private lemma sum_pos_int_le {S : Finset ℤ} {N : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (hpos : ∀ m ∈ S, 1 ≤ m) (hle : ∀ m ∈ S, m.natAbs ≤ N) :
    ∑ m ∈ S, r ^ m.natAbs ≤ ∑ i ∈ Finset.range N, r ^ (i + 1) := by
  let P : Finset ℤ := (Finset.range N).image (fun i : ℕ => (i : ℤ) + 1)
  have hPsum : ∑ m ∈ P, r ^ m.natAbs = ∑ i ∈ Finset.range N, r ^ (i + 1) := by
    have hinj : Set.InjOn (fun i : ℕ => (i : ℤ) + 1) (Finset.range N : Set ℕ) := by
      intro a ha b hb h
      dsimp at h
      have h2 : (a : ℤ) = (b : ℤ) := by omega
      exact_mod_cast h2
    rw [show P = (Finset.range N).image (fun i : ℕ => (i : ℤ) + 1) from rfl,
      Finset.sum_image hinj]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hposi : (0 : ℤ) ≤ (i : ℤ) + 1 := by omega
    have habs : ((i : ℤ) + 1).natAbs = i + 1 := by
      have hcast := Int.natAbs_of_nonneg hposi
      omega
    rw [habs]
  rw [← hPsum]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro m hm
    simp only [P, Finset.mem_image, Finset.mem_range] at hm ⊢
    have hm1 : 1 ≤ m := hpos m hm
    have hleN : m.natAbs ≤ N := hle m hm
    have hm_cast : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg (by omega)
    have hnat1 : 1 ≤ m.natAbs := by omega
    refine ⟨m.natAbs - 1, ?_, ?_⟩
    · have hlt : m.natAbs - 1 < N := by omega
      exact hlt
    · have hsubcast : ((m.natAbs - 1 : ℕ) : ℤ) + 1 = (m.natAbs : ℤ) :=
        (by exact_mod_cast (Nat.sub_add_cancel hnat1) : ((m.natAbs - 1 : ℕ) : ℤ) + 1 = (m.natAbs : ℤ))
      exact hsubcast.trans hm_cast
  · intro m hmP hnot
    exact pow_nonneg hr0 _

private lemma sum_natAbs_le {S : Finset ℤ} {N : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (h0 : (0 : ℤ) ∉ S) (hle : ∀ m ∈ S, m.natAbs ≤ N) :
    ∑ m ∈ S, r ^ m.natAbs ≤ 2 * ∑ i ∈ Finset.range N, r ^ (i + 1) := by
  let Spos := S.filter (fun m : ℤ => 0 < m)
  let Sneg := S.filter (fun m : ℤ => ¬ 0 < m)
  have hsplit : ∑ m ∈ S, r ^ m.natAbs =
      ∑ m ∈ Spos, r ^ m.natAbs + ∑ m ∈ Sneg, r ^ m.natAbs := by
    have h := Finset.sum_filter_add_sum_filter_not (s := S) (p := fun m : ℤ => 0 < m)
      (f := fun m : ℤ => r ^ m.natAbs)
    exact h.symm
  have hposp : ∑ m ∈ Spos, r ^ m.natAbs ≤ ∑ i ∈ Finset.range N, r ^ (i + 1) := by
    apply sum_pos_int_le hr0
    · intro m hm
      have hm' := (Finset.mem_filter.mp hm).2
      omega
    · intro m hm
      exact hle m (Finset.mem_filter.mp hm).1
  have hneg_le : ∑ m ∈ Sneg, r ^ m.natAbs ≤ ∑ i ∈ Finset.range N, r ^ (i + 1) := by
    let T := Sneg.image (fun m : ℤ => -m)
    have hTsum : ∑ m ∈ Sneg, r ^ m.natAbs = ∑ n ∈ T, r ^ n.natAbs := by
      have hinj : Set.InjOn (fun m : ℤ => -m) (Sneg : Set ℤ) := by
        intro a ha b hb h
        dsimp at h
        omega
      have h := Finset.sum_image (s := Sneg) (g := fun m : ℤ => -m)
        (f := fun n : ℤ => r ^ n.natAbs) hinj
      rw [h]
      refine Finset.sum_congr rfl ?_
      intro m hm
      rw [Int.natAbs_neg]
    rw [hTsum]
    apply sum_pos_int_le hr0
    · intro n hn
      simp only [T, Finset.mem_image] at hn
      obtain ⟨m, hmSneg, rfl⟩ := hn
      have hmS := (Finset.mem_filter.mp hmSneg).1
      have hm' : ¬ 0 < m := (Finset.mem_filter.mp hmSneg).2
      have hmne : m ≠ 0 := fun hzero => h0 (hzero ▸ hmS)
      omega
    · intro n hn
      simp only [T, Finset.mem_image] at hn
      obtain ⟨m, hmSneg, rfl⟩ := hn
      have hmS := (Finset.mem_filter.mp hmSneg).1
      have h := hle m hmS
      rwa [Int.natAbs_neg]
  calc ∑ m ∈ S, r ^ m.natAbs
      = ∑ m ∈ Spos, r ^ m.natAbs + ∑ m ∈ Sneg, r ^ m.natAbs := hsplit
    _ ≤ ∑ i ∈ Finset.range N, r ^ (i + 1) + ∑ i ∈ Finset.range N, r ^ (i + 1) :=
        add_le_add hposp hneg_le
    _ = 2 * ∑ i ∈ Finset.range N, r ^ (i + 1) := by ring

private def slotK (k : ℤ) : ℕ :=
  if 0 ≤ k then (k - 1).natAbs else (-k).natAbs

private lemma slotK_hi {k : ℤ} (hk : 2 ≤ k) : slotK k = (k - 1).natAbs := by
  unfold slotK
  rw [ite_eq_left]
  omega

private lemma slotK_lo {k : ℤ} (hk : k ≤ -1) : slotK k = (-k).natAbs := by
  unfold slotK
  rw [ite_eq_right]
  omega

private lemma slotK_pos {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) : 1 ≤ slotK k := by
  unfold slotK
  split_ifs with h
  · have hk2 : 2 ≤ k := by omega
    have hne : k - 1 ≠ 0 := by omega
    have hpos := Int.natAbs_pos.mpr hne
    omega
  · have hne : -k ≠ 0 := by omega
    have hpos := Int.natAbs_pos.mpr hne
    omega

private lemma sum_slot_le {S : Finset ℤ} {N : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (h0 : (0 : ℤ) ∉ S) (h1 : (1 : ℤ) ∉ S) (hle : ∀ k ∈ S, slotK k ≤ N) :
    ∑ k ∈ S, r ^ slotK k ≤ 2 * ∑ i ∈ Finset.range N, r ^ (i + 1) := by
  let Shi := S.filter (fun k : ℤ => 0 ≤ k)
  let Slo := S.filter (fun k : ℤ => ¬ 0 ≤ k)
  have hsplit : ∑ k ∈ S, r ^ slotK k =
      ∑ k ∈ Shi, r ^ slotK k + ∑ k ∈ Slo, r ^ slotK k := by
    have h := Finset.sum_filter_add_sum_filter_not (s := S) (p := fun k : ℤ => 0 ≤ k)
      (f := fun k : ℤ => r ^ slotK k)
    exact h.symm
  have hhi : ∑ k ∈ Shi, r ^ slotK k ≤ ∑ i ∈ Finset.range N, r ^ (i + 1) := by
    let T := Shi.image (fun k : ℤ => k - 1)
    have hTsum : ∑ k ∈ Shi, r ^ slotK k = ∑ m ∈ T, r ^ m.natAbs := by
      have hinj : Set.InjOn (fun k : ℤ => k - 1) (Shi : Set ℤ) := by
        intro a ha b hb h
        dsimp at h
        omega
      have h := Finset.sum_image (s := Shi) (g := fun k : ℤ => k - 1)
        (f := fun m : ℤ => r ^ m.natAbs) hinj
      rw [h]
      refine Finset.sum_congr rfl ?_
      intro k hk
      have hkS := (Finset.mem_filter.mp hk).1
      have hkge0 : 0 ≤ k := (Finset.mem_filter.mp hk).2
      have hkne0 : k ≠ 0 := fun hz => h0 (hz ▸ hkS)
      have hkne1 : k ≠ 1 := fun hz => h1 (hz ▸ hkS)
      have hkge2 : 2 ≤ k := by omega
      rw [slotK_hi hkge2]
    rw [hTsum]
    apply sum_pos_int_le hr0
    · intro m hm
      simp only [T, Finset.mem_image] at hm
      obtain ⟨k, hkShi, rfl⟩ := hm
      have hkS := (Finset.mem_filter.mp hkShi).1
      have hkge0 := (Finset.mem_filter.mp hkShi).2
      have hkne0 : k ≠ 0 := fun hz => h0 (hz ▸ hkS)
      have hkne1 : k ≠ 1 := fun hz => h1 (hz ▸ hkS)
      have hkge2 : 2 ≤ k := by omega
      omega
    · intro m hm
      simp only [T, Finset.mem_image] at hm
      obtain ⟨k, hkShi, rfl⟩ := hm
      have hkS := (Finset.mem_filter.mp hkShi).1
      have hleN := hle k hkS
      have hkge0 := (Finset.mem_filter.mp hkShi).2
      have hkne0 : k ≠ 0 := fun hz => h0 (hz ▸ hkS)
      have hkne1 : k ≠ 1 := fun hz => h1 (hz ▸ hkS)
      have hkge2 : 2 ≤ k := by omega
      rw [slotK_hi hkge2] at hleN
      exact hleN
  have hlo : ∑ k ∈ Slo, r ^ slotK k ≤ ∑ i ∈ Finset.range N, r ^ (i + 1) := by
    let T := Slo.image (fun k : ℤ => -k)
    have hTsum : ∑ k ∈ Slo, r ^ slotK k = ∑ m ∈ T, r ^ m.natAbs := by
      have hinj : Set.InjOn (fun k : ℤ => -k) (Slo : Set ℤ) := by
        intro a ha b hb h
        dsimp at h
        omega
      have h := Finset.sum_image (s := Slo) (g := fun k : ℤ => -k)
        (f := fun m : ℤ => r ^ m.natAbs) hinj
      rw [h]
      refine Finset.sum_congr rfl ?_
      intro k hk
      have hknot := (Finset.mem_filter.mp hk).2
      have hkle1 : k ≤ -1 := by omega
      rw [slotK_lo hkle1]
    rw [hTsum]
    apply sum_pos_int_le hr0
    · intro m hm
      simp only [T, Finset.mem_image] at hm
      obtain ⟨k, hkSlo, rfl⟩ := hm
      have hknot := (Finset.mem_filter.mp hkSlo).2
      omega
    · intro m hm
      simp only [T, Finset.mem_image] at hm
      obtain ⟨k, hkSlo, rfl⟩ := hm
      have hkS := (Finset.mem_filter.mp hkSlo).1
      have hleN := hle k hkS
      have hknot := (Finset.mem_filter.mp hkSlo).2
      have hkle1 : k ≤ -1 := by omega
      rw [slotK_lo hkle1] at hleN
      exact hleN
  calc ∑ k ∈ S, r ^ slotK k
      = ∑ k ∈ Shi, r ^ slotK k + ∑ k ∈ Slo, r ^ slotK k := hsplit
    _ ≤ ∑ i ∈ Finset.range N, r ^ (i + 1) + ∑ i ∈ Finset.range N, r ^ (i + 1) :=
        add_le_add hhi hlo
    _ = 2 * ∑ i ∈ Finset.range N, r ^ (i + 1) := by ring

private lemma tail_term_abs_ge {s : ℝ} (hs : |s| ≤ 1) {m : ℤ} (hm : m ≠ 0) :
    D0 * (m.natAbs : ℝ) ≤ |s + L0 * (m : ℝ)| := by
  have hmabs : |(m : ℝ)| = (m.natAbs : ℝ) := int_cast_abs_eq_natAbs m
  have hn1 : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm
  have hn1R : (1 : ℝ) ≤ (m.natAbs : ℝ) := by exact_mod_cast hn1
  have hL0pos : 0 < L0 := by norm_num [L0]
  have htri : |L0 * (m : ℝ)| - |s| ≤ |s + L0 * (m : ℝ)| := by
    have h := abs_sub_abs_le_abs_sub (L0 * (m : ℝ)) (-s)
    have heq : L0 * (m : ℝ) - (-s) = s + L0 * (m : ℝ) := by ring
    rw [heq, abs_neg] at h
    exact h
  have hL0m : |L0 * (m : ℝ)| = L0 * (m.natAbs : ℝ) := by
    rw [abs_mul, abs_of_pos hL0pos, hmabs]
  rw [hL0m] at htri
  have hdiff : D0 * (m.natAbs : ℝ) ≤ L0 * (m.natAbs : ℝ) - |s| := by
    unfold L0 D0 at *
    nlinarith
  linarith

private lemma psi_bound_of_tail {t : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (ht : D0 * (n : ℝ) ≤ |t|) :
    |(t ^ 2 - 1) * gf t| ≤ (1 / 800 : ℝ) ^ n := by
  have htail := planar_tail_bound.2 n hn t ht
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hD0pos : 0 < D0 := by norm_num [D0]
  have hD0_ge1 : (1 : ℝ) ≤ D0 := by norm_num [D0]
  have ht_ge1 : 1 ≤ |t| := by
    have h1 : D0 ≤ D0 * (n : ℝ) := by nlinarith
    linarith
  have hsqge : 1 ≤ t ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg t, ht_ge1]
  have hgfpos : 0 < gf t := Real.exp_pos _
  have hstep : |(t ^ 2 - 1) * gf t| = (t ^ 2 - 1) * gf t := by
    rw [abs_mul, abs_of_pos hgfpos, abs_of_nonneg (by linarith)]
  calc |(t ^ 2 - 1) * gf t| = (t ^ 2 - 1) * gf t := hstep
    _ ≤ t ^ 2 * gf t := by
        exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hgfpos)
    _ ≤ (1 / 800 : ℝ) ^ n := htail

private lemma psi_bound_of_tail' {t : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (ht : D0 * (n : ℝ) ≤ |t|) :
    |t ^ 2 - 1| * gf t ≤ (1 / 800 : ℝ) ^ n := by
  have h := psi_bound_of_tail hn ht
  rwa [abs_mul, abs_of_pos (show 0 < gf t from Real.exp_pos _)] at h

private lemma q_bound_of_tail {t : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (ht : D0 * (n : ℝ) ≤ |t|) :
    |t * gf t| ≤ (1 / D0) * (1 / 800 : ℝ) ^ n := by
  have htail := planar_tail_bound.2 n hn t ht
  have hD0pos : 0 < D0 := by norm_num [D0]
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ht_ge_D0 : D0 ≤ |t| := by
    have h1 : D0 ≤ D0 * (n : ℝ) := by nlinarith
    linarith
  have hgfpos : 0 < gf t := Real.exp_pos _
  have hstep : |t * gf t| = |t| * gf t := by
    rw [abs_mul, abs_of_pos hgfpos]
  have hle1 : |t| * gf t ≤ (1 / D0) * (t ^ 2 * gf t) := by
    have hnonneg : 0 ≤ gf t := le_of_lt hgfpos
    have hratio : 1 ≤ |t| / D0 := by
      rw [le_div_iff₀ hD0pos]
      linarith
    have habs_nonneg : 0 ≤ |t| := abs_nonneg t
    have h1 : |t| ≤ (|t| / D0) * |t| := by
      calc |t| = 1 * |t| := by ring
        _ ≤ (|t| / D0) * |t| := mul_le_mul_of_nonneg_right hratio habs_nonneg
    have h2 : |t| * gf t ≤ (|t| / D0) * |t| * gf t :=
      mul_le_mul_of_nonneg_right h1 hnonneg
    have heq : (|t| / D0) * |t| * gf t = (1 / D0) * (t ^ 2 * gf t) := by
      rw [← sq_abs t]
      ring
    linarith
  calc |t * gf t| = |t| * gf t := hstep
    _ ≤ (1 / D0) * (t ^ 2 * gf t) := hle1
    _ ≤ (1 / D0) * (1 / 800 : ℝ) ^ n := by
        apply mul_le_mul_of_nonneg_left htail
        exact div_nonneg zero_le_one (le_of_lt hD0pos)

private lemma tail2_term_abs_ge {d : ℝ} (hd : |d| ≤ 9 / 25) {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    D0 * (slotK k : ℝ) ≤ |-L0 / 2 + d + L0 * (k : ℝ)| := by
  by_cases hcase : 0 ≤ k
  · have hk2 : 2 ≤ k := by omega
    have hslot : slotK k = (k - 1).natAbs := slotK_hi hk2
    have hkm1pos : (0 : ℤ) ≤ k - 1 := by omega
    have hcast_int : ((k - 1).natAbs : ℤ) = k - 1 := Int.natAbs_of_nonneg hkm1pos
    have hcast : ((slotK k : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [hslot]
      have h2 : (((k - 1).natAbs : ℤ) : ℝ) = (k : ℝ) - 1 := by
        rw [hcast_int]
        push_cast
        ring
      simpa using h2
    set A : ℝ := L0 * ((k : ℝ) - 1 / 2)
    have hL0pos : 0 < L0 := by norm_num [L0]
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hA : 0 ≤ A := by
      apply mul_nonneg (le_of_lt hL0pos)
      linarith
    have htri : |A| - |d| ≤ |A + d| := by
      have h := abs_sub_abs_le_abs_sub A (-d)
      have heq : A - (-d) = A + d := by ring
      rw [heq, abs_neg] at h
      exact h
    have hAeq : |A| = A := abs_of_nonneg hA
    have ht_eq : -L0 / 2 + d + L0 * (k : ℝ) = A + d := by
      simp only [A]
      ring
    rw [ht_eq]
    have hlower : D0 * ((slotK k : ℕ) : ℝ) ≤ A - |d| := by
      rw [hcast]
      have hd9 : |d| ≤ 9 / 25 := hd
      unfold A L0 D0
      nlinarith
    linarith
  · have hkle : k ≤ -1 := by omega
    have hslot : slotK k = (-k).natAbs := slotK_lo hkle
    have hnegkpos : (0 : ℤ) ≤ -k := by omega
    have hcast_int : ((-k).natAbs : ℤ) = -k := Int.natAbs_of_nonneg hnegkpos
    have hcast : ((slotK k : ℕ) : ℝ) = -(k : ℝ) := by
      rw [hslot]
      have h2 : (((-k).natAbs : ℤ) : ℝ) = -(k : ℝ) := by
        rw [hcast_int]
        push_cast
        ring
      simpa using h2
    set A : ℝ := -L0 * ((-(k : ℝ)) + 1 / 2)
    have hL0pos : 0 < L0 := by norm_num [L0]
    have hkR : (k : ℝ) ≤ -1 := by exact_mod_cast hkle
    have hA : A ≤ 0 := by
      have harg : 0 ≤ (-(k : ℝ)) + 1 / 2 := by linarith
      have hprod : 0 ≤ L0 * ((-(k : ℝ)) + 1 / 2) :=
        mul_nonneg (le_of_lt hL0pos) harg
      have hAeq : A = -(L0 * ((-(k : ℝ)) + 1 / 2)) := by simp only [A]; ring
      rw [hAeq]
      linarith
    have htri : |A| - |d| ≤ |A + d| := by
      have h := abs_sub_abs_le_abs_sub A (-d)
      have heq : A - (-d) = A + d := by ring
      rw [heq, abs_neg] at h
      exact h
    have hAabs : |A| = -A := abs_of_nonpos hA
    have ht_eq : -L0 / 2 + d + L0 * (k : ℝ) = A + d := by
      simp only [A]
      ring
    rw [ht_eq]
    have hlower : D0 * ((slotK k : ℕ) : ℝ) ≤ -A - |d| := by
      rw [hcast]
      have hd9 : |d| ≤ 9 / 25 := hd
      unfold A L0 D0
      nlinarith
    linarith

theorem psi_q_tail_sums :
    (∀ (s : ℝ), |s| ≤ 1 → ∀ S : Finset ℤ, (0 : ℤ) ∉ S →
        ∑ m ∈ S, |(s + L0 * m) ^ 2 - 1| * gf (s + L0 * m) ≤ 2 / 799 ∧
        ∑ m ∈ S, |(s + L0 * m) * gf (s + L0 * m)| ≤ 5 / 8789) ∧
    (∀ (d : ℝ), |d| ≤ 9 / 25 → ∀ S : Finset ℤ, (0 : ℤ) ∉ S → (1 : ℤ) ∉ S →
        ∑ k ∈ S, |(-L0 / 2 + d + L0 * k) ^ 2 - 1| * gf (-L0 / 2 + d + L0 * k) ≤ 2 / 799 ∧
        ∑ k ∈ S, |(-L0 / 2 + d + L0 * k) * gf (-L0 / 2 + d + L0 * k)| ≤ 5 / 8789) := by
  constructor
  · intro s hs S hS0
    set r : ℝ := 1 / 800 with hrdef
    have hr0 : 0 ≤ r := by rw [hrdef]; norm_num
    let N : ℕ := ∑ m ∈ S, m.natAbs
    have hleN : ∀ m ∈ S, m.natAbs ≤ N := by
      intro m hm
      exact Finset.single_le_sum (fun x hx => Nat.zero_le _) (f := fun x : ℤ => x.natAbs) hm
    have hsum : ∑ m ∈ S, r ^ m.natAbs ≤ 2 * ∑ i ∈ Finset.range N, r ^ (i + 1) :=
      sum_natAbs_le hr0 hS0 hleN
    have hbound : ∑ m ∈ S, r ^ m.natAbs ≤ 2 / 799 := by
      calc ∑ m ∈ S, r ^ m.natAbs
          ≤ 2 * ∑ i ∈ Finset.range N, r ^ (i + 1) := hsum
        _ ≤ 2 * (1 / 799) := by
            exact mul_le_mul_of_nonneg_left (geom_tail_range N) (by norm_num)
        _ = 2 / 799 := by norm_num
    constructor
    · have hterm : ∑ m ∈ S, |(s + L0 * m) ^ 2 - 1| * gf (s + L0 * m) ≤
          ∑ m ∈ S, r ^ m.natAbs := by
        apply Finset.sum_le_sum
        intro m hm
        have hmne : m ≠ 0 := fun hz => hS0 (hz ▸ hm)
        have hn1 : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hmne
        have hp := psi_bound_of_tail' hn1 (tail_term_abs_ge hs hmne)
        simpa [hrdef] using hp
      exact le_trans hterm hbound
    · have hterm : ∑ m ∈ S, |(s + L0 * m) * gf (s + L0 * m)| ≤
          ∑ m ∈ S, (1 / D0) * r ^ m.natAbs := by
        apply Finset.sum_le_sum
        intro m hm
        have hmne : m ≠ 0 := fun hz => hS0 (hz ▸ hm)
        have hn1 : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hmne
        have hq := q_bound_of_tail hn1 (tail_term_abs_ge hs hmne)
        simpa [hrdef] using hq
      have hfactor : ∑ m ∈ S, (1 / D0) * r ^ m.natAbs =
          (1 / D0) * ∑ m ∈ S, r ^ m.natAbs := by
        rw [Finset.mul_sum]
      have hD0pos : 0 < D0 := by norm_num [D0]
      have hb2 : (1 / D0) * ∑ m ∈ S, r ^ m.natAbs ≤ (1 / D0) * (2 / 799) := by
        apply mul_le_mul_of_nonneg_left hbound
        exact div_nonneg zero_le_one (le_of_lt hD0pos)
      have hconst : (1 / D0) * (2 / 799) = 5 / 8789 := by
        unfold D0
        norm_num
      calc ∑ m ∈ S, |(s + L0 * m) * gf (s + L0 * m)|
          ≤ ∑ m ∈ S, (1 / D0) * r ^ m.natAbs := hterm
        _ = (1 / D0) * ∑ m ∈ S, r ^ m.natAbs := hfactor
        _ ≤ (1 / D0) * (2 / 799) := hb2
        _ = 5 / 8789 := hconst
  · intro d hd S hS0 hS1
    set r : ℝ := 1 / 800 with hrdef
    have hr0 : 0 ≤ r := by rw [hrdef]; norm_num
    let N : ℕ := ∑ k ∈ S, slotK k
    have hleN : ∀ k ∈ S, slotK k ≤ N := by
      intro k hk
      exact Finset.single_le_sum (fun x hx => Nat.zero_le _) (f := fun x : ℤ => slotK x) hk
    have hsum : ∑ k ∈ S, r ^ slotK k ≤ 2 * ∑ i ∈ Finset.range N, r ^ (i + 1) :=
      sum_slot_le hr0 hS0 hS1 hleN
    have hbound : ∑ k ∈ S, r ^ slotK k ≤ 2 / 799 := by
      calc ∑ k ∈ S, r ^ slotK k
          ≤ 2 * ∑ i ∈ Finset.range N, r ^ (i + 1) := hsum
        _ ≤ 2 * (1 / 799) := by
            exact mul_le_mul_of_nonneg_left (geom_tail_range N) (by norm_num)
        _ = 2 / 799 := by norm_num
    constructor
    · have hterm : ∑ k ∈ S, |(-L0 / 2 + d + L0 * k) ^ 2 - 1| *
            gf (-L0 / 2 + d + L0 * k) ≤ ∑ k ∈ S, r ^ slotK k := by
        apply Finset.sum_le_sum
        intro k hk
        have hk0 : k ≠ 0 := fun hz => hS0 (hz ▸ hk)
        have hk1 : k ≠ 1 := fun hz => hS1 (hz ▸ hk)
        have hp := psi_bound_of_tail' (slotK_pos hk0 hk1) (tail2_term_abs_ge hd hk0 hk1)
        simpa [hrdef] using hp
      exact le_trans hterm hbound
    · have hterm : ∑ k ∈ S, |(-L0 / 2 + d + L0 * k) *
            gf (-L0 / 2 + d + L0 * k)| ≤ ∑ k ∈ S, (1 / D0) * r ^ slotK k := by
        apply Finset.sum_le_sum
        intro k hk
        have hk0 : k ≠ 0 := fun hz => hS0 (hz ▸ hk)
        have hk1 : k ≠ 1 := fun hz => hS1 (hz ▸ hk)
        have hq := q_bound_of_tail (slotK_pos hk0 hk1) (tail2_term_abs_ge hd hk0 hk1)
        simpa [hrdef] using hq
      have hfactor : ∑ k ∈ S, (1 / D0) * r ^ slotK k =
          (1 / D0) * ∑ k ∈ S, r ^ slotK k := by
        rw [Finset.mul_sum]
      have hD0pos : 0 < D0 := by norm_num [D0]
      have hb2 : (1 / D0) * ∑ k ∈ S, r ^ slotK k ≤ (1 / D0) * (2 / 799) := by
        apply mul_le_mul_of_nonneg_left hbound
        exact div_nonneg zero_le_one (le_of_lt hD0pos)
      have hconst : (1 / D0) * (2 / 799) = 5 / 8789 := by
        unfold D0
        norm_num
      calc ∑ k ∈ S, |(-L0 / 2 + d + L0 * k) * gf (-L0 / 2 + d + L0 * k)|
          ≤ ∑ k ∈ S, (1 / D0) * r ^ slotK k := hterm
        _ = (1 / D0) * ∑ k ∈ S, r ^ slotK k := hfactor
        _ ≤ (1 / D0) * (2 / 799) := hb2
        _ = 5 / 8789 := hconst

end GmmUniversal
