module

public import Lemmas.Defs
public import Lemmas.Planar.Defs
public import Lemmas.Planar.RidgeDefs
public import Lemmas.Planar.List
public import Lemmas.Planar.Enum
public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace GmmUniversal

lemma sum_pref_nat (k : ℕ) (f : Fin 3 × ℤ → ℕ) :
    ∑ p ∈ pref k, f p = ∑ c : Fin 3, ∑ i ∈ ivs k c, f (c, i) := by
  unfold pref
  rw [Finset.sum_biUnion ?_]
  · refine Finset.sum_congr rfl ?_
    intro c hc
    refine Finset.sum_image ?_
    intro a ha b hb h
    exact (Prod.mk.inj h).2
  · intro c hc c' hc' hne
    change Disjoint ((ivs k c).image (fun i => (c, i))) ((ivs k c').image (fun i => (c', i)))
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [Finset.mem_image] at hp hp'
    obtain ⟨a, ha, rfl⟩ := hp
    obtain ⟨b, hb, h⟩ := hp'
    simp only [Prod.mk.injEq] at h
    exact hne h.1.symm

noncomputable def famSet (k : ℕ) (c : Fin 3) : Finset (Fin 3 × ℤ) :=
  (ivs k c).image (fun i => (c, i))

lemma mem_famSet_mk (k : ℕ) (c c' : Fin 3) (i : ℤ) :
    (c, i) ∈ famSet k c' ↔ c = c' ∧ i ∈ ivs k c' := by
  rw [famSet, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, h⟩
    rw [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, ha⟩
  · rintro ⟨rfl, hi⟩
    exact ⟨i, hi, rfl⟩

lemma card_ivs (k : ℕ) (c : Fin 3) : (ivs k c).card = famLen k c := by
  unfold ivs famLen
  rw [Int.card_Icc]
  congr 1
  omega

lemma card_famSet (k : ℕ) (c : Fin 3) : (famSet k c).card = famLen k c := by
  unfold famSet
  rw [Finset.card_image_of_injective]
  · exact card_ivs k c
  · intro a b h
    exact (Prod.mk.inj h).2

lemma pref_eq_fam_union (k : ℕ) :
    pref k = famSet k 0 ∪ famSet k 1 ∪ famSet k 2 := by
  ext p
  rcases p with ⟨c, i⟩
  fin_cases c <;>
    simp [pref, famSet, ivs, Finset.mem_image, Finset.mem_Icc, Finset.mem_biUnion,
      Finset.mem_union]

noncomputable def crossIdx (k : ℕ) : Finset ((Fin 3 × ℤ) × (Fin 3 × ℤ)) :=
  ((pref k) ×ˢ (pref k)).filter (fun q => q.1.1 < q.2.1)

lemma crossIdx_eq_union (k : ℕ) :
    crossIdx k =
      (famSet k 0 ×ˢ famSet k 1) ∪ (famSet k 0 ×ˢ famSet k 2) ∪
        (famSet k 1 ×ˢ famSet k 2) := by
  ext q
  rcases q with ⟨⟨c, i⟩, ⟨c', j⟩⟩
  simp only [crossIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_union, mem_pref, mem_famSet_mk]
  constructor
  · rintro ⟨⟨hi, hj⟩, hlt⟩
    fin_cases c <;> fin_cases c' <;> simp at hlt hi hj ⊢
    all_goals simp [hi, hj]
  · rintro ((h | h) | h)
    · rcases h with ⟨⟨hc, hi⟩, ⟨hc', hj⟩⟩
      subst hc; subst hc'; exact ⟨⟨hi, hj⟩, by decide⟩
    · rcases h with ⟨⟨hc, hi⟩, ⟨hc', hj⟩⟩
      subst hc; subst hc'; exact ⟨⟨hi, hj⟩, by decide⟩
    · rcases h with ⟨⟨hc, hi⟩, ⟨hc', hj⟩⟩
      subst hc; subst hc'; exact ⟨⟨hi, hj⟩, by decide⟩

lemma disjoint_01_02 (k : ℕ) :
    Disjoint (famSet k 0 ×ˢ famSet k 1) (famSet k 0 ×ˢ famSet k 2) := by
  rw [Finset.disjoint_left]
  intro q hq1 hq2
  rcases q with ⟨⟨c, i⟩, ⟨c', j⟩⟩
  simp only [Finset.mem_product, mem_famSet_mk] at hq1 hq2
  obtain ⟨_, ⟨hc1, _⟩⟩ := hq1
  obtain ⟨_, ⟨hc2, _⟩⟩ := hq2
  rw [hc1] at hc2
  exact absurd hc2 (by decide)

lemma disjoint_01_12 (k : ℕ) :
    Disjoint (famSet k 0 ×ˢ famSet k 1) (famSet k 1 ×ˢ famSet k 2) := by
  rw [Finset.disjoint_left]
  intro q hq1 hq2
  rcases q with ⟨⟨c, i⟩, ⟨c', j⟩⟩
  simp only [Finset.mem_product, mem_famSet_mk] at hq1 hq2
  obtain ⟨⟨hc1, _⟩, _⟩ := hq1
  obtain ⟨⟨hc2, _⟩, _⟩ := hq2
  rw [hc1] at hc2
  exact absurd hc2 (by decide)

lemma disjoint_02_12 (k : ℕ) :
    Disjoint (famSet k 0 ×ˢ famSet k 2) (famSet k 1 ×ˢ famSet k 2) := by
  rw [Finset.disjoint_left]
  intro q hq1 hq2
  rcases q with ⟨⟨c, i⟩, ⟨c', j⟩⟩
  simp only [Finset.mem_product, mem_famSet_mk] at hq1 hq2
  obtain ⟨⟨hc1, _⟩, _⟩ := hq1
  obtain ⟨⟨hc2, _⟩, _⟩ := hq2
  rw [hc1] at hc2
  exact absurd hc2 (by decide)

lemma card_crossIdx (k : ℕ) :
    (crossIdx k).card = famLen k 0 * famLen k 1 + famLen k 0 * famLen k 2 + famLen k 1 * famLen k 2 := by
  rw [crossIdx_eq_union]
  have hd1 : Disjoint (famSet k 0 ×ˢ famSet k 1) (famSet k 0 ×ˢ famSet k 2) :=
    disjoint_01_02 k
  have hd2 : Disjoint ((famSet k 0 ×ˢ famSet k 1) ∪ (famSet k 0 ×ˢ famSet k 2))
      (famSet k 1 ×ˢ famSet k 2) := by
    rw [Finset.disjoint_union_left]
    exact ⟨disjoint_01_12 k, disjoint_02_12 k⟩
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  simp [Finset.card_product, card_famSet, add_assoc]

noncomputable def sameFamIdx (k : ℕ) (c : Fin 3) : Finset ((Fin 3 × ℤ) × (Fin 3 × ℤ)) :=
  ((famSet k c) ×ˢ (famSet k c)).filter (fun q => q.1.2 < q.2.2)

noncomputable def sameIdx (k : ℕ) : Finset ((Fin 3 × ℤ) × (Fin 3 × ℤ)) :=
  ((pref k) ×ˢ (pref k)).filter (fun q => q.1.1 = q.2.1 ∧ q.1.2 < q.2.2)

lemma sameIdx_eq_union (k : ℕ) :
    sameIdx k = sameFamIdx k 0 ∪ sameFamIdx k 1 ∪ sameFamIdx k 2 := by
  ext q
  rcases q with ⟨⟨c, i⟩, ⟨c', j⟩⟩
  simp only [sameIdx, sameFamIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
    mem_pref, mem_famSet_mk]
  constructor
  · rintro ⟨⟨hi, hj⟩, hcc, hij⟩
    subst hcc
    fin_cases c
    · have hi' : i ∈ ivs k 0 := by simpa using hi
      have hj' : j ∈ ivs k 0 := by simpa using hj
      simp [hi', hj', hij]
    · have hi' : i ∈ ivs k 1 := by simpa using hi
      have hj' : j ∈ ivs k 1 := by simpa using hj
      simp [hi', hj', hij]
    · have hi' : i ∈ ivs k 2 := by simpa using hi
      have hj' : j ∈ ivs k 2 := by simpa using hj
      simp [hi', hj', hij]
  · rintro ((h | h) | h)
    · rcases h with ⟨⟨⟨hc, hi⟩, ⟨hc', hj⟩⟩, hij⟩
      subst hc; subst hc'; exact ⟨⟨hi, hj⟩, rfl, hij⟩
    · rcases h with ⟨⟨⟨hc, hi⟩, ⟨hc', hj⟩⟩, hij⟩
      subst hc; subst hc'; exact ⟨⟨hi, hj⟩, rfl, hij⟩
    · rcases h with ⟨⟨⟨hc, hi⟩, ⟨hc', hj⟩⟩, hij⟩
      subst hc; subst hc'; exact ⟨⟨hi, hj⟩, rfl, hij⟩

lemma card_sameFamIdx (k : ℕ) (c : Fin 3) :
    (sameFamIdx k c).card = (famLen k c).choose 2 := by
  let S : Finset (ℤ × ℤ) :=
    ((ivs k c) ×ˢ (ivs k c)).filter (fun p => p.1 < p.2)
  let φ : ℤ × ℤ → (Fin 3 × ℤ) × (Fin 3 × ℤ) := fun p => ((c, p.1), (c, p.2))
  have himg : sameFamIdx k c = S.image φ := by
    ext q
    rcases q with ⟨⟨c1, i⟩, ⟨c2, j⟩⟩
    simp only [sameFamIdx, S, φ, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
      mem_famSet_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hc1, hi⟩, ⟨hc2, hj⟩⟩, hij⟩
      subst hc1; subst hc2
      exact ⟨(i, j), ⟨⟨hi, hj⟩, hij⟩, by simp⟩
    · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, hq⟩
      simp only [Prod.mk.injEq] at hq
      obtain ⟨⟨hc1, hi_eq⟩, ⟨hc2, hj_eq⟩⟩ := hq
      subst hc1; subst hc2
      have hi : i ∈ ivs k c := by rw [← hi_eq]; exact ha
      have hj : j ∈ ivs k c := by rw [← hj_eq]; exact hb
      refine ⟨⟨⟨rfl, hi⟩, ⟨rfl, hj⟩⟩, ?_⟩
      rw [← hi_eq, ← hj_eq]
      exact hab
  rw [himg, Finset.card_image_of_injective]
  · have hc := Finset.card_product_filter_lt (s := ivs k c)
    simpa [S, card_ivs] using hc
  · intro p p' h
    have h1 := congrArg (fun x : (Fin 3 × ℤ) × (Fin 3 × ℤ) => (x.1.2, x.2.2)) h
    simp only [Prod.mk.injEq] at h1
    exact Prod.ext h1.1 h1.2

lemma disjoint_sameFam_0_1 (k : ℕ) : Disjoint (sameFamIdx k 0) (sameFamIdx k 1) := by
  rw [Finset.disjoint_left]
  intro q hq0 hq1
  rcases q with ⟨⟨c, i⟩, ⟨c', j⟩⟩
  simp only [sameFamIdx, Finset.mem_filter, Finset.mem_product, mem_famSet_mk] at hq0 hq1
  obtain ⟨⟨⟨hc0, _⟩, _⟩, _⟩ := hq0
  obtain ⟨⟨⟨hc1, _⟩, _⟩, _⟩ := hq1
  rw [hc0] at hc1
  exact absurd hc1 (by decide)

lemma disjoint_sameFam_0_2 (k : ℕ) : Disjoint (sameFamIdx k 0) (sameFamIdx k 2) := by
  rw [Finset.disjoint_left]
  intro q hq0 hq2
  rcases q with ⟨⟨c, i⟩, ⟨c', j⟩⟩
  simp only [sameFamIdx, Finset.mem_filter, Finset.mem_product, mem_famSet_mk] at hq0 hq2
  obtain ⟨⟨⟨hc0, _⟩, _⟩, _⟩ := hq0
  obtain ⟨⟨⟨hc2, _⟩, _⟩, _⟩ := hq2
  rw [hc0] at hc2
  exact absurd hc2 (by decide)

lemma disjoint_sameFam_1_2 (k : ℕ) : Disjoint (sameFamIdx k 1) (sameFamIdx k 2) := by
  rw [Finset.disjoint_left]
  intro q hq1 hq2
  rcases q with ⟨⟨c, i⟩, ⟨c', j⟩⟩
  simp only [sameFamIdx, Finset.mem_filter, Finset.mem_product, mem_famSet_mk] at hq1 hq2
  obtain ⟨⟨⟨hc1, _⟩, _⟩, _⟩ := hq1
  obtain ⟨⟨⟨hc2, _⟩, _⟩, _⟩ := hq2
  rw [hc1] at hc2
  exact absurd hc2 (by decide)

lemma card_sameIdx (k : ℕ) :
    (sameIdx k).card = (famLen k 0).choose 2 + (famLen k 1).choose 2 + (famLen k 2).choose 2 := by
  rw [sameIdx_eq_union]
  have hd1 : Disjoint (sameFamIdx k 0) (sameFamIdx k 1) := disjoint_sameFam_0_1 k
  have hd2 : Disjoint ((sameFamIdx k 0) ∪ (sameFamIdx k 1)) (sameFamIdx k 2) := by
    rw [Finset.disjoint_union_left]
    exact ⟨disjoint_sameFam_0_2 k, disjoint_sameFam_1_2 k⟩
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  rw [card_sameFamIdx, card_sameFamIdx, card_sameFamIdx]

noncomputable def triIdx (k : ℕ) : Finset ((ℤ × ℤ) × ℤ) :=
  (((ivs k 0) ×ˢ (ivs k 1)) ×ˢ (ivs k 2)).filter
    (fun t => t.1.1 + t.1.2 + t.2 = 0 ∨ t.1.1 + t.1.2 + t.2 = -1)

lemma sum_ivs_tri_indicator (k : ℕ) (i j : ℤ) :
    (∑ l ∈ ivs k 2, (if i + j + l = 0 ∨ i + j + l = -1 then (1:ℕ) else 0)) =
      (if -(i + j) ∈ ivs k 2 then 1 else 0) + (if -(i + j) - 1 ∈ ivs k 2 then 1 else 0) := by
  have hpt : ∀ l : ℤ, (if i + j + l = 0 ∨ i + j + l = -1 then (1:ℕ) else 0) =
      (if l = -(i + j) then 1 else 0) + (if l = -(i + j) - 1 then 1 else 0) := by
    intro l
    by_cases hA : i + j + l = 0
    · have h1 : l = -(i + j) := by omega
      have hB : ¬ (i + j + l = -1) := by omega
      have h2 : l ≠ -(i + j) - 1 := by omega
      rw [if_pos (Or.inl hA), if_pos h1, if_neg h2]
    · by_cases hB : i + j + l = -1
      · have h1 : l ≠ -(i + j) := by omega
        have h2 : l = -(i + j) - 1 := by omega
        rw [if_pos (Or.inr hB), if_neg h1, if_pos h2]
      · have h1 : l ≠ -(i + j) := by omega
        have h2 : l ≠ -(i + j) - 1 := by omega
        have hAB : ¬ (i + j + l = 0 ∨ i + j + l = -1) := by tauto
        rw [if_neg hAB, if_neg h1, if_neg h2]
  rw [Finset.sum_congr rfl (fun l _ => hpt l), Finset.sum_add_distrib]
  have e1 : (∑ l ∈ ivs k 2, (if l = -(i + j) then (1:ℕ) else 0)) =
      (if -(i + j) ∈ ivs k 2 then 1 else 0) := by
    rw [Finset.sum_ite_eq']
  have e2 : (∑ l ∈ ivs k 2, (if l = -(i + j) - 1 then (1:ℕ) else 0)) =
      (if -(i + j) - 1 ∈ ivs k 2 then 1 else 0) := by
    rw [Finset.sum_ite_eq']
  rw [e1, e2]

lemma card_triIdx (k : ℕ) : (triIdx k).card = triCount k := by
  unfold triIdx triCount
  rw [Finset.card_filter]
  simp only [ivs, Finset.product_eq_sprod, Finset.sum_product]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  exact sum_ivs_tri_indicator k i j

lemma famLen_pair_identity (k : ℕ) :
    famLen k 0 * famLen k 1 + famLen k 0 * famLen k 2 + famLen k 1 * famLen k 2 +
      ((famLen k 0).choose 2 + (famLen k 1).choose 2 + (famLen k 2).choose 2) = k.choose 2 := by
  have hsum : famLen k 0 + famLen k 1 + famLen k 2 = k := by
    have h := sum_famLen k
    simpa [Fin.sum_univ_three] using h
  apply Nat.cast_injective (R := ℚ)
  push_cast
  rw [Nat.cast_choose_two (K := ℚ), Nat.cast_choose_two (K := ℚ),
    Nat.cast_choose_two (K := ℚ), Nat.cast_choose_two (K := ℚ)]
  have hq : (famLen k 0 : ℚ) + (famLen k 1 : ℚ) + (famLen k 2 : ℚ) = (k : ℚ) := by
    exact_mod_cast hsum
  nlinarith [hq]

lemma card_cross_add_same (k : ℕ) :
    (crossIdx k).card + (sameIdx k).card = k.choose 2 := by
  rw [card_crossIdx, card_sameIdx]
  have h := famLen_pair_identity k
  omega

lemma card_idx_total (k : ℕ) :
    (crossIdx k).card + (sameIdx k).card + (triIdx k).card = k.choose 2 + triCount k := by
  rw [card_cross_add_same, card_triIdx]

end GmmUniversal
