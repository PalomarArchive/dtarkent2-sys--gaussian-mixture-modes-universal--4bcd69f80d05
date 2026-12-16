module

public import Lemmas.Planar.TgAltMode
public import Lemmas.Planar.Enum
public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3000000
open Filter
open scoped Topology

namespace GmmUniversal

noncomputable def detTg (K : ℕ) (δ : ℝ) (p q : Fin 3 × ℤ) : ℝ :=
  tgN K δ p.1 p.2 0 * tgN K δ q.1 q.2 1 -
    tgN K δ q.1 q.2 0 * tgN K δ p.1 p.2 1

def goodDelta (K : ℕ) (δ : ℝ) : Prop :=
  ∀ p ∈ pref K, ∀ q ∈ pref K, p ≠ q → detTg K δ p q ≠ 0

lemma pref_mono {k K : ℕ} (h : k ≤ K) : pref k ⊆ pref K := by
  induction K, h using Nat.le_induction with
  | base => exact subset_rfl
  | succ K hk ih => exact subset_trans ih (pref_subset K)

lemma sum_fin_eq_sum_range {α : Type*} [AddCommMonoid α] (k : ℕ) (f : ℕ → α) :
    (∑ i : Fin k, f i.1) = ∑ i ∈ Finset.range k, f i := by
  symm
  refine Finset.sum_bij (fun i hi => (⟨i, Finset.mem_range.mp hi⟩ : Fin k))
    (fun i hi => Finset.mem_univ _) ?_ ?_ ?_
  · intro i hi j hj h
    exact Fin.mk.inj h
  · intro j hj
    exact ⟨j.1, Finset.mem_range.mpr j.2, Fin.ext rfl⟩
  · intro i hi
    rfl

noncomputable def enumSlab (K : ℕ) (δ : ℝ) (e : ℕ → Fin 3 × ℤ) (k : ℕ)
    (i : Fin k) : TgAltSlab.Slab2D :=
  tgSlab K δ (e i.1).1 (e i.1).2

lemma rawSum_enumSlab_eq (K : ℕ) (δ : ℝ) (e : ℕ → Fin 3 × ℤ)
    (he_inj : Function.Injective e) (he_img : ∀ k, (Finset.range k).image e = pref k)
    (k : ℕ) (σ : ℝ) (hσ : σ ≠ 0) (x : Vec 2) :
    TgAltSlab.rawSum (enumSlab K δ e k) σ (ptOf x) = tgSumU K δ k (1 / σ) x := by
  unfold TgAltSlab.rawSum tgSumU
  have hterm : ∀ i : Fin k,
      Real.exp (-(TgAltSlab.quadLifted (enumSlab K δ e k i) σ (ptOf x))) =
        tgPhi K δ (e i.1).1 (e i.1).2 (1 / σ) x := by
    intro i
    have h := tgPhi_eq_exp_quad K δ (e i.1).1 (e i.1).2 (1 / σ) (by simpa using hσ) x
    have hσinv : (1 : ℝ) / (1 / σ) = σ := by field_simp [hσ]
    rw [hσinv] at h
    exact h.symm
  simp_rw [hterm]
  have hsum := sum_fin_eq_sum_range k
    (fun i => tgPhi K δ (e i).1 (e i).2 (1 / σ) x)
  rw [hsum]
  exact sum_range_image_eq e he_inj
    (fun p : Fin 3 × ℤ => tgPhi K δ p.1 p.2 (1 / σ) x) k (pref k) (he_img k)

noncomputable def tgPairVals (K : ℕ) (δ : ℝ) : Finset ℝ :=
  (((pref K).product (pref K)).filter (fun p : (Fin 3 × ℤ) × (Fin 3 × ℤ) => p.1 ≠ p.2)).image
    (fun p => |detTg K δ p.1 p.2|)

lemma tgPairVals_nonempty {K : ℕ} (hK : ¬ K ≤ 1) (δ : ℝ) : (tgPairVals K δ).Nonempty := by
  have hK2 : 1 < K := by omega
  have hcard : 1 < (pref K).card := by rw [card_pref]; exact hK2
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hcard
  refine ⟨|detTg K δ p q|, Finset.mem_image.mpr ⟨(p, q), ?_, rfl⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩

noncomputable def tgSmin (K : ℕ) (δ : ℝ) : ℝ :=
  if h : K ≤ 1 then 1 else (tgPairVals K δ).min' (tgPairVals_nonempty h δ)

lemma tgSmin_pos {K : ℕ} {δ : ℝ} (hgood : goodDelta K δ) : 0 < tgSmin K δ := by
  classical
  unfold tgSmin
  by_cases hK : K ≤ 1
  · simp only [hK, ↓reduceDIte]; norm_num
  · simp only [hK, ↓reduceDIte]
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨⟨p, q⟩, hpqmem, rfl⟩
    obtain ⟨hprod, hne⟩ := Finset.mem_filter.mp hpqmem
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hprod
    exact abs_pos.mpr (hgood p hp q hq hne)

lemma tgSmin_le {K : ℕ} {δ : ℝ} (hgood : goodDelta K δ)
    {p q : Fin 3 × ℤ} (hp : p ∈ pref K) (hq : q ∈ pref K) (hpq : p ≠ q) :
    tgSmin K δ ≤ |detTg K δ p q| := by
  classical
  have hKnot : ¬ K ≤ 1 := by
    intro hK
    have hcard : (pref K).card ≤ 1 := by rw [card_pref]; exact hK
    exact hpq (Finset.card_le_one.mp hcard p hp q hq)
  unfold tgSmin
  simp only [hKnot, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(p, q),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩, rfl⟩)

noncomputable def tgDmax (K : ℕ) (δ : ℝ) : ℝ :=
  1 + ∑ p ∈ pref K, |tgOff K δ p.1 p.2|

lemma tgDmax_pos (K : ℕ) (δ : ℝ) : 0 < tgDmax K δ := by
  have hsum : 0 ≤ ∑ p ∈ pref K, |tgOff K δ p.1 p.2| :=
    Finset.sum_nonneg (fun p _ => abs_nonneg _)
  unfold tgDmax
  linarith

lemma tgDmax_le (K : ℕ) (δ : ℝ) {p : Fin 3 × ℤ} (hp : p ∈ pref K) :
    |tgOff K δ p.1 p.2| ≤ tgDmax K δ := by
  have hsingle := Finset.single_le_sum
    (f := fun q : Fin 3 × ℤ => |tgOff K δ q.1 q.2|)
    (fun q _ => abs_nonneg _) hp
  unfold tgDmax
  linarith

lemma enumSlab_hsin {K k : ℕ} {δ : ℝ} (e : ℕ → Fin 3 × ℤ)
    (he_inj : Function.Injective e) (he_img : ∀ k, (Finset.range k).image e = pref k)
    (hkK : k ≤ K) (hgood : goodDelta K δ) (i0 : Fin k) :
    ∀ j : Fin k, j ≠ i0 →
      tgSmin K δ ≤ |Real.sin ((enumSlab K δ e k j).angle - (enumSlab K δ e k i0).angle)| := by
  intro j hji
  have hemem : ∀ i : Fin k, e i.1 ∈ pref k := by
    intro i
    rw [← he_img k]
    exact Finset.mem_image.mpr ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩
  have hp : e i0.1 ∈ pref K := pref_mono hkK (hemem i0)
  have hq : e j.1 ∈ pref K := pref_mono hkK (hemem j)
  have hpq : e i0.1 ≠ e j.1 := by
    intro heq
    apply hji
    exact Fin.ext (he_inj heq).symm
  have hdet := tgSmin_le hgood hp hq hpq
  have hsin : Real.sin ((enumSlab K δ e k j).angle - (enumSlab K δ e k i0).angle) =
      detTg K δ (e i0.1) (e j.1) := by
    unfold enumSlab tgSlab detTg
    exact tgSlab_angle_sin_diff K δ (e i0.1).1 (e j.1).1 (e i0.1).2 (e j.1).2
  rw [hsin]
  exact hdet

lemma tgSumU_outer_mode_one {K k : ℕ} {δ : ℝ} (e : ℕ → Fin 3 × ℤ)
    (he_inj : Function.Injective e) (he_img : ∀ k, (Finset.range k).image e = pref k)
    (hk1 : 1 ≤ k) (hkK : k ≤ K) (hgood : goodDelta K δ) (i0 : Fin k)
    {σ : ℝ} (hσ1 : 1 ≤ σ)
    (hCoff : 2 * tgDmax K δ + 1 ≤ tgSmin K δ * σ / 2)
    (hB1 : 384 * (k : ℝ) / (tgSmin K δ ^ 2 / 16) ^ 3 < σ)
    (hB2 : 768 * (k : ℝ) / (tgSmin K δ ^ 2 / 8) ^ 3 < σ) :
    ∃ p : Vec 2,
      IsNondegMode (tgSumU K δ k (1 / σ)) p ∧
      TgAltSlab.distSq (ptOf p) (TgAltSlab.liftedMean (enumSlab K δ e k i0) σ) <
        (1 / 2 : ℝ) ^ 2 := by
  classical
  have hs_pos : 0 < tgSmin K δ := tgSmin_pos hgood
  have hd_le : ∀ i : Fin k, |(enumSlab K δ e k i).offset| ≤ tgDmax K δ := by
    intro i
    have hemem : e i.1 ∈ pref k := by
      rw [← he_img k]
      exact Finset.mem_image.mpr ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩
    have hp : e i.1 ∈ pref K := pref_mono hkK hemem
    simpa [enumSlab, tgSlab] using tgDmax_le K δ hp
  have hsin := enumSlab_hsin (K := K) (k := k) (δ := δ) e he_inj he_img hkK hgood i0
  obtain ⟨p, hmode, hdisk⟩ := outer_rawSum_nondegmode (enumSlab K δ e k) i0
    hσ1 hs_pos hsin hd_le hCoff hB1 hB2
  have hσne : σ ≠ 0 := by linarith
  have hfun : (fun x : Vec 2 => TgAltSlab.rawSum (enumSlab K δ e k) σ (ptOf x)) =
      tgSumU K δ k (1 / σ) := by
    funext x
    exact rawSum_enumSlab_eq K δ e he_inj he_img k σ hσne x
  refine ⟨p, ?_, hdisk⟩
  simpa [hfun] using hmode

end GmmUniversal
