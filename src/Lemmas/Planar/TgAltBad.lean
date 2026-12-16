module

public import Lemmas.Planar.TgAltGood
public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3000000
open Filter
open scoped Topology

namespace GmmUniversal

def badDeltaSet (K : ℕ) : Set ℝ :=
  {δ | ∃ p ∈ pref K, ∃ q ∈ pref K, p ≠ q ∧ detTg K δ p q = 0}

lemma goodDelta_iff_not_bad (K : ℕ) (δ : ℝ) :
    goodDelta K δ ↔ δ ∉ badDeltaSet K := by
  constructor
  · intro hgood hbad
    rcases hbad with ⟨p, hp, q, hq, hpq, hzero⟩
    exact hgood p hp q hq hpq hzero
  · intro hnot p hp q hq hpq hzero
    exact hnot ⟨p, hp, q, hq, hpq, hzero⟩

lemma detTg_zero_iff_poly (K : ℕ) {p q : Fin 3 × ℤ}
    (hp : p ∈ pref K) (hq : q ∈ pref K) (hpq : p ≠ q) (δ : ℝ) :
    detTg K δ p q = 0 ↔ (tgBadPoly K p q).IsRoot δ := by
  unfold Polynomial.IsRoot
  rw [tgBadPoly_eval]
  have hD : tgD K δ p.1 p.2 * tgD K δ q.1 q.2 ≠ 0 :=
    mul_ne_zero (tgD_ne K δ p.1 p.2) (tgD_ne K δ q.1 q.2)
  have hmul := detTg_mul_D_eq K δ p q
  constructor
  · intro hzero
    have := hmul
    rw [hzero, zero_mul] at this
    exact this.symm
  · intro hpzero
    have := hmul
    rw [hpzero] at this
    exact (mul_eq_zero.mp this).resolve_right hD

noncomputable def badPairs (K : ℕ) : Finset ((Fin 3 × ℤ) × (Fin 3 × ℤ)) :=
  ((pref K).product (pref K)).filter (fun pair => pair.1 ≠ pair.2)

lemma finite_badDeltaSet {K : ℕ} (hK : 1 ≤ K) : (badDeltaSet K).Finite := by
  classical
  have hEach : ∀ pair ∈ badPairs K,
      Set.Finite {δ : ℝ | (tgBadPoly K pair.1 pair.2).IsRoot δ} := by
    intro pair hpair
    have hmem := Finset.mem_filter.mp hpair
    have hprod := Finset.mem_product.mp hmem.1
    exact Polynomial.finite_setOfPred_isRoot (tgBadPoly_ne hK hprod.1 hprod.2 hmem.2)
  have hUnion_all : ∀ (P : Finset ((Fin 3 × ℤ) × (Fin 3 × ℤ))),
      (∀ pair ∈ P, Set.Finite {δ : ℝ | (tgBadPoly K pair.1 pair.2).IsRoot δ}) →
      (⋃ pair ∈ P, {δ : ℝ | (tgBadPoly K pair.1 pair.2).IsRoot δ}).Finite := by
    intro P
    induction P using Finset.induction_on with
    | empty => intro h; simp
    | insert a s ha ih =>
        intro hsub
        rw [Finset.set_biUnion_insert]
        exact (hsub a (Finset.mem_insert_self a s)).union
          (ih (fun pair hpair => hsub pair (Finset.mem_insert_of_mem hpair)))
  have hUnion := hUnion_all (badPairs K) hEach
  refine hUnion.subset ?_
  intro δ hbad
  rcases hbad with ⟨p, hp, q, hq, hpq, hzero⟩
  have hpair_mem : (p, q) ∈ badPairs K :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩
  have hroot : (tgBadPoly K p q).IsRoot δ :=
    (detTg_zero_iff_poly K hp hq hpq δ).mp hzero
  simp only [Set.mem_iUnion]
  exact ⟨(p, q), hpair_mem, hroot⟩

lemma exists_good_delta_near {K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ' : ℝ, 0 < δ' ∧ |δ' - δ| < ε ∧ goodDelta K δ' := by
  classical
  obtain ⟨B, hB⟩ := (finite_badDeltaSet (K := K) hK).exists_finset_coe
  have hBmem : ∀ x : ℝ, x ∈ B ↔ x ∈ badDeltaSet K := by
    intro x
    have hx := congrArg (fun S : Set ℝ => x ∈ S) hB
    simpa using hx
  let M : ℕ := B.card
  let c : ℝ := ε / (2 * ((M : ℝ) + 1))
  let t : ℕ → ℝ := fun k => c * ((k : ℝ) + 1)
  have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hcpos : 0 < c := by dsimp [c]; positivity
  have htpos : ∀ k : ℕ, 0 < t k := by
    intro k
    dsimp [t]
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact mul_pos hcpos hk
  have ht_inj : Function.Injective t := by
    intro a b hab
    dsimp [t] at hab
    have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have hb1 : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    have heq : (a : ℝ) + 1 = (b : ℝ) + 1 := mul_left_cancel₀ (ne_of_gt hcpos) hab
    have hab' : (a : ℝ) = (b : ℝ) := by linarith
    exact_mod_cast hab'
  have ht_le : ∀ k ∈ Finset.range (M + 1), t k < ε := by
    intro k hk
    have hk_le : k + 1 ≤ M + 1 := by
      have := Finset.mem_range.mp hk
      omega
    have hkR : (k : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast hk_le
    dsimp [t, c]
    have hden : 0 < 2 * ((M : ℝ) + 1) := by positivity
    calc
      ε / (2 * ((M : ℝ) + 1)) * ((k : ℝ) + 1)
          ≤ ε / (2 * ((M : ℝ) + 1)) * ((M : ℝ) + 1) := by gcongr
      _ = ε / 2 := by field_simp [ne_of_gt hMpos]
      _ < ε := by linarith
  let vals : Finset ℝ := (Finset.range (M + 1)).image (fun k => δ + t k)
  have hvals_card : vals.card = M + 1 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact ht_inj (by linarith)
  have hnotsub : ¬ vals ⊆ B := by
    intro hsub
    have hcard := Finset.card_le_card hsub
    rw [hvals_card] at hcard
    have : M + 1 ≤ M := by simpa [M] using hcard
    omega
  have hexnot : ∃ k ∈ Finset.range (M + 1), δ + t k ∉ B := by
    by_contra hall
    apply hnotsub
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    by_contra hxB
    exact hall ⟨k, hk, hxB⟩
  obtain ⟨k, hk, hmem⟩ := hexnot
  refine ⟨δ + t k, ?_, ?_, ?_⟩
  · have := htpos k
    linarith
  · have hlt := ht_le k hk
    have hpos := htpos k
    rw [abs_of_pos (by linarith : 0 < δ + t k - δ)]
    linarith
  · apply (goodDelta_iff_not_bad K (δ + t k)).mpr
    intro hbad
    exact hmem ((hBmem (δ + t k)).mpr hbad)

end GmmUniversal
