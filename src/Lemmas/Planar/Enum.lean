module

public import Lemmas.Defs
public import Lemmas.Planar.RidgeDefs
public import Lemmas.Planar.List
public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace GmmUniversal

theorem chain_enum {α : Type*} [DecidableEq α] (P : ℕ → Finset α)
    (hsub : ∀ k, P k ⊆ P (k + 1)) (hcard : ∀ k, (P k).card = k) :
    ∃ e : ℕ → α, Function.Injective e ∧ ∀ k, (Finset.range k).image e = P k := by
  classical
  have hmono : ∀ i j, i ≤ j → P i ⊆ P j := by
    intro i j hij
    induction hij with
    | refl => exact subset_rfl
    | step _ ih => exact subset_trans ih (hsub _)
  have hdiffcard : ∀ k, (P (k + 1) \ P k).card = 1 := by
    intro k
    have hsubk : P k ⊆ P (k + 1) := hsub k
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsubk, hcard, hcard]
    simp
  have hnonempty : ∀ k, (P (k + 1) \ P k).Nonempty := by
    intro k
    have h := hdiffcard k
    exact Finset.card_pos.mp (by omega)
  let e : ℕ → α := fun k => (hnonempty k).choose
  have hemem : ∀ k, e k ∈ P (k + 1) \ P k := fun k => (hnonempty k).choose_spec
  refine ⟨e, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hi1 : e i ∈ P (i + 1) := (Finset.mem_sdiff.mp (hemem i)).1
      have hmemj : e i ∈ P j := hmono (i + 1) j hlt hi1
      have hnotj : e j ∉ P j := (Finset.mem_sdiff.mp (hemem j)).2
      rw [hij] at hmemj
      exact hnotj hmemj
    · have hj1 : e j ∈ P (j + 1) := (Finset.mem_sdiff.mp (hemem j)).1
      have hmemi : e j ∈ P i := hmono (j + 1) i hgt hj1
      have hnoti : e i ∉ P i := (Finset.mem_sdiff.mp (hemem i)).2
      rw [← hij] at hmemi
      exact hnoti hmemi
  · intro k
    induction k with
    | zero =>
      have h := hcard 0
      simp only [Finset.range_zero, Finset.image_empty]
      exact (Finset.card_eq_zero.mp h).symm
    | succ k ih =>
      rw [Finset.range_add_one, Finset.image_insert, ih]
      have hek : e k ∈ P (k + 1) := (Finset.mem_sdiff.mp (hemem k)).1
      have hcard1 : (P (k + 1) \ P k).card = 1 := hdiffcard k
      apply Finset.Subset.antisymm
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxP
        · exact hek
        · exact hsub k hxP
      · intro x hx
        by_cases hxP : x ∈ P k
        · exact Finset.mem_insert.mpr (Or.inr hxP)
        · have hxdiff : x ∈ P (k + 1) \ P k := Finset.mem_sdiff.mpr ⟨hx, hxP⟩
          have hle1 : ∀ a ∈ P (k + 1) \ P k, ∀ b ∈ P (k + 1) \ P k, a = b :=
            Finset.card_le_one.mp (le_of_eq hcard1)
          have hxeq : x = e k := hle1 x hxdiff (e k) (hemem k)
          exact Finset.mem_insert.mpr (Or.inl hxeq)

theorem pref_enum :
    ∃ e : ℕ → Fin 3 × ℤ, Function.Injective e ∧ ∀ k, (Finset.range k).image e = pref k := by
  obtain ⟨hcard, _, _, _, _, hsub, _, _, _, _⟩ := planar_list_counts
  exact chain_enum pref hsub hcard

theorem sum_range_image_eq {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (e : ℕ → α) (hinj : Function.Injective e) (F : α → β) (k : ℕ) (P : Finset α)
    (hP : (Finset.range k).image e = P) :
    ∑ i ∈ Finset.range k, F (e i) = ∑ p ∈ P, F p := by
  rw [← hP]
  exact (Finset.sum_image (fun i _ j _ h => hinj h)).symm

end GmmUniversal
