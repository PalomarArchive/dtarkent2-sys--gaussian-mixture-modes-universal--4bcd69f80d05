module

public import Lemmas.Planar.CoreModes
public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace GmmUniversal

lemma card_pair_finset {α : Type*} [DecidableEq α] {a b : α} (h : a ≠ b) :
    ({a, b} : Finset α).card = 2 := by
  simp [h]

lemma card_tri_finset {α : Type*} [DecidableEq α] {a b c : α}
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    ({a, b, c} : Finset α).card = 3 := by
  simp [h1, h2, h3]

lemma card_cross_labels (k : ℕ) (q : CrossPair k) :
    ({q.val.1, q.val.2} : Finset (Fin 3 × ℤ)).card = 2 := by
  apply card_pair_finset
  intro h
  have hlt := ((mem_crossIdx_iff k q.val).mp q.property).2.2
  have hf : q.val.1.1 = q.val.2.1 := congrArg (fun p : Fin 3 × ℤ => p.1) h
  omega

lemma card_same_labels (k : ℕ) (q : SamePair k) :
    ({q.val.1, q.val.2} : Finset (Fin 3 × ℤ)).card = 2 := by
  apply card_pair_finset
  intro h
  have hlt := ((mem_sameIdx_iff k q.val).mp q.property).2.2.2
  have hf : q.val.1.2 = q.val.2.2 := congrArg (fun p : Fin 3 × ℤ => p.2) h
  omega

lemma card_tri_labels (k : ℕ) (t : TriIdx k) :
    ({(0, t.val.1.1), (1, t.val.1.2), (2, t.val.2)} : Finset (Fin 3 × ℤ)).card = 3 := by
  apply card_tri_finset
  · intro h
    have hf : (0 : Fin 3) = 1 := congrArg (fun p : Fin 3 × ℤ => p.1) h
    omega
  · intro h
    have hf : (0 : Fin 3) = 2 := congrArg (fun p : Fin 3 × ℤ => p.1) h
    omega
  · intro h
    have hf : (1 : Fin 3) = 2 := congrArg (fun p : Fin 3 × ℤ => p.1) h
    omega

lemma final_injective (K : ℕ) (δ : ℝ) (k : ℕ) (P : FinalIdx k → Vec 2)
    (hcross : ∀ q : CrossPair k,
      modeSig K δ k (P (Sum.inl (Sum.inl q))) = {q.val.1, q.val.2})
    (hsame : ∀ q : SamePair k,
      modeSig K δ k (P (Sum.inl (Sum.inr q))) = {q.val.1, q.val.2})
    (htri : ∀ t : TriIdx k,
      modeSig K δ k (P (Sum.inr t)) = {(0, t.val.1.1), (1, t.val.1.2), (2, t.val.2)}) :
    Function.Injective P := by
  classical
  intro x y hxy
  have hsig : modeSig K δ k (P x) = modeSig K δ k (P y) := by rw [hxy]
  rcases x with (qx | sx) | tx <;> rcases y with (qy | sy) | ty
  · simp only [Sum.inl.injEq, Sum.inr.injEq]
    have hsx := hcross qx
    have hsy := hcross qy
    rw [hsx, hsy] at hsig
    have hmem1 : qx.val.1 ∈ ({qy.val.1, qy.val.2} : Finset (Fin 3 × ℤ)) := by
      rw [← hsig]; simp
    have hmem2 : qx.val.2 ∈ ({qy.val.1, qy.val.2} : Finset (Fin 3 × ℤ)) := by
      rw [← hsig]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    have hxlt := ((mem_crossIdx_iff k qx.val).mp qx.property).2.2
    have hylt := ((mem_crossIdx_iff k qy.val).mp qy.property).2.2
    have hval : qx.val = qy.val := by
      rcases hmem1 with h11 | h12
      · rcases hmem2 with h21 | h22
        · exfalso
          have e1f := congrArg (fun p : Fin 3 × ℤ => p.1) h11
          have e2f := congrArg (fun p : Fin 3 × ℤ => p.1) h21
          omega
        · exact Prod.ext h11 h22
      · rcases hmem2 with h21 | h22
        · exfalso
          have e1f := congrArg (fun p : Fin 3 × ℤ => p.1) h12
          have e2f := congrArg (fun p : Fin 3 × ℤ => p.1) h21
          omega
        · exfalso
          have e1f := congrArg (fun p : Fin 3 × ℤ => p.1) h12
          have e2f := congrArg (fun p : Fin 3 × ℤ => p.1) h22
          omega
    exact Subtype.ext hval
  · exfalso
    have hsx := hcross qx
    have hsy := hsame sy
    rw [hsx, hsy] at hsig
    have hmem1 : qx.val.1 ∈ ({sy.val.1, sy.val.2} : Finset (Fin 3 × ℤ)) := by
      rw [← hsig]; simp
    have hmem2 : qx.val.2 ∈ ({sy.val.1, sy.val.2} : Finset (Fin 3 × ℤ)) := by
      rw [← hsig]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    have hxlt := ((mem_crossIdx_iff k qx.val).mp qx.property).2.2
    have hseq := ((mem_sameIdx_iff k sy.val).mp sy.property).2.2.1
    have h1 : qx.val.1.1 = sy.val.1.1 := by
      rcases hmem1 with h | h
      · exact congrArg (fun p : Fin 3 × ℤ => p.1) h
      · rw [h]; exact hseq.symm
    have h2 : qx.val.2.1 = sy.val.1.1 := by
      rcases hmem2 with h | h
      · exact congrArg (fun p : Fin 3 × ℤ => p.1) h
      · rw [h]; exact hseq.symm
    omega
  · exfalso
    have hsx := hcross qx
    have hsy := htri ty
    rw [hsx, hsy] at hsig
    have hcard := congrArg Finset.card hsig
    rw [card_cross_labels k qx, card_tri_labels k ty] at hcard
    omega
  · exfalso
    have hsx := hsame sx
    have hsy := hcross qy
    rw [hsx, hsy] at hsig
    have hmem1 : sx.val.1 ∈ ({qy.val.1, qy.val.2} : Finset (Fin 3 × ℤ)) := by
      rw [← hsig]; simp
    have hmem2 : sx.val.2 ∈ ({qy.val.1, qy.val.2} : Finset (Fin 3 × ℤ)) := by
      rw [← hsig]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    have hxlt := ((mem_sameIdx_iff k sx.val).mp sx.property).2.2.2
    have hxfam := ((mem_sameIdx_iff k sx.val).mp sx.property).2.2.1
    have hylt := ((mem_crossIdx_iff k qy.val).mp qy.property).2.2
    rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
    · have e1f := congrArg (fun p : Fin 3 × ℤ => p.1) h1
      have e1s := congrArg (fun p : Fin 3 × ℤ => p.2) h1
      have e2f := congrArg (fun p : Fin 3 × ℤ => p.1) h2
      have e2s := congrArg (fun p : Fin 3 × ℤ => p.2) h2
      omega
    · have e1f := congrArg (fun p : Fin 3 × ℤ => p.1) h1
      have e2f := congrArg (fun p : Fin 3 × ℤ => p.1) h2
      omega
    · have e1f := congrArg (fun p : Fin 3 × ℤ => p.1) h1
      have e2f := congrArg (fun p : Fin 3 × ℤ => p.1) h2
      omega
    · have e1f := congrArg (fun p : Fin 3 × ℤ => p.1) h1
      have e1s := congrArg (fun p : Fin 3 × ℤ => p.2) h1
      have e2f := congrArg (fun p : Fin 3 × ℤ => p.1) h2
      have e2s := congrArg (fun p : Fin 3 × ℤ => p.2) h2
      omega
  · simp only [Sum.inl.injEq, Sum.inr.injEq]
    have hsx := hsame sx
    have hsy := hsame sy
    rw [hsx, hsy] at hsig
    have hmem1 : sx.val.1 ∈ ({sy.val.1, sy.val.2} : Finset (Fin 3 × ℤ)) := by
      rw [← hsig]; simp
    have hmem2 : sx.val.2 ∈ ({sy.val.1, sy.val.2} : Finset (Fin 3 × ℤ)) := by
      rw [← hsig]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    have hxlt := ((mem_sameIdx_iff k sx.val).mp sx.property).2.2.2
    have hylt := ((mem_sameIdx_iff k sy.val).mp sy.property).2.2.2
    have hval : sx.val = sy.val := by
      rcases hmem1 with h11 | h12
      · rcases hmem2 with h21 | h22
        · exfalso
          have e1 := congrArg (fun p : Fin 3 × ℤ => p.2) h11
          have e2 := congrArg (fun p : Fin 3 × ℤ => p.2) h21
          omega
        · exact Prod.ext h11 h22
      · rcases hmem2 with h21 | h22
        · exfalso
          have e1 := congrArg (fun p : Fin 3 × ℤ => p.2) h12
          have e2 := congrArg (fun p : Fin 3 × ℤ => p.2) h21
          omega
        · exfalso
          have e1 := congrArg (fun p : Fin 3 × ℤ => p.2) h12
          have e2 := congrArg (fun p : Fin 3 × ℤ => p.2) h22
          omega
    exact Subtype.ext hval
  · exfalso
    have hsx := hsame sx
    have hsy := htri ty
    rw [hsx, hsy] at hsig
    have hcard := congrArg Finset.card hsig
    rw [card_same_labels k sx, card_tri_labels k ty] at hcard
    omega
  · exfalso
    have hsx := htri tx
    have hsy := hcross qy
    rw [hsx, hsy] at hsig
    have hcard := congrArg Finset.card hsig
    rw [card_tri_labels k tx, card_cross_labels k qy] at hcard
    omega
  · exfalso
    have hsx := htri tx
    have hsy := hsame sy
    rw [hsx, hsy] at hsig
    have hcard := congrArg Finset.card hsig
    rw [card_tri_labels k tx, card_same_labels k sy] at hcard
    omega
  · simp only [Sum.inr.injEq]
    rcases tx with ⟨⟨⟨i, j⟩, l⟩, htx⟩
    rcases ty with ⟨⟨⟨i', j'⟩, l'⟩, hty⟩
    have hsx : modeSig K δ k (P (Sum.inr ⟨((i, j), l), htx⟩)) =
        ({(0, i), (1, j), (2, l)} : Finset (Fin 3 × ℤ)) := by
      simpa using htri (⟨((i, j), l), htx⟩ : TriIdx k)
    have hsy : modeSig K δ k (P (Sum.inr ⟨((i', j'), l'), hty⟩)) =
        ({(0, i'), (1, j'), (2, l')} : Finset (Fin 3 × ℤ)) := by
      simpa using htri (⟨((i', j'), l'), hty⟩ : TriIdx k)
    rw [hsx, hsy] at hsig
    have hi_eq : i = i' := by
      have hm : (0, i) ∈ ({(0, i'), (1, j'), (2, l')} : Finset (Fin 3 × ℤ)) := by
        rw [← hsig]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨h0, hi⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
      · exact hi
      · omega
      · omega
    have hj_eq : j = j' := by
      have hm : (1, j) ∈ ({(0, i'), (1, j'), (2, l')} : Finset (Fin 3 × ℤ)) := by
        rw [← hsig]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨h1, _⟩ | ⟨h1, hj⟩ | ⟨h1, _⟩
      · omega
      · exact hj
      · omega
    have hl_eq : l = l' := by
      have hm : (2, l) ∈ ({(0, i'), (1, j'), (2, l')} : Finset (Fin 3 × ℤ)) := by
        rw [← hsig]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨h2, _⟩ | ⟨h2, _⟩ | ⟨h2, hl⟩
      · omega
      · omega
      · exact hl
    apply Subtype.ext
    simp only [Prod.mk.injEq]
    exact ⟨⟨hi_eq, hj_eq⟩, hl_eq⟩

end GmmUniversal
