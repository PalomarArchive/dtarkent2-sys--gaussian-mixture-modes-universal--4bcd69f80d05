module

public import Lemmas.Planar.RidgeDefs

@[expose] public section

set_option autoImplicit false

namespace GmmUniversal

lemma six_r0 (q : ℕ) (hq : 1 ≤ q) (s : Fin 3 → ℤ × ℤ) :
    ivStep (6*q+5) (ivStep (6*q+4) (ivStep (6*q+3) (ivStep (6*q+2) (ivStep (6*q+1) (ivStep (6*q) s)))))
      = fun c => ((s c).1 - 1, (s c).2 + 1) := by
  have hmod3 : ∀ t : ℕ, (6*q + t) % 3 = t % 3 := by intro t; omega
  have hpar : ∀ t : ℕ, (6*q + t) % 2 = t % 2 := by intro t; omega
  have hne1 : ∀ t : ℕ, 6*q + t ≠ 1 := by intro t; omega
  have hq0 : q ≠ 0 := by omega
  have h30 : (6*q) % 3 = 0 := by omega
  have h20 : (6*q) % 2 = 0 := by omega
  funext c
  fin_cases c <;>
    simp [ivStep, Function.update, hq0, h30, h20, hmod3, hpar, hne1]

lemma six_r1 (q : ℕ) (hq : 1 ≤ q) (s : Fin 3 → ℤ × ℤ) :
    ivStep (6*q+6) (ivStep (6*q+5) (ivStep (6*q+4) (ivStep (6*q+3) (ivStep (6*q+2) (ivStep (6*q+1) s)))))
      = fun c => ((s c).1 - 1, (s c).2 + 1) := by
  have hmod3 : ∀ t : ℕ, (6*q + t) % 3 = t % 3 := by intro t; omega
  have hpar : ∀ t : ℕ, (6*q + t) % 2 = t % 2 := by intro t; omega
  have hne1 : ∀ t : ℕ, 6*q + t ≠ 1 := by intro t; omega
  have hq0 : q ≠ 0 := by omega
  funext c
  fin_cases c <;>
    simp [ivStep, Function.update, hq0, hmod3, hpar, hne1]

lemma six_r2 (q : ℕ) (s : Fin 3 → ℤ × ℤ) :
    ivStep (6*q+7) (ivStep (6*q+6) (ivStep (6*q+5) (ivStep (6*q+4) (ivStep (6*q+3) (ivStep (6*q+2) s)))))
      = fun c => ((s c).1 - 1, (s c).2 + 1) := by
  have hmod3 : ∀ t : ℕ, (6*q + t) % 3 = t % 3 := by intro t; omega
  have hpar : ∀ t : ℕ, (6*q + t) % 2 = t % 2 := by intro t; omega
  have hne2 : 6*q+2 ≠ 1 := by omega
  have hne3 : 6*q+3 ≠ 1 := by omega
  have hne4 : 6*q+4 ≠ 1 := by omega
  have hne5 : 6*q+5 ≠ 1 := by omega
  have hne6 : 6*q+6 ≠ 1 := by omega
  have hne7 : 6*q+7 ≠ 1 := by omega
  funext c
  fin_cases c <;>
    simp [ivStep, Function.update, hmod3, hpar, hne2, hne3, hne4, hne5, hne6, hne7]

lemma six_r3 (q : ℕ) (s : Fin 3 → ℤ × ℤ) :
    ivStep (6*q+8) (ivStep (6*q+7) (ivStep (6*q+6) (ivStep (6*q+5) (ivStep (6*q+4) (ivStep (6*q+3) s)))))
      = fun c => ((s c).1 - 1, (s c).2 + 1) := by
  have hmod3 : ∀ t : ℕ, (6*q + t) % 3 = t % 3 := by intro t; omega
  have hpar : ∀ t : ℕ, (6*q + t) % 2 = t % 2 := by intro t; omega
  have hne3 : 6*q+3 ≠ 1 := by omega
  have hne4 : 6*q+4 ≠ 1 := by omega
  have hne5 : 6*q+5 ≠ 1 := by omega
  have hne6 : 6*q+6 ≠ 1 := by omega
  have hne7 : 6*q+7 ≠ 1 := by omega
  have hne8 : 6*q+8 ≠ 1 := by omega
  funext c
  fin_cases c <;>
    simp [ivStep, Function.update, hmod3, hpar, hne3, hne4, hne5, hne6, hne7, hne8]

lemma six_r4 (q : ℕ) (s : Fin 3 → ℤ × ℤ) :
    ivStep (6*q+9) (ivStep (6*q+8) (ivStep (6*q+7) (ivStep (6*q+6) (ivStep (6*q+5) (ivStep (6*q+4) s)))))
      = fun c => ((s c).1 - 1, (s c).2 + 1) := by
  have hmod3 : ∀ t : ℕ, (6*q + t) % 3 = t % 3 := by intro t; omega
  have hpar : ∀ t : ℕ, (6*q + t) % 2 = t % 2 := by intro t; omega
  have hne4 : 6*q+4 ≠ 1 := by omega
  have hne5 : 6*q+5 ≠ 1 := by omega
  have hne6 : 6*q+6 ≠ 1 := by omega
  have hne7 : 6*q+7 ≠ 1 := by omega
  have hne8 : 6*q+8 ≠ 1 := by omega
  have hne9 : 6*q+9 ≠ 1 := by omega
  funext c
  fin_cases c <;>
    simp [ivStep, Function.update, hmod3, hpar, hne4, hne5, hne6, hne7, hne8, hne9]

lemma six_r5 (q : ℕ) (s : Fin 3 → ℤ × ℤ) :
    ivStep (6*q+10) (ivStep (6*q+9) (ivStep (6*q+8) (ivStep (6*q+7) (ivStep (6*q+6) (ivStep (6*q+5) s)))))
      = fun c => ((s c).1 - 1, (s c).2 + 1) := by
  have hmod3 : ∀ t : ℕ, (6*q + t) % 3 = t % 3 := by intro t; omega
  have hpar : ∀ t : ℕ, (6*q + t) % 2 = t % 2 := by intro t; omega
  have hne5 : 6*q+5 ≠ 1 := by omega
  have hne6 : 6*q+6 ≠ 1 := by omega
  have hne7 : 6*q+7 ≠ 1 := by omega
  have hne8 : 6*q+8 ≠ 1 := by omega
  have hne9 : 6*q+9 ≠ 1 := by omega
  have hne10 : 6*q+10 ≠ 1 := by omega
  funext c
  fin_cases c <;>
    simp [ivStep, Function.update, hmod3, hpar, hne5, hne6, hne7, hne8, hne9, hne10]

lemma iv_unfold6 (k : ℕ) :
    iv (k + 6) = ivStep (k + 5) (ivStep (k + 4) (ivStep (k + 3) (ivStep (k + 2) (ivStep (k + 1) (ivStep k (iv k)))))) := by
  simp only [iv]

lemma iv_add_six (k : ℕ) (hk : 2 ≤ k) :
    iv (k + 6) = fun c => ((iv k c).1 - 1, (iv k c).2 + 1) := by
  rw [iv_unfold6]
  let q := k / 6
  let r := k % 6
  have hk' : k = 6 * q + r := by
    dsimp [q, r]
    exact (Nat.div_add_mod k 6).symm
  have hr : r < 6 := by
    dsimp [r]; exact Nat.mod_lt k (by norm_num)
  have hk2 : 2 ≤ 6 * q + r := by omega
  rw [hk']
  interval_cases r
  · have hq : 1 ≤ q := by omega
    simpa using six_r0 q hq (iv (6*q))
  · have hq : 1 ≤ q := by omega
    simpa using six_r1 q hq (iv (6*q+1))
  · simpa using six_r2 q (iv (6*q+2))
  · simpa using six_r3 q (iv (6*q+3))
  · simpa using six_r4 q (iv (6*q+4))
  · simpa using six_r5 q (iv (6*q+5))

lemma iv_c2 (q : ℕ) :
    iv (6*q+2) = ![((-(q:ℤ), (q:ℤ))), (-(q:ℤ), (q:ℤ)), (-(q:ℤ), (q:ℤ)-1)] := by
  induction q with
  | zero =>
    funext c; fin_cases c <;> simp [iv, ivStep, Function.update]
  | succ q ih =>
    have hstep : iv (6*(q+1)+2) = iv ((6*q+2)+6) := by congr 1; all_goals omega
    rw [hstep, iv_add_six (6*q+2) (by omega), ih]
    funext c; fin_cases c <;> simp
    all_goals omega

lemma iv_c3 (q : ℕ) :
    iv (6*q+3) = ![((-(q:ℤ), (q:ℤ))), (-(q:ℤ), (q:ℤ)), (-(q:ℤ), (q:ℤ))] := by
  induction q with
  | zero =>
    funext c; fin_cases c <;> simp [iv, ivStep, Function.update]
  | succ q ih =>
    have hstep : iv (6*(q+1)+3) = iv ((6*q+3)+6) := by congr 1; all_goals omega
    rw [hstep, iv_add_six (6*q+3) (by omega), ih]
    funext c; fin_cases c <;> simp
    all_goals omega

lemma iv_c4 (q : ℕ) :
    iv (6*q+4) = ![((-(q:ℤ)-1, (q:ℤ))), (-(q:ℤ), (q:ℤ)), (-(q:ℤ), (q:ℤ))] := by
  induction q with
  | zero =>
    funext c; fin_cases c <;> simp [iv, ivStep, Function.update]
  | succ q ih =>
    have hstep : iv (6*(q+1)+4) = iv ((6*q+4)+6) := by congr 1; all_goals omega
    rw [hstep, iv_add_six (6*q+4) (by omega), ih]
    funext c; fin_cases c <;> simp
    all_goals omega

lemma iv_c5 (q : ℕ) :
    iv (6*q+5) = ![((-(q:ℤ)-1, (q:ℤ))), (-(q:ℤ), (q:ℤ)+1), (-(q:ℤ), (q:ℤ))] := by
  induction q with
  | zero =>
    funext c; fin_cases c <;> simp [iv, ivStep, Function.update]
  | succ q ih =>
    have hstep : iv (6*(q+1)+5) = iv ((6*q+5)+6) := by congr 1; all_goals omega
    rw [hstep, iv_add_six (6*q+5) (by omega), ih]
    funext c; fin_cases c <;> simp
    all_goals omega

lemma iv_c6 (q : ℕ) :
    iv (6*q+6) = ![((-(q:ℤ)-1, (q:ℤ))), (-(q:ℤ), (q:ℤ)+1), (-(q:ℤ)-1, (q:ℤ))] := by
  induction q with
  | zero =>
    funext c; fin_cases c <;> simp [iv, ivStep, Function.update]
  | succ q ih =>
    have hstep : iv (6*(q+1)+6) = iv ((6*q+6)+6) := by congr 1; all_goals omega
    rw [hstep, iv_add_six (6*q+6) (by omega), ih]
    funext c; fin_cases c <;> simp
    all_goals omega

lemma iv_c7 (q : ℕ) :
    iv (6*q+7) = ![((-(q:ℤ)-1, (q:ℤ)+1)), (-(q:ℤ), (q:ℤ)+1), (-(q:ℤ)-1, (q:ℤ))] := by
  induction q with
  | zero =>
    funext c; fin_cases c <;> simp [iv, ivStep, Function.update]
  | succ q ih =>
    have hstep : iv (6*(q+1)+7) = iv ((6*q+7)+6) := by congr 1; all_goals omega
    rw [hstep, iv_add_six (6*q+7) (by omega), ih]
    funext c; fin_cases c <;> simp
    all_goals omega

def ivs (k : ℕ) (c : Fin 3) : Finset ℤ := Finset.Icc (iv k c).1 (iv k c).2

def g3 (t : ℤ) : ℕ := if t = -1 ∨ t = 0 then 1 else 0

def symCnt (k : ℕ) : ℕ :=
  ∑ i ∈ ivs k 0, ∑ j ∈ ivs k 1, ∑ m ∈ ivs k 2, g3 (i + j + m)

def pc (s : ℤ) (A B : Finset ℤ) : ℕ :=
  ∑ a ∈ A, ∑ b ∈ B, (if a + b = s then (1:ℕ) else 0)

lemma mem_pref (k : ℕ) (c : Fin 3) (i : ℤ) :
    (c, i) ∈ pref k ↔ i ∈ ivs k c := by
  simp only [pref, ivs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨c', i', hi', h⟩
    rw [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hi'
  · intro h
    exact ⟨c, i, h, rfl⟩

lemma k_rep (k : ℕ) (hk : 2 ≤ k) :
    k = 6 * ((k - 2) / 6) + (((k - 2) % 6) + 2) := by
  have h := Nat.div_add_mod (k - 2) 6
  omega

lemma sum_famLen (k : ℕ) : ∑ c : Fin 3, famLen k c = k := by
  rcases Nat.lt_or_ge k 2 with h | h
  · interval_cases k
    · simp [famLen, iv, Fin.sum_univ_three]
    · simp [famLen, iv, ivStep, Fin.sum_univ_three]
  · let q := (k - 2) / 6
    let r := (k - 2) % 6
    have hk : k = 6*q + (r + 2) := by
      have := Nat.div_add_mod (k - 2) 6
      dsimp [q, r]; omega
    have hr : r < 6 := by dsimp [r]; exact Nat.mod_lt _ (by norm_num)
    interval_cases r
    · rw [show k = 6*q+2 by omega]
      simp [famLen, iv_c2, Fin.sum_univ_three]; omega
    · rw [show k = 6*q+3 by omega]
      simp [famLen, iv_c3, Fin.sum_univ_three]; omega
    · rw [show k = 6*q+4 by omega]
      simp [famLen, iv_c4, Fin.sum_univ_three]; omega
    · rw [show k = 6*q+5 by omega]
      simp [famLen, iv_c5, Fin.sum_univ_three]; omega
    · rw [show k = 6*q+6 by omega]
      simp [famLen, iv_c6, Fin.sum_univ_three]; omega
    · rw [show k = 6*q+7 by omega]
      simp [famLen, iv_c7, Fin.sum_univ_three]; omega

lemma sum_left (k : ℕ) (hk : 2 ≤ k) :
    ∑ c : Fin 3, (iv k c).1 = 1 - (k : ℤ) / 2 := by
  let q := (k - 2) / 6
  let r := (k - 2) % 6
  have hk' : k = 6*q + (r + 2) := by
    have := Nat.div_add_mod (k - 2) 6
    dsimp [q, r]; omega
  have hr : r < 6 := by dsimp [r]; exact Nat.mod_lt _ (by norm_num)
  interval_cases r
  · rw [show k = 6*q+2 by omega]
    simp only [iv_c2, Fin.sum_univ_three]; push_cast; omega
  · rw [show k = 6*q+3 by omega]
    simp only [iv_c3, Fin.sum_univ_three]; push_cast; omega
  · rw [show k = 6*q+4 by omega]
    simp only [iv_c4, Fin.sum_univ_three]; push_cast; omega
  · rw [show k = 6*q+5 by omega]
    simp only [iv_c5, Fin.sum_univ_three]; push_cast; omega
  · rw [show k = 6*q+6 by omega]
    simp only [iv_c6, Fin.sum_univ_three]; push_cast; omega
  · rw [show k = 6*q+7 by omega]
    simp only [iv_c7, Fin.sum_univ_three]; push_cast; omega

lemma card_pref (k : ℕ) : (pref k).card = k := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3)))
      (fun c : Fin 3 => (ivs k c).image (fun i => (c, i))) := by
    intro c _ c' _ hne
    change Disjoint ((ivs k c).image (fun i => (c, i)))
      ((ivs k c').image (fun i => (c', i)))
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [Finset.mem_image] at hp hp'
    obtain ⟨i, _, rfl⟩ := hp
    obtain ⟨i', _, h⟩ := hp'
    simp only [Prod.mk.injEq] at h
    exact hne h.1.symm
  have hc : ∀ c : Fin 3, ((ivs k c).image (fun i => (c, i))).card = famLen k c := by
    intro c
    rw [Finset.card_image_of_injective]
    · simp only [ivs, famLen]
      rw [Int.card_Icc]
      congr 1; omega
    · intro i i' h
      exact (Prod.mk.inj h).2
  change (Finset.univ.biUnion fun c : Fin 3 => (ivs k c).image (fun i => (c, i))).card = k
  rw [Finset.card_biUnion hdisj]
  calc (∑ u ∈ Finset.univ, ((ivs k u).image (fun i => (u, i))).card)
      = ∑ u : Fin 3, famLen k u := by
        refine Finset.sum_congr rfl ?_
        intro c _
        exact hc c
    _ = k := sum_famLen k

lemma binom_excess (k : ℕ) :
    binomB 2 k + excess 2 k = k * (k - 1) / 2 + triangles k + k := by
  show (k + 2 - 1).choose 2 + triangles k = k * (k - 1) / 2 + triangles k + k
  have h1 : (k + 2 - 1).choose 2 = (k + 1).choose 2 := by
    congr 1
  have h2 : (k + 1).choose 2 = k + k.choose 2 := by
    simpa [Nat.choose_one_right] using Nat.choose_succ_succ k 1
  rw [h1, h2, Nat.choose_two_right]
  omega

lemma pref_subset (k : ℕ) : pref k ⊆ pref (k + 1) := by
  intro p hp
  obtain ⟨c, i⟩ := p
  rw [mem_pref] at hp ⊢
  simp only [ivs] at hp ⊢
  rw [show iv (k + 1) = ivStep k (iv k) from rfl]
  simp only [ivStep]
  split_ifs with hcond
  · by_cases hc : c = Fin.mk (k % 3) (Nat.mod_lt _ (by decide))
    · subst hc
      simp [Function.update, Finset.mem_Icc] at hp ⊢
      omega
    · simpa [Function.update, hc] using hp
  · by_cases hc : c = Fin.mk (k % 3) (Nat.mod_lt _ (by decide))
    · subst hc
      simp [Function.update, Finset.mem_Icc] at hp ⊢
      omega
    · simpa [Function.update, hc] using hp

lemma tri_6q2 (q : ℕ) : triangles (6*q+2) = 6*q^2 + 4*q := by
  unfold triangles
  have h1 : (6*q+2)^2 = 36*q^2 + 24*q + 4 := by ring
  have h2 : 36*q^2 + 24*q + 4 + 2 = 36*q^2 + 24*q + 6 := by ring
  rw [h1, h2]; omega

lemma tri_6q3 (q : ℕ) : triangles (6*q+3) = 6*q^2 + 6*q + 1 := by
  unfold triangles
  have h1 : (6*q+3)^2 = 36*q^2 + 36*q + 9 := by ring
  have h2 : 36*q^2 + 36*q + 9 + 2 = 36*q^2 + 36*q + 11 := by ring
  rw [h1, h2]; omega

lemma tri_6q4 (q : ℕ) : triangles (6*q+4) = 6*q^2 + 8*q + 2 := by
  unfold triangles
  have h1 : (6*q+4)^2 = 36*q^2 + 48*q + 16 := by ring
  have h2 : 36*q^2 + 48*q + 16 + 2 = 36*q^2 + 48*q + 18 := by ring
  rw [h1, h2]; omega

lemma tri_6q5 (q : ℕ) : triangles (6*q+5) = 6*q^2 + 10*q + 3 := by
  unfold triangles
  have h1 : (6*q+5)^2 = 36*q^2 + 60*q + 25 := by ring
  have h2 : 36*q^2 + 60*q + 25 + 2 = 36*q^2 + 60*q + 27 := by ring
  rw [h1, h2]; omega

lemma tri_6q6 (q : ℕ) : triangles (6*q+6) = 6*q^2 + 12*q + 6 := by
  unfold triangles
  have h1 : (6*q+6)^2 = 36*q^2 + 72*q + 36 := by ring
  have h2 : 36*q^2 + 72*q + 36 + 2 = 36*q^2 + 72*q + 38 := by ring
  rw [h1, h2]; omega

lemma tri_6q7 (q : ℕ) : triangles (6*q+7) = 6*q^2 + 14*q + 7 := by
  unfold triangles
  have h1 : (6*q+7)^2 = 36*q^2 + 84*q + 49 := by ring
  have h2 : 36*q^2 + 84*q + 49 + 2 = 36*q^2 + 84*q + 51 := by ring
  rw [h1, h2]; omega

lemma famLen_le (k : ℕ) (c : Fin 3) : famLen k c ≤ k := by
  rcases Nat.lt_or_ge k 2 with h | h
  · interval_cases k
    · simp [famLen, iv]
    · fin_cases c <;> simp [famLen, iv, ivStep]
  · let q := (k - 2) / 6
    let r := (k - 2) % 6
    have hk' : k = 6*q + (r + 2) := by
      have := Nat.div_add_mod (k - 2) 6
      dsimp [q, r]; omega
    have hr : r < 6 := by dsimp [r]; exact Nat.mod_lt _ (by norm_num)
    interval_cases r
    · rw [show k = 6*q+2 by omega]
      fin_cases c <;> simp [famLen, iv_c2] <;> omega
    · rw [show k = 6*q+3 by omega]
      fin_cases c <;> simp [famLen, iv_c3] <;> omega
    · rw [show k = 6*q+4 by omega]
      fin_cases c <;> simp [famLen, iv_c4] <;> omega
    · rw [show k = 6*q+5 by omega]
      fin_cases c <;> simp [famLen, iv_c5] <;> omega
    · rw [show k = 6*q+6 by omega]
      fin_cases c <;> simp [famLen, iv_c6] <;> omega
    · rw [show k = 6*q+7 by omega]
      fin_cases c <;> simp [famLen, iv_c7] <;> omega

lemma famLen_close (k : ℕ) (c c' : Fin 3) : famLen k c ≤ famLen k c' + 1 := by
  rcases Nat.lt_or_ge k 2 with h | h
  · interval_cases k
    · simp [famLen, iv]
    · fin_cases c <;> fin_cases c' <;> simp [famLen, iv, ivStep]
  · let q := (k - 2) / 6
    let r := (k - 2) % 6
    have hk' : k = 6*q + (r + 2) := by
      have := Nat.div_add_mod (k - 2) 6
      dsimp [q, r]; omega
    have hr : r < 6 := by dsimp [r]; exact Nat.mod_lt _ (by norm_num)
    interval_cases r
    · rw [show k = 6*q+2 by omega]
      fin_cases c <;> fin_cases c' <;> simp [famLen, iv_c2] <;> omega
    · rw [show k = 6*q+3 by omega]
      fin_cases c <;> fin_cases c' <;> simp [famLen, iv_c3] <;> omega
    · rw [show k = 6*q+4 by omega]
      fin_cases c <;> fin_cases c' <;> simp [famLen, iv_c4] <;> omega
    · rw [show k = 6*q+5 by omega]
      fin_cases c <;> fin_cases c' <;> simp [famLen, iv_c5] <;> omega
    · rw [show k = 6*q+6 by omega]
      fin_cases c <;> fin_cases c' <;> simp [famLen, iv_c6] <;> omega
    · rw [show k = 6*q+7 by omega]
      fin_cases c <;> fin_cases c' <;> simp [famLen, iv_c7] <;> omega

lemma left_nonpos (k : ℕ) (hk : 1 ≤ k) (c : Fin 3) : (iv k c).1 ≤ 0 := by
  rcases Nat.lt_or_ge k 2 with h | h
  · have hk1 : k = 1 := by omega
    subst hk1
    fin_cases c <;> simp [iv, ivStep]
  · let q := (k - 2) / 6
    let r := (k - 2) % 6
    have hk' : k = 6*q + (r + 2) := by
      have := Nat.div_add_mod (k - 2) 6
      dsimp [q, r]; omega
    have hr : r < 6 := by dsimp [r]; exact Nat.mod_lt _ (by norm_num)
    interval_cases r
    · rw [show k = 6*q+2 by omega]
      fin_cases c <;> simp [iv_c2] <;> omega
    · rw [show k = 6*q+3 by omega]
      fin_cases c <;> simp [iv_c3] <;> omega
    · rw [show k = 6*q+4 by omega]
      fin_cases c <;> simp [iv_c4] <;> omega
    · rw [show k = 6*q+5 by omega]
      fin_cases c <;> simp [iv_c5] <;> omega
    · rw [show k = 6*q+6 by omega]
      fin_cases c <;> simp [iv_c6] <;> omega
    · rw [show k = 6*q+7 by omega]
      fin_cases c <;> simp [iv_c7] <;> omega

lemma famLen_straddle (k : ℕ) (hk : 1 ≤ k) (c : Fin 3) :
    famLen k c = 0 ∨ ((iv k c).1 ≤ 0 ∧ 0 ≤ (iv k c).2) := by
  rcases Nat.lt_or_ge k 2 with h | h
  · have hk1 : k = 1 := by omega
    subst hk1
    fin_cases c <;> simp [famLen, iv, ivStep]
  · let q := (k - 2) / 6
    let r := (k - 2) % 6
    have hk' : k = 6*q + (r + 2) := by
      have := Nat.div_add_mod (k - 2) 6
      dsimp [q, r]; omega
    have hr : r < 6 := by dsimp [r]; exact Nat.mod_lt _ (by norm_num)
    interval_cases r
    · rw [show k = 6*q+2 by omega]
      fin_cases c
      · right; simp [iv_c2] <;> omega
      · right; simp [iv_c2] <;> omega
      · by_cases hq : q = 0
        · left
          have hq0 : (6*q+2 : ℕ) = 2 := by omega
          rw [hq0]
          have hiv : iv 2 = ![((0:ℤ), (0:ℤ)), ((0:ℤ), (0:ℤ)), ((0:ℤ), (-1:ℤ))] := by
            simpa using iv_c2 0
          rw [famLen, hiv]
          simp
        · right; simp [iv_c2] <;> omega
    · rw [show k = 6*q+3 by omega]
      fin_cases c <;> (right; simp [iv_c3] <;> omega)
    · rw [show k = 6*q+4 by omega]
      fin_cases c <;> (right; simp [iv_c4] <;> omega)
    · rw [show k = 6*q+5 by omega]
      fin_cases c <;> (right; simp [iv_c5] <;> omega)
    · rw [show k = 6*q+6 by omega]
      fin_cases c <;> (right; simp [iv_c6] <;> omega)
    · rw [show k = 6*q+7 by omega]
      fin_cases c <;> (right; simp [iv_c7] <;> omega)

lemma g3_eq_split (ij m : ℤ) :
    g3 (ij + m) = (if m = -ij then 1 else 0) + (if m = -ij - 1 then 1 else 0) := by
  unfold g3
  by_cases h1 : m = -ij
  · have ha : ij + m = 0 := by omega
    have hb : ¬ (m = -ij - 1) := by omega
    simp [h1, ha, hb]; omega
  · by_cases h2 : m = -ij - 1
    · have ha : ij + m = -1 := by omega
      have hb : ¬ (ij + m = 0) := by omega
      simp [h1, h2, ha, hb]; omega
    · have ha : ¬ (ij + m = -1) := by omega
      have hb : ¬ (ij + m = 0) := by omega
      simp [h1, h2, ha, hb] <;> omega

lemma inner_eq (ij : ℤ) (S : Finset ℤ) :
    (∑ m ∈ S, g3 (ij + m)) =
      (if -ij ∈ S then 1 else 0) + (if -ij - 1 ∈ S then 1 else 0) := by
  have hpt : ∀ m ∈ S, g3 (ij + m)
      = (if m = -ij then 1 else 0) + (if m = -ij - 1 then 1 else 0) :=
    fun m _ => g3_eq_split ij m
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
  congr 1
  · exact (Finset.sum_ite_eq' S (-ij) (fun _ => (1:ℕ))).trans (by simp)
  · exact (Finset.sum_ite_eq' S (-ij - 1) (fun _ => (1:ℕ))).trans (by simp)

lemma triCount_eq_symCnt (k : ℕ) : triCount k = symCnt k := by
  unfold triCount symCnt
  rw [show (Finset.Icc (iv k 0).1 (iv k 0).2).product (Finset.Icc (iv k 1).1 (iv k 1).2)
      = (Finset.Icc (iv k 0).1 (iv k 0).2) ×ˢ (Finset.Icc (iv k 1).1 (iv k 1).2) from rfl,
    Finset.sum_product]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  simp only [ivs]
  exact (inner_eq (i + j) (Finset.Icc (iv k 2).1 (iv k 2).2)).symm

lemma pc_eq (s : ℤ) (l1 r1 l2 r2 : ℤ) :
    pc s (Finset.Icc l1 r1) (Finset.Icc l2 r2)
      = (min r1 (s - l2) - max l1 (s - r2) + 1).toNat := by
  unfold pc
  have hinner : ∀ a : ℤ,
      (∑ b ∈ Finset.Icc l2 r2, (if a + b = s then (1:ℕ) else 0))
        = (if a ∈ Finset.Icc (s - r2) (s - l2) then 1 else 0) := by
    intro a
    have e : ∀ b : ℤ, (a + b = s) ↔ b = s - a := by intro b; omega
    simp only [e]
    rw [Finset.sum_ite_eq']
    by_cases h : a ∈ Finset.Icc (s - r2) (s - l2)
    · have h' : s - a ∈ Finset.Icc l2 r2 := by
        simp only [Finset.mem_Icc] at h ⊢; omega
      simp [h, h']
    · have h' : s - a ∉ Finset.Icc l2 r2 := by
        simp only [Finset.mem_Icc] at h ⊢; omega
      simp [h, h']
  simp only [hinner]
  rw [← Finset.card_filter]
  have hf : (Finset.Icc l1 r1).filter (fun a : ℤ => a ∈ Finset.Icc (s - r2) (s - l2))
      = Finset.Icc (max l1 (s - r2)) (min r1 (s - l2)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hf, Int.card_Icc]
  congr 1
  ring

lemma g3_split (x a b : ℤ) :
    g3 (x + a + b) = (if a + b = -1 - x then 1 else 0) + (if a + b = -x then 1 else 0) := by
  unfold g3
  by_cases p : a + b = -1 - x
  · have q : ¬ (a + b = -x) := by omega
    have r : x + a + b = -1 := by omega
    simp [p, q, r]
  · by_cases q : a + b = -x
    · have r : x + a + b = 0 := by omega
      have s : ¬ (x + a + b = -1) := by omega
      simp [p, q, r, s]; omega
    · have r : ¬ (x + a + b = -1) := by omega
      have s : ¬ (x + a + b = 0) := by omega
      simp [p, q, r, s]

lemma boundary (x : ℤ) (A B : Finset ℤ) :
    (∑ a ∈ A, ∑ b ∈ B, g3 (x + a + b)) = pc (-1 - x) A B + pc (-x) A B := by
  unfold pc
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  exact g3_split x a b

lemma step0 (A B C : Finset ℤ) (x : ℤ) (hx : x ∉ A) :
    (∑ i ∈ insert x A, ∑ j ∈ B, ∑ m ∈ C, g3 (i + j + m))
      = (∑ i ∈ A, ∑ j ∈ B, ∑ m ∈ C, g3 (i + j + m))
        + (pc (-1 - x) B C + pc (-x) B C) := by
  rw [Finset.sum_insert hx]
  rw [boundary x B C]
  omega

lemma step1 (A B C : Finset ℤ) (x : ℤ) (hx : x ∉ B) :
    (∑ i ∈ A, ∑ j ∈ insert x B, ∑ m ∈ C, g3 (i + j + m))
      = (∑ i ∈ A, ∑ j ∈ B, ∑ m ∈ C, g3 (i + j + m))
        + (pc (-1 - x) A C + pc (-x) A C) := by
  have hinner : ∀ i : ℤ,
      (∑ j ∈ insert x B, ∑ m ∈ C, g3 (i + j + m))
      = (∑ m ∈ C, g3 (x + i + m)) + (∑ j ∈ B, ∑ m ∈ C, g3 (i + j + m)) := by
    intro i
    calc (∑ j ∈ insert x B, ∑ m ∈ C, g3 (i + j + m))
        = ∑ m ∈ C, ∑ j ∈ insert x B, g3 (i + j + m) := Finset.sum_comm
      _ = ∑ m ∈ C, (g3 (i + x + m) + ∑ j ∈ B, g3 (i + j + m)) := by
            refine Finset.sum_congr rfl (fun m _ => ?_)
            rw [Finset.sum_insert hx]
      _ = (∑ m ∈ C, g3 (i + x + m)) + (∑ m ∈ C, ∑ j ∈ B, g3 (i + j + m)) := by
            rw [Finset.sum_add_distrib]
      _ = (∑ m ∈ C, g3 (x + i + m)) + (∑ j ∈ B, ∑ m ∈ C, g3 (i + j + m)) := by
            congr 1
            · refine Finset.sum_congr rfl (fun m _ => ?_); congr 1; ring
            · exact Finset.sum_comm
  calc (∑ i ∈ A, ∑ j ∈ insert x B, ∑ m ∈ C, g3 (i + j + m))
      = ∑ i ∈ A, ((∑ m ∈ C, g3 (x + i + m)) + (∑ j ∈ B, ∑ m ∈ C, g3 (i + j + m))) :=
        Finset.sum_congr rfl (fun i _ => hinner i)
    _ = (∑ i ∈ A, ∑ m ∈ C, g3 (x + i + m)) + (∑ i ∈ A, ∑ j ∈ B, ∑ m ∈ C, g3 (i + j + m)) := by
        rw [Finset.sum_add_distrib]
    _ = (pc (-1 - x) A C + pc (-x) A C) + (∑ i ∈ A, ∑ j ∈ B, ∑ m ∈ C, g3 (i + j + m)) := by
        rw [boundary x A C]
    _ = (∑ i ∈ A, ∑ j ∈ B, ∑ m ∈ C, g3 (i + j + m)) + (pc (-1 - x) A C + pc (-x) A C) := by
        omega

lemma step2 (A B C : Finset ℤ) (x : ℤ) (hx : x ∉ C) :
    (∑ i ∈ A, ∑ j ∈ B, ∑ m ∈ insert x C, g3 (i + j + m))
      = (∑ i ∈ A, ∑ j ∈ B, ∑ m ∈ C, g3 (i + j + m))
        + (pc (-1 - x) A B + pc (-x) A B) := by
  have hinner : ∀ i j : ℤ,
      (∑ m ∈ insert x C, g3 (i + j + m))
      = g3 (x + i + j) + ∑ m ∈ C, g3 (i + j + m) := by
    intro i j
    rw [Finset.sum_insert hx]
    congr 1
    congr 1
    ring
  calc (∑ i ∈ A, ∑ j ∈ B, ∑ m ∈ insert x C, g3 (i + j + m))
      = ∑ i ∈ A, ∑ j ∈ B, (g3 (x + i + j) + ∑ m ∈ C, g3 (i + j + m)) := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hinner i j))
    _ = ∑ i ∈ A, ((∑ j ∈ B, g3 (x + i + j)) + (∑ j ∈ B, ∑ m ∈ C, g3 (i + j + m))) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_add_distrib]
    _ = (∑ i ∈ A, ∑ j ∈ B, g3 (x + i + j)) + (∑ i ∈ A, ∑ j ∈ B, ∑ m ∈ C, g3 (i + j + m)) := by
        rw [Finset.sum_add_distrib]
    _ = (pc (-1 - x) A B + pc (-x) A B) + (∑ i ∈ A, ∑ j ∈ B, ∑ m ∈ C, g3 (i + j + m)) := by
        rw [boundary x A B]
    _ = (∑ i ∈ A, ∑ j ∈ B, ∑ m ∈ C, g3 (i + j + m)) + (pc (-1 - x) A B + pc (-x) A B) := by
        omega

lemma symCnt_step_r0 (q : ℕ) :
    symCnt (6*q+2+1) = symCnt (6*q+2) + (2*q+1) := by
  have h0 : ivs (6*q+2+1) 0 = ivs (6*q+2) 0 := by
    simp only [ivs]
    rw [show 6*q+2+1 = 6*q+3 by omega, iv_c3, iv_c2]
    simp
  have h1 : ivs (6*q+2+1) 1 = ivs (6*q+2) 1 := by
    simp only [ivs]
    rw [show 6*q+2+1 = 6*q+3 by omega, iv_c3, iv_c2]
    simp
  have h2 : ivs (6*q+2+1) 2 = insert (q:ℤ) (ivs (6*q+2) 2) := by
    simp only [ivs]
    rw [show 6*q+2+1 = 6*q+3 by omega, iv_c3, iv_c2]
    simp
    ext t
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hx : (q:ℤ) ∉ ivs (6*q+2) 2 := by
    simp [ivs, iv_c2, Finset.mem_Icc]
  have hsy : symCnt (6*q+2+1)
      = ∑ i ∈ ivs (6*q+2) 0, ∑ j ∈ ivs (6*q+2) 1,
          ∑ m ∈ insert (q:ℤ) (ivs (6*q+2) 2), g3 (i + j + m) := by
    unfold symCnt
    rw [h0, h1, h2]
  have hpc1 : pc (-1 - (q:ℤ)) (ivs (6*q+2) 0) (ivs (6*q+2) 1) = q := by
    simp [ivs, iv_c2]
    rw [pc_eq]
    omega
  have hpc2 : pc (-(q:ℤ)) (ivs (6*q+2) 0) (ivs (6*q+2) 1) = q + 1 := by
    simp [ivs, iv_c2]
    rw [pc_eq]
    omega
  calc symCnt (6*q+2+1)
      = ∑ i ∈ ivs (6*q+2) 0, ∑ j ∈ ivs (6*q+2) 1,
          ∑ m ∈ insert (q:ℤ) (ivs (6*q+2) 2), g3 (i + j + m) := hsy
    _ = symCnt (6*q+2)
          + (pc (-1 - (q:ℤ)) (ivs (6*q+2) 0) (ivs (6*q+2) 1)
             + pc (-(q:ℤ)) (ivs (6*q+2) 0) (ivs (6*q+2) 1)) :=
        step2 (ivs (6*q+2) 0) (ivs (6*q+2) 1) (ivs (6*q+2) 2) (q:ℤ) hx
    _ = symCnt (6*q+2) + (2*q+1) := by rw [hpc1, hpc2]; omega

lemma symCnt_step_r1 (q : ℕ) :
    symCnt (6*q+3+1) = symCnt (6*q+3) + (2*q+1) := by
  have h0 : ivs (6*q+3+1) 0 = insert (-(q:ℤ)-1) (ivs (6*q+3) 0) := by
    rw [show 6*q+3+1 = 6*q+4 by omega]
    ext t
    simp [ivs, iv_c4, iv_c3] <;> omega
  have h1 : ivs (6*q+3+1) 1 = ivs (6*q+3) 1 := by
    rw [show 6*q+3+1 = 6*q+4 by omega]
    ext t
    simp [ivs, iv_c4, iv_c3] <;> omega
  have h2 : ivs (6*q+3+1) 2 = ivs (6*q+3) 2 := by
    rw [show 6*q+3+1 = 6*q+4 by omega]
    ext t
    simp [ivs, iv_c4, iv_c3] <;> omega
  have hx : (-(q:ℤ)-1) ∉ ivs (6*q+3) 0 := by
    simp [ivs, iv_c3, Finset.mem_Icc] <;> omega
  have hsy : symCnt (6*q+3+1)
      = ∑ i ∈ insert (-(q:ℤ)-1) (ivs (6*q+3) 0), ∑ j ∈ ivs (6*q+3) 1,
          ∑ m ∈ ivs (6*q+3) 2, g3 (i + j + m) := by
    unfold symCnt
    rw [h0, h1, h2]
  have hpc1 : pc (-1 - (-(q:ℤ)-1)) (ivs (6*q+3) 1) (ivs (6*q+3) 2) = q + 1 := by
    simp [ivs, iv_c3]
    rw [pc_eq]
    omega
  have hpc2 : pc (-(-(q:ℤ)-1)) (ivs (6*q+3) 1) (ivs (6*q+3) 2) = q := by
    simp [ivs, iv_c3]
    rw [pc_eq]
    omega
  calc symCnt (6*q+3+1)
      = ∑ i ∈ insert (-(q:ℤ)-1) (ivs (6*q+3) 0), ∑ j ∈ ivs (6*q+3) 1,
          ∑ m ∈ ivs (6*q+3) 2, g3 (i + j + m) := hsy
    _ = symCnt (6*q+3)
          + (pc (-1 - (-(q:ℤ)-1)) (ivs (6*q+3) 1) (ivs (6*q+3) 2)
             + pc (-(-(q:ℤ)-1)) (ivs (6*q+3) 1) (ivs (6*q+3) 2)) :=
        step0 (ivs (6*q+3) 0) (ivs (6*q+3) 1) (ivs (6*q+3) 2) (-(q:ℤ)-1) hx
    _ = symCnt (6*q+3) + (2*q+1) := by rw [hpc1, hpc2]; omega

lemma symCnt_step_r2 (q : ℕ) :
    symCnt (6*q+4+1) = symCnt (6*q+4) + (2*q+1) := by
  have h0 : ivs (6*q+4+1) 0 = ivs (6*q+4) 0 := by
    rw [show 6*q+4+1 = 6*q+5 by omega]
    ext t
    simp [ivs, iv_c5, iv_c4] <;> omega
  have h1 : ivs (6*q+4+1) 1 = insert ((q:ℤ)+1) (ivs (6*q+4) 1) := by
    rw [show 6*q+4+1 = 6*q+5 by omega]
    ext t
    simp [ivs, iv_c5, iv_c4] <;> omega
  have h2 : ivs (6*q+4+1) 2 = ivs (6*q+4) 2 := by
    rw [show 6*q+4+1 = 6*q+5 by omega]
    ext t
    simp [ivs, iv_c5, iv_c4] <;> omega
  have hx : ((q:ℤ)+1) ∉ ivs (6*q+4) 1 := by
    simp [ivs, iv_c4, Finset.mem_Icc] <;> omega
  have hsy : symCnt (6*q+4+1)
      = ∑ i ∈ ivs (6*q+4) 0, ∑ j ∈ insert ((q:ℤ)+1) (ivs (6*q+4) 1),
          ∑ m ∈ ivs (6*q+4) 2, g3 (i + j + m) := by
    unfold symCnt
    rw [h0, h1, h2]
  have hpc1 : pc (-1 - ((q:ℤ)+1)) (ivs (6*q+4) 0) (ivs (6*q+4) 2) = q := by
    simp [ivs, iv_c4]
    rw [pc_eq]
    omega
  have hpc2 : pc (-((q:ℤ)+1)) (ivs (6*q+4) 0) (ivs (6*q+4) 2) = q + 1 := by
    simp [ivs, iv_c4]
    rw [pc_eq]
    omega
  calc symCnt (6*q+4+1)
      = ∑ i ∈ ivs (6*q+4) 0, ∑ j ∈ insert ((q:ℤ)+1) (ivs (6*q+4) 1),
          ∑ m ∈ ivs (6*q+4) 2, g3 (i + j + m) := hsy
    _ = symCnt (6*q+4)
          + (pc (-1 - ((q:ℤ)+1)) (ivs (6*q+4) 0) (ivs (6*q+4) 2)
             + pc (-((q:ℤ)+1)) (ivs (6*q+4) 0) (ivs (6*q+4) 2)) :=
        step1 (ivs (6*q+4) 0) (ivs (6*q+4) 1) (ivs (6*q+4) 2) ((q:ℤ)+1) hx
    _ = symCnt (6*q+4) + (2*q+1) := by rw [hpc1, hpc2]; omega

lemma symCnt_step_r3 (q : ℕ) :
    symCnt (6*q+5+1) = symCnt (6*q+5) + (2*q+3) := by
  have h0 : ivs (6*q+5+1) 0 = ivs (6*q+5) 0 := by
    rw [show 6*q+5+1 = 6*q+6 by omega]
    ext t
    simp [ivs, iv_c6, iv_c5] <;> omega
  have h1 : ivs (6*q+5+1) 1 = ivs (6*q+5) 1 := by
    rw [show 6*q+5+1 = 6*q+6 by omega]
    ext t
    simp [ivs, iv_c6, iv_c5] <;> omega
  have h2 : ivs (6*q+5+1) 2 = insert (-(q:ℤ)-1) (ivs (6*q+5) 2) := by
    rw [show 6*q+5+1 = 6*q+6 by omega]
    ext t
    simp [ivs, iv_c6, iv_c5] <;> omega
  have hx : (-(q:ℤ)-1) ∉ ivs (6*q+5) 2 := by
    simp [ivs, iv_c5, Finset.mem_Icc] <;> omega
  have hsy : symCnt (6*q+5+1)
      = ∑ i ∈ ivs (6*q+5) 0, ∑ j ∈ ivs (6*q+5) 1,
          ∑ m ∈ insert (-(q:ℤ)-1) (ivs (6*q+5) 2), g3 (i + j + m) := by
    unfold symCnt
    rw [h0, h1, h2]
  have hpc1 : pc (-1 - (-(q:ℤ)-1)) (ivs (6*q+5) 0) (ivs (6*q+5) 1) = q + 2 := by
    simp [ivs, iv_c5]
    rw [pc_eq]
    omega
  have hpc2 : pc (-(-(q:ℤ)-1)) (ivs (6*q+5) 0) (ivs (6*q+5) 1) = q + 1 := by
    simp [ivs, iv_c5]
    rw [pc_eq]
    omega
  calc symCnt (6*q+5+1)
      = ∑ i ∈ ivs (6*q+5) 0, ∑ j ∈ ivs (6*q+5) 1,
          ∑ m ∈ insert (-(q:ℤ)-1) (ivs (6*q+5) 2), g3 (i + j + m) := hsy
    _ = symCnt (6*q+5)
          + (pc (-1 - (-(q:ℤ)-1)) (ivs (6*q+5) 0) (ivs (6*q+5) 1)
             + pc (-(-(q:ℤ)-1)) (ivs (6*q+5) 0) (ivs (6*q+5) 1)) :=
        step2 (ivs (6*q+5) 0) (ivs (6*q+5) 1) (ivs (6*q+5) 2) (-(q:ℤ)-1) hx
    _ = symCnt (6*q+5) + (2*q+3) := by rw [hpc1, hpc2]; omega

lemma symCnt_step_r4 (q : ℕ) :
    symCnt (6*q+6+1) = symCnt (6*q+6) + (2*q+1) := by
  have h0 : ivs (6*q+6+1) 0 = insert ((q:ℤ)+1) (ivs (6*q+6) 0) := by
    rw [show 6*q+6+1 = 6*q+7 by omega]
    ext t
    simp [ivs, iv_c7, iv_c6] <;> omega
  have h1 : ivs (6*q+6+1) 1 = ivs (6*q+6) 1 := by
    rw [show 6*q+6+1 = 6*q+7 by omega]
    ext t
    simp [ivs, iv_c7, iv_c6] <;> omega
  have h2 : ivs (6*q+6+1) 2 = ivs (6*q+6) 2 := by
    rw [show 6*q+6+1 = 6*q+7 by omega]
    ext t
    simp [ivs, iv_c7, iv_c6] <;> omega
  have hx : ((q:ℤ)+1) ∉ ivs (6*q+6) 0 := by
    simp [ivs, iv_c6, Finset.mem_Icc] <;> omega
  have hsy : symCnt (6*q+6+1)
      = ∑ i ∈ insert ((q:ℤ)+1) (ivs (6*q+6) 0), ∑ j ∈ ivs (6*q+6) 1,
          ∑ m ∈ ivs (6*q+6) 2, g3 (i + j + m) := by
    unfold symCnt
    rw [h0, h1, h2]
  have hpc1 : pc (-1 - ((q:ℤ)+1)) (ivs (6*q+6) 1) (ivs (6*q+6) 2) = q := by
    simp [ivs, iv_c6]
    rw [pc_eq]
    omega
  have hpc2 : pc (-((q:ℤ)+1)) (ivs (6*q+6) 1) (ivs (6*q+6) 2) = q + 1 := by
    simp [ivs, iv_c6]
    rw [pc_eq]
    omega
  calc symCnt (6*q+6+1)
      = ∑ i ∈ insert ((q:ℤ)+1) (ivs (6*q+6) 0), ∑ j ∈ ivs (6*q+6) 1,
          ∑ m ∈ ivs (6*q+6) 2, g3 (i + j + m) := hsy
    _ = symCnt (6*q+6)
          + (pc (-1 - ((q:ℤ)+1)) (ivs (6*q+6) 1) (ivs (6*q+6) 2)
             + pc (-((q:ℤ)+1)) (ivs (6*q+6) 1) (ivs (6*q+6) 2)) :=
        step0 (ivs (6*q+6) 0) (ivs (6*q+6) 1) (ivs (6*q+6) 2) ((q:ℤ)+1) hx
    _ = symCnt (6*q+6) + (2*q+1) := by rw [hpc1, hpc2]; omega

lemma symCnt_step_r5 (q : ℕ) :
    symCnt (6*q+7+1) = symCnt (6*q+7) + (2*q+3) := by
  have h0 : ivs (6*q+7+1) 0 = ivs (6*q+7) 0 := by
    rw [show 6*q+7+1 = 6*(q+1)+2 by omega]
    ext t
    simp [ivs, iv_c2, iv_c7] <;> omega
  have h1 : ivs (6*q+7+1) 1 = insert (-(q:ℤ)-1) (ivs (6*q+7) 1) := by
    rw [show 6*q+7+1 = 6*(q+1)+2 by omega]
    ext t
    simp [ivs, iv_c2, iv_c7] <;> omega
  have h2 : ivs (6*q+7+1) 2 = ivs (6*q+7) 2 := by
    rw [show 6*q+7+1 = 6*(q+1)+2 by omega]
    ext t
    simp [ivs, iv_c2, iv_c7] <;> omega
  have hx : (-(q:ℤ)-1) ∉ ivs (6*q+7) 1 := by
    simp [ivs, iv_c7, Finset.mem_Icc] <;> omega
  have hsy : symCnt (6*q+7+1)
      = ∑ i ∈ ivs (6*q+7) 0, ∑ j ∈ insert (-(q:ℤ)-1) (ivs (6*q+7) 1),
          ∑ m ∈ ivs (6*q+7) 2, g3 (i + j + m) := by
    unfold symCnt
    rw [h0, h1, h2]
  have hpc1 : pc (-1 - (-(q:ℤ)-1)) (ivs (6*q+7) 0) (ivs (6*q+7) 2) = q + 2 := by
    simp [ivs, iv_c7]
    rw [pc_eq]
    omega
  have hpc2 : pc (-(-(q:ℤ)-1)) (ivs (6*q+7) 0) (ivs (6*q+7) 2) = q + 1 := by
    simp [ivs, iv_c7]
    rw [pc_eq]
    omega
  calc symCnt (6*q+7+1)
      = ∑ i ∈ ivs (6*q+7) 0, ∑ j ∈ insert (-(q:ℤ)-1) (ivs (6*q+7) 1),
          ∑ m ∈ ivs (6*q+7) 2, g3 (i + j + m) := hsy
    _ = symCnt (6*q+7)
          + (pc (-1 - (-(q:ℤ)-1)) (ivs (6*q+7) 0) (ivs (6*q+7) 2)
             + pc (-(-(q:ℤ)-1)) (ivs (6*q+7) 0) (ivs (6*q+7) 2)) :=
        step1 (ivs (6*q+7) 0) (ivs (6*q+7) 1) (ivs (6*q+7) 2) (-(q:ℤ)-1) hx
    _ = symCnt (6*q+7) + (2*q+3) := by rw [hpc1, hpc2]; omega

lemma tri_step_r0 (q : ℕ) : triangles (6*q+2+1) = triangles (6*q+2) + (2*q+1) := by
  rw [show 6*q+2+1 = 6*q+3 by omega, tri_6q2, tri_6q3]; ring

lemma tri_step_r1 (q : ℕ) : triangles (6*q+3+1) = triangles (6*q+3) + (2*q+1) := by
  rw [show 6*q+3+1 = 6*q+4 by omega, tri_6q3, tri_6q4]; ring

lemma tri_step_r2 (q : ℕ) : triangles (6*q+4+1) = triangles (6*q+4) + (2*q+1) := by
  rw [show 6*q+4+1 = 6*q+5 by omega, tri_6q4, tri_6q5]; ring

lemma tri_step_r3 (q : ℕ) : triangles (6*q+5+1) = triangles (6*q+5) + (2*q+3) := by
  rw [show 6*q+5+1 = 6*q+6 by omega, tri_6q5, tri_6q6]; ring

lemma tri_step_r4 (q : ℕ) : triangles (6*q+6+1) = triangles (6*q+6) + (2*q+1) := by
  rw [show 6*q+6+1 = 6*q+7 by omega, tri_6q6, tri_6q7]; ring

lemma tri_step_r5 (q : ℕ) : triangles (6*q+7+1) = triangles (6*q+7) + (2*q+3) := by
  rw [show 6*q+7+1 = 6*(q+1)+2 by omega, tri_6q2 (q+1), tri_6q7]; ring

lemma symCnt_step (k : ℕ) (hk : 2 ≤ k) :
    symCnt (k + 1) + triangles k = symCnt k + triangles (k + 1) := by
  let q := (k - 2) / 6
  let r := (k - 2) % 6
  have hk' : k = 6*q + (r + 2) := by
    have := Nat.div_add_mod (k - 2) 6
    dsimp [q, r]; omega
  have hr : r < 6 := by dsimp [r]; exact Nat.mod_lt _ (by norm_num)
  interval_cases r
  · have h1 : k = 6*q+2 := by omega
    rw [h1, symCnt_step_r0 q, tri_step_r0 q]; omega
  · have h1 : k = 6*q+3 := by omega
    rw [h1, symCnt_step_r1 q, tri_step_r1 q]; omega
  · have h1 : k = 6*q+4 := by omega
    rw [h1, symCnt_step_r2 q, tri_step_r2 q]; omega
  · have h1 : k = 6*q+5 := by omega
    rw [h1, symCnt_step_r3 q, tri_step_r3 q]; omega
  · have h1 : k = 6*q+6 := by omega
    rw [h1, symCnt_step_r4 q, tri_step_r4 q]; omega
  · have h1 : k = 6*q+7 := by omega
    rw [h1, symCnt_step_r5 q, tri_step_r5 q]; omega

lemma triCount_eq_triangles (k : ℕ) : triCount k = triangles k := by
  rw [triCount_eq_symCnt]
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · simp [symCnt, triangles, iv, ivStep, ivs]
    · simp [symCnt, triangles, iv, ivStep, ivs]
  · have base : symCnt 2 = triangles 2 := by
      simp [symCnt, triangles, iv, ivStep, ivs]
    have hall : ∀ d : ℕ, symCnt (d + 2) = triangles (d + 2) := by
      intro d
      induction d with
      | zero => simpa using base
      | succ d ih =>
        have hs := symCnt_step (d + 2) (by omega)
        rw [ih] at hs
        have e : d + 1 + 2 = (d + 2) + 1 := by omega
        rw [e]
        omega
    have hk2 : k = (k - 2) + 2 := by omega
    rw [hk2]
    exact hall (k - 2)

theorem planar_list_counts :
    (∀ k : ℕ, (pref k).card = k) ∧
    (∀ k : ℕ, Finset.sum Finset.univ (fun c : Fin 3 => famLen k c) = k) ∧
    (∀ k : ℕ, 2 ≤ k → Finset.sum Finset.univ (fun c : Fin 3 => (iv k c).1) = 1 - (k : ℤ) / 2) ∧
    (∀ k : ℕ, triCount k = triangles k) ∧
    (∀ k : ℕ, binomB 2 k + excess 2 k = k * (k - 1) / 2 + triangles k + k) ∧
    (∀ k : ℕ, pref k ⊆ pref (k + 1)) ∧
    (∀ k : ℕ, ∀ c : Fin 3, famLen k c ≤ k) ∧
    (∀ k : ℕ, ∀ c c' : Fin 3, famLen k c ≤ famLen k c' + 1) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ c : Fin 3, famLen k c = 0 ∨ ((iv k c).1 ≤ 0 ∧ 0 ≤ (iv k c).2)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ c : Fin 3, (iv k c).1 ≤ 0) := by
  refine ⟨card_pref, ?_, ?_, triCount_eq_triangles, binom_excess, pref_subset,
    famLen_le, famLen_close, famLen_straddle, left_nonpos⟩
  · intro k
    simpa using sum_famLen k
  · intro k hk
    simpa using sum_left k hk

end GmmUniversal
