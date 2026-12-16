module

public import Lemmas.Planar.CrossAux

@[expose] public section

set_option autoImplicit false

namespace GmmUniversal

noncomputable def crossA : ℝ := (1 - (9 / 50) ^ 2) * (1 - (9 / 50) ^ 2 / 2)
noncomputable def crossC0 : ℝ := crossA - 3 * (2 / 799) - 2 * (3 / 10 + 1 / 6)

lemma crossC0_pos : 0 < crossC0 := by
  unfold crossC0 crossA
  norm_num

lemma psiR_le_neg_crossA {u : ℝ} (hu : |u| ≤ 9 / 50) : psiR u ≤ -crossA := by
  have hu2 : u ^ 2 ≤ (9 / 50) ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg u, hu]
  have hb2lt : (9 / 50 : ℝ) ^ 2 < 1 := by norm_num
  have hcoef : u ^ 2 - 1 ≤ -(1 - (9 / 50) ^ 2) := by linarith
  have hcoef_nonpos : u ^ 2 - 1 ≤ 0 := by linarith
  have hgmin_le : 1 - (9 / 50) ^ 2 / 2 ≤ gf u := by
    have h1 : 1 - u ^ 2 / 2 ≤ Real.exp (-(u ^ 2 / 2)) := by
      have h := Real.add_one_le_exp (-(u ^ 2 / 2))
      linarith
    have h2 : 1 - (9 / 50) ^ 2 / 2 ≤ 1 - u ^ 2 / 2 := by linarith
    have hgoal : Real.exp (-(u ^ 2) / 2) = Real.exp (-(u ^ 2 / 2)) := by congr 1; ring
    rw [gf, hgoal]
    linarith
  have hgmin_nonneg : (0 : ℝ) ≤ 1 - (9 / 50) ^ 2 / 2 := by norm_num
  have hstep1 : (u ^ 2 - 1) * gf u ≤ (u ^ 2 - 1) * (1 - (9 / 50) ^ 2 / 2) :=
    mul_le_mul_of_nonpos_left hgmin_le hcoef_nonpos
  have hstep2 : (u ^ 2 - 1) * (1 - (9 / 50) ^ 2 / 2) ≤
      -(1 - (9 / 50) ^ 2) * (1 - (9 / 50) ^ 2 / 2) :=
    mul_le_mul_of_nonneg_right hcoef hgmin_nonneg
  have hval : -crossA = -(1 - (9 / 50) ^ 2) * (1 - (9 / 50) ^ 2 / 2) := by
    unfold crossA; ring
  unfold psiR
  linarith

lemma psiR_third_near_subset_le {d : ℝ} (hd : |d| ≤ 9 / 25)
    (T : Finset ℤ) (hT : ∀ m ∈ T, m = 0 ∨ m = 1) :
    ∑ m ∈ T, psiR (-L0 / 2 + d + L0 * (m : ℝ)) ≤ 3 / 10 + 1 / 6 := by
  have hsub : T ⊆ ({0, 1} : Finset ℤ) := by
    intro m hm
    have h := hT m hm
    simp [h]
  have hnonneg : ∀ m ∈ ({0, 1} : Finset ℤ),
      0 ≤ psiR (-L0 / 2 + d + L0 * (m : ℝ)) := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · have hge := near_left_abs_ge d hd
      have ht : -L0 / 2 + d + L0 * (((0 : ℤ) : ℝ)) = -L0 / 2 + d := by norm_num
      rw [ht]
      exact psiR_nonneg_of_abs_ge_one (by linarith)
    · have hge := near_right_abs_ge d hd
      have ht : -L0 / 2 + d + L0 * (((1 : ℤ) : ℝ)) = L0 / 2 + d := by push_cast; ring
      rw [ht]
      exact psiR_nonneg_of_abs_ge_one (by linarith)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (by intro x hx hxnot; exact hnonneg x hx)
  have hsum01 : ∑ m ∈ ({0, 1} : Finset ℤ), psiR (-L0 / 2 + d + L0 * (m : ℝ)) =
      psiR (-L0 / 2 + d) + psiR (L0 / 2 + d) := by
    rw [Finset.sum_pair (by norm_num : (0 : ℤ) ≠ 1)]
    have h0 : -L0 / 2 + d + L0 * (((0 : ℤ) : ℝ)) = -L0 / 2 + d := by norm_num
    have h1 : -L0 / 2 + d + L0 * (((1 : ℤ) : ℝ)) = L0 / 2 + d := by push_cast; ring
    rw [h0, h1]
  linarith [hle, hsum01, psiR_near_sum_le hd]

lemma qR_third_near_subset_le {d : ℝ} (hd : |d| ≤ 9 / 25)
    (T : Finset ℤ) (hT : ∀ m ∈ T, m = 0 ∨ m = 1) :
    |∑ m ∈ T, qR (-L0 / 2 + d + L0 * (m : ℝ))| ≤ 153 / 1000 := by
  have hsub : T ⊆ ({0, 1} : Finset ℤ) := by
    intro m hm
    have h := hT m hm
    simp [h]
  by_cases h0 : (0 : ℤ) ∈ T
  · by_cases h1 : (1 : ℤ) ∈ T
    · have hTeq : T = ({0, 1} : Finset ℤ) := by
        apply Finset.Subset.antisymm hsub
        intro m hm
        simp at hm
        rcases hm with rfl | rfl <;> assumption
      rw [hTeq, Finset.sum_pair (by norm_num : (0 : ℤ) ≠ 1)]
      have h0' : -L0 / 2 + d + L0 * (((0 : ℤ) : ℝ)) = -L0 / 2 + d := by norm_num
      have h1' : -L0 / 2 + d + L0 * (((1 : ℤ) : ℝ)) = L0 / 2 + d := by push_cast; ring
      rw [h0', h1']
      exact qR_near_sum_le hd
    · have hTeq : T = ({(0 : ℤ)}) := by
        apply Finset.Subset.antisymm
        · intro m hm
          have hm' := hsub hm
          simp at hm'
          rcases hm' with rfl | rfl
          · simp
          · exfalso
            exact h1 (by simpa using hm)
        · intro m hm
          simp at hm
          subst m
          exact h0
      rw [hTeq, Finset.sum_singleton]
      have h0' : -L0 / 2 + d + L0 * (((0 : ℤ) : ℝ)) = -L0 / 2 + d := by norm_num
      rw [h0']
      exact qR_abs_le_117 (near_left_abs_ge d hd)
  · by_cases h1 : (1 : ℤ) ∈ T
    · have hTeq : T = ({(1 : ℤ)}) := by
        apply Finset.Subset.antisymm
        · intro m hm
          have hm' := hsub hm
          simp at hm'
          rcases hm' with rfl | rfl
          · exfalso
            exact h0 (by simpa using hm)
          · simp
        · intro m hm
          simp at hm
          subst m
          exact h1
      rw [hTeq, Finset.sum_singleton]
      have h1' : -L0 / 2 + d + L0 * (((1 : ℤ) : ℝ)) = L0 / 2 + d := by push_cast; ring
      rw [h1']
      exact qR_abs_le_117 (near_right_abs_ge d hd)
    · have hsum0 : ∑ m ∈ T, qR (-L0 / 2 + d + L0 * (m : ℝ)) = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        have hm' := hsub hm
        simp at hm'
        rcases hm' with rfl | rfl
        · exact absurd hm h0
        · exact absurd hm h1
      rw [hsum0, abs_zero]
      norm_num

lemma same_fam_tail_abs {k : ℕ} {c : Fin 3} {i : ℤ} {x : Vec 2} {u : ℝ}
    (hres : ridgeRes c i x = u) (hu : |u| ≤ 1) :
    ∑ l ∈ (ivs k c).filter (fun l => l ≠ i), |psiR (ridgeRes c l x)| ≤ 2 / 799 := by
  let Sc : Finset ℤ := (ivs k c).filter (fun l => l ≠ i)
  let g : ℤ → ℤ := fun l => i - l
  let T : Finset ℤ := Sc.image g
  change ∑ l ∈ Sc, |psiR (ridgeRes c l x)| ≤ 2 / 799
  have hinj : Set.InjOn g (Sc : Set ℤ) := by
    intro a ha b hb h
    dsimp [g] at h
    omega
  have hsum : ∑ l ∈ Sc, |psiR (ridgeRes c l x)| =
      ∑ m ∈ T, |psiR (u + L0 * (m : ℝ))| := by
    calc ∑ l ∈ Sc, |psiR (ridgeRes c l x)|
        = ∑ l ∈ Sc, |psiR (u + L0 * ((g l : ℤ) : ℝ))| := by
          refine Finset.sum_congr rfl ?_
          intro l hl
          rw [ridgeRes_same_family, hres]
      _ = ∑ m ∈ Sc.image g, |psiR (u + L0 * (m : ℝ))| :=
          (Finset.sum_image (s := Sc) (g := g) (f := fun m : ℤ => |psiR (u + L0 * (m : ℝ))|) hinj).symm
      _ = ∑ m ∈ T, |psiR (u + L0 * (m : ℝ))| := by rfl
  have h0 : (0 : ℤ) ∉ T := by
    intro hmem
    simp only [T, Sc, Finset.mem_image, Finset.mem_filter] at hmem
    obtain ⟨l, ⟨hliv, hlne⟩, hlg⟩ := hmem
    dsimp [g] at hlg
    omega
  have htail := psi_q_tail_sums.1 u hu T h0
  calc ∑ l ∈ Sc, |psiR (ridgeRes c l x)|
      = ∑ m ∈ T, |psiR (u + L0 * (m : ℝ))| := hsum
    _ = ∑ m ∈ T, |(u + L0 * (m : ℝ)) ^ 2 - 1| * gf (u + L0 * (m : ℝ)) := by
        refine Finset.sum_congr rfl ?_
        intro m hm
        unfold psiR
        rw [abs_mul, abs_of_pos (show 0 < gf (u + L0 * (m : ℝ)) from Real.exp_pos _)]
    _ ≤ 2 / 799 := htail.1

lemma same_fam_tail_sum_le {k : ℕ} {c : Fin 3} {i : ℤ} {x : Vec 2} {u : ℝ}
    (hres : ridgeRes c i x = u) (hu : |u| ≤ 1) :
    ∑ l ∈ (ivs k c).filter (fun l => l ≠ i), psiR (ridgeRes c l x) ≤ 2 / 799 := by
  calc ∑ l ∈ (ivs k c).filter (fun l => l ≠ i), psiR (ridgeRes c l x)
      ≤ ∑ l ∈ (ivs k c).filter (fun l => l ≠ i), |psiR (ridgeRes c l x)| :=
        Finset.sum_le_sum (fun l hl => le_abs_self _)
    _ ≤ 2 / 799 := same_fam_tail_abs hres hu

lemma third_tail_abs {k : ℕ} {c c' c'' : Fin 3} (hc : c ≠ c') (h1 : c'' ≠ c) (h2 : c'' ≠ c')
    (i j : ℤ) {x : Vec 2} {u v : ℝ}
    (huc : ridgeRes c i x = u) (hvc : ridgeRes c' j x = v)
    (hd : |-(u + v)| ≤ 9 / 25) :
    ∑ l ∈ (ivs k c'').filter (fun l => ¬ (-(i + j + l) = 0 ∨ -(i + j + l) = 1)),
      |psiR (ridgeRes c'' l x)| ≤ 2 / 799 := by
  let Sc : Finset ℤ := (ivs k c'').filter (fun l => ¬ (-(i + j + l) = 0 ∨ -(i + j + l) = 1))
  let g : ℤ → ℤ := fun l => -(i + j + l)
  let T : Finset ℤ := Sc.image g
  change ∑ l ∈ Sc, |psiR (ridgeRes c'' l x)| ≤ 2 / 799
  have hinj : Set.InjOn g (Sc : Set ℤ) := by
    intro a ha b hb h
    dsimp [g] at h
    omega
  have hsum : ∑ l ∈ Sc, |psiR (ridgeRes c'' l x)| =
      ∑ m ∈ T, |psiR (-L0 / 2 + (-(u + v)) + L0 * (m : ℝ))| := by
    calc ∑ l ∈ Sc, |psiR (ridgeRes c'' l x)|
        = ∑ l ∈ Sc, |psiR (-L0 / 2 + (-(u + v)) + L0 * ((g l : ℤ) : ℝ))| := by
          refine Finset.sum_congr rfl ?_
          intro l hl
          have hres := third_res_eq hc h1 h2 i j l x u v huc hvc
          rw [hres]
          have heq : -L0 * (((i + j + l : ℤ) : ℝ) + 1 / 2) - (u + v) =
              -L0 / 2 + (-(u + v)) + L0 * ((g l : ℤ) : ℝ) := by
            dsimp [g]
            push_cast
            ring
          rw [heq]
      _ = ∑ m ∈ Sc.image g, |psiR (-L0 / 2 + (-(u + v)) + L0 * (m : ℝ))| :=
          (Finset.sum_image (s := Sc) (g := g) (f := fun m : ℤ => |psiR (-L0 / 2 + (-(u + v)) + L0 * (m : ℝ))|) hinj).symm
      _ = ∑ m ∈ T, |psiR (-L0 / 2 + (-(u + v)) + L0 * (m : ℝ))| := by rfl
  have h0 : (0 : ℤ) ∉ T := by
    intro hmem
    simp only [T, Sc, Finset.mem_image, Finset.mem_filter] at hmem
    obtain ⟨l, ⟨hliv, hlnot⟩, hlg⟩ := hmem
    dsimp [g] at hlg
    exact hlnot (Or.inl hlg)
  have h1T : (1 : ℤ) ∉ T := by
    intro hmem
    simp only [T, Sc, Finset.mem_image, Finset.mem_filter] at hmem
    obtain ⟨l, ⟨hliv, hlnot⟩, hlg⟩ := hmem
    dsimp [g] at hlg
    exact hlnot (Or.inr hlg)
  have htail := psi_q_tail_sums.2 (-(u + v)) hd T h0 h1T
  calc ∑ l ∈ Sc, |psiR (ridgeRes c'' l x)|
      = ∑ m ∈ T, |psiR (-L0 / 2 + (-(u + v)) + L0 * (m : ℝ))| := hsum
    _ = ∑ m ∈ T, |(-L0 / 2 + (-(u + v)) + L0 * (m : ℝ)) ^ 2 - 1| *
          gf (-L0 / 2 + (-(u + v)) + L0 * (m : ℝ)) := by
        refine Finset.sum_congr rfl ?_
        intro m hm
        unfold psiR
        rw [abs_mul, abs_of_pos (show 0 < gf (-L0 / 2 + (-(u + v)) + L0 * (m : ℝ)) from Real.exp_pos _)]
    _ ≤ 2 / 799 := htail.1

lemma third_tail_sum_le {k : ℕ} {c c' c'' : Fin 3} (hc : c ≠ c') (h1 : c'' ≠ c) (h2 : c'' ≠ c')
    (i j : ℤ) {x : Vec 2} {u v : ℝ}
    (huc : ridgeRes c i x = u) (hvc : ridgeRes c' j x = v)
    (hd : |-(u + v)| ≤ 9 / 25) :
    ∑ l ∈ (ivs k c'').filter (fun l => ¬ (-(i + j + l) = 0 ∨ -(i + j + l) = 1)),
      psiR (ridgeRes c'' l x) ≤ 2 / 799 := by
  calc ∑ l ∈ (ivs k c'').filter (fun l => ¬ (-(i + j + l) = 0 ∨ -(i + j + l) = 1)),
          psiR (ridgeRes c'' l x)
      ≤ ∑ l ∈ (ivs k c'').filter (fun l => ¬ (-(i + j + l) = 0 ∨ -(i + j + l) = 1)),
          |psiR (ridgeRes c'' l x)| := Finset.sum_le_sum (fun l hl => le_abs_self _)
    _ ≤ 2 / 799 := third_tail_abs hc h1 h2 i j huc hvc hd

lemma family_sum_bound_c {k : ℕ} {c : Fin 3} {i : ℤ} {x : Vec 2} {u : ℝ}
    (hi : i ∈ ivs k c) (hres : ridgeRes c i x = u) (hu : |u| ≤ 9 / 50) :
    ∑ l ∈ ivs k c, psiR (ridgeRes c l x) ≤ -crossA + 2 / 799 := by
  let f : ℤ → ℝ := fun l => psiR (ridgeRes c l x)
  have hsplit : ∑ l ∈ ivs k c, f l =
      f i + ∑ l ∈ (ivs k c).filter (fun l => l ≠ i), f l := by
    have h := Finset.sum_filter_add_sum_filter_not (s := ivs k c) (p := fun l => l = i) (f := f)
    have hfilt : (ivs k c).filter (fun l => l = i) = {i} := by
      rw [Finset.filter_eq']
      simp [hi]
    rw [← h, hfilt, Finset.sum_singleton]
  have hf_i : f i = psiR u := by dsimp [f]; rw [hres]
  have htail := same_fam_tail_sum_le (k := k) (c := c) (i := i) (x := x) (u := u)
    hres (by linarith [hu])
  have hactive := psiR_le_neg_crossA hu
  have hmain : ∑ l ∈ ivs k c, psiR (ridgeRes c l x) =
      psiR u + ∑ l ∈ (ivs k c).filter (fun l => l ≠ i), psiR (ridgeRes c l x) := by
    have h1 : ∑ l ∈ ivs k c, psiR (ridgeRes c l x) = ∑ l ∈ ivs k c, f l := rfl
    have h2 : ∑ l ∈ (ivs k c).filter (fun l => l ≠ i), psiR (ridgeRes c l x) =
        ∑ l ∈ (ivs k c).filter (fun l => l ≠ i), f l := rfl
    rw [h1, h2, hsplit, hf_i]
  calc ∑ l ∈ ivs k c, psiR (ridgeRes c l x)
      = psiR u + ∑ l ∈ (ivs k c).filter (fun l => l ≠ i), psiR (ridgeRes c l x) := hmain
    _ ≤ -crossA + 2 / 799 := by linarith [hactive, htail]

lemma family_sum_bound_third {k : ℕ} {c c' c'' : Fin 3} (hc : c ≠ c')
    (h1 : c'' ≠ c) (h2 : c'' ≠ c') (i j : ℤ) {x : Vec 2} {u v : ℝ}
    (huc : ridgeRes c i x = u) (hvc : ridgeRes c' j x = v)
    (hu : |u| ≤ 9 / 50) (hv : |v| ≤ 9 / 50) :
    ∑ l ∈ ivs k c'', psiR (ridgeRes c'' l x) ≤ (3 / 10 + 1 / 6) + 2 / 799 := by
  let d : ℝ := -(u + v)
  have hd : |d| ≤ 9 / 25 := by
    have hle : |d| ≤ |u| + |v| := by
      dsimp [d]
      rw [abs_neg]
      exact abs_add_le u v
    linarith
  let f : ℤ → ℝ := fun l => psiR (ridgeRes c'' l x)
  let nearP : ℤ → Prop := fun l => (-(i + j + l) = 0 ∨ -(i + j + l) = 1)
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := ivs k c'') (p := nearP) (f := f)
  have hnearL : ∑ l ∈ (ivs k c'').filter nearP, f l ≤ 3 / 10 + 1 / 6 := by
    let Tn : Finset ℤ := ((ivs k c'').filter nearP).image (fun l : ℤ => -(i + j + l))
    have hinj : Set.InjOn (fun l : ℤ => -(i + j + l)) (((ivs k c'').filter nearP) : Set ℤ) := by
      intro a ha b hb h
      dsimp at h
      omega
    have hsum : ∑ l ∈ (ivs k c'').filter nearP, f l =
        ∑ m ∈ Tn, psiR (-L0 / 2 + d + L0 * (m : ℝ)) := by
      calc ∑ l ∈ (ivs k c'').filter nearP, f l
          = ∑ l ∈ (ivs k c'').filter nearP,
              psiR (-L0 / 2 + d + L0 * (((fun l : ℤ => -(i + j + l)) l : ℤ) : ℝ)) := by
            refine Finset.sum_congr rfl ?_
            intro l hl
            dsimp [f]
            have hres := third_res_eq hc h1 h2 i j l x u v huc hvc
            rw [hres]
            have heq : -L0 * (((i + j + l : ℤ) : ℝ) + 1 / 2) - (u + v) =
                -L0 / 2 + d + L0 * (((-(i + j + l) : ℤ) : ℝ)) := by
              dsimp [d]
              push_cast
              ring
            rw [heq]
        _ = ∑ m ∈ ((ivs k c'').filter nearP).image (fun l : ℤ => -(i + j + l)),
              psiR (-L0 / 2 + d + L0 * (m : ℝ)) :=
            (Finset.sum_image (s := (ivs k c'').filter nearP)
              (g := fun l : ℤ => -(i + j + l))
              (f := fun m : ℤ => psiR (-L0 / 2 + d + L0 * (m : ℝ))) hinj).symm
        _ = ∑ m ∈ Tn, psiR (-L0 / 2 + d + L0 * (m : ℝ)) := by rfl
    have hTm : ∀ m ∈ Tn, m = 0 ∨ m = 1 := by
      intro m hm
      simp only [Tn, Finset.mem_image, Finset.mem_filter] at hm
      obtain ⟨l, ⟨hliv, hlp⟩, rfl⟩ := hm
      exact hlp
    have hle := psiR_third_near_subset_le hd Tn hTm
    rw [hsum]
    exact hle
  have htailL : ∑ l ∈ (ivs k c'').filter (fun l => ¬ nearP l), f l ≤ 2 / 799 := by
    have htriangle : ∑ l ∈ (ivs k c'').filter (fun l => ¬ nearP l), f l ≤
        ∑ l ∈ (ivs k c'').filter (fun l => ¬ nearP l), |f l| :=
      Finset.sum_le_sum (fun l hl => le_abs_self _)
    have habs : ∑ l ∈ (ivs k c'').filter (fun l => ¬ nearP l), |f l| ≤ 2 / 799 := by
      exact third_tail_abs (k := k) hc h1 h2 i j huc hvc hd
    linarith
  have htotal : ∑ l ∈ ivs k c'', psiR (ridgeRes c'' l x) =
      ∑ l ∈ (ivs k c'').filter nearP, f l + ∑ l ∈ (ivs k c'').filter (fun l => ¬ nearP l), f l := by
    rw [← hsplit]
  calc ∑ l ∈ ivs k c'', psiR (ridgeRes c'' l x)
      = ∑ l ∈ (ivs k c'').filter nearP, f l +
          ∑ l ∈ (ivs k c'').filter (fun l => ¬ nearP l), f l := htotal
    _ ≤ (3 / 10 + 1 / 6) + 2 / 799 := by linarith [hnearL, htailL]

end GmmUniversal
