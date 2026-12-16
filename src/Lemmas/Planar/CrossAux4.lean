module

public import Lemmas.Planar.CrossAux3

@[expose] public section

set_option autoImplicit false

namespace GmmUniversal

noncomputable def crossLin {c c' : Fin 3} {i j : ℤ} (ch : CrossChart c c' i j) :
    Vec 2 →L[ℝ] Vec 2 := by
  classical
  let L : Vec 2 →ₗ[ℝ] Vec 2 := {
    toFun := fun q => q 0 • (ch.pu - ch.p00) + q 1 • (ch.pv - ch.p00)
    map_add' := by
      intro a b
      ext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul]
      ring
    map_smul' := by
      intro r a
      ext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_assoc, RingHom.id_apply]
      try ring
    }
  exact L.toContinuousLinearMap

lemma crossLin_apply {c c' : Fin 3} {i j : ℤ} (ch : CrossChart c c' i j) (q : Vec 2) :
    crossLin ch q = q 0 • (ch.pu - ch.p00) + q 1 • (ch.pv - ch.p00) := by rfl

lemma crossLin_res_c {c c' : Fin 3} {i j : ℤ} (ch : CrossChart c c' i j) (q : Vec 2) :
    dot2 (dirn c) (crossLin ch q) = q 0 := by
  rw [crossLin_apply, dot2_add_right, dot2_smul_right, dot2_smul_right]
  have h1 : dot2 (dirn c) (ch.pu - ch.p00) = 1 := by
    rw [dot2_sub_right]
    have hpu : dot2 (dirn c) ch.pu = ridgeOff c i + 1 := dot2_of_res_one ch.h10c
    have h00 : dot2 (dirn c) ch.p00 = ridgeOff c i := dot2_of_res_zero ch.h00c
    linarith
  have h2 : dot2 (dirn c) (ch.pv - ch.p00) = 0 := by
    rw [dot2_sub_right]
    have hpv : dot2 (dirn c) ch.pv = ridgeOff c i := dot2_of_res_zero ch.h01c
    have h00 : dot2 (dirn c) ch.p00 = ridgeOff c i := dot2_of_res_zero ch.h00c
    linarith
  rw [h1, h2]
  ring

lemma crossLin_res_c' {c c' : Fin 3} {i j : ℤ} (ch : CrossChart c c' i j) (q : Vec 2) :
    dot2 (dirn c') (crossLin ch q) = q 1 := by
  rw [crossLin_apply, dot2_add_right, dot2_smul_right, dot2_smul_right]
  have h1 : dot2 (dirn c') (ch.pu - ch.p00) = 0 := by
    rw [dot2_sub_right]
    have hpu : dot2 (dirn c') ch.pu = ridgeOff c' j := dot2_of_res_zero ch.h10c'
    have h00 : dot2 (dirn c') ch.p00 = ridgeOff c' j := dot2_of_res_zero ch.h00c'
    linarith
  have h2 : dot2 (dirn c') (ch.pv - ch.p00) = 1 := by
    rw [dot2_sub_right]
    have hpv : dot2 (dirn c') ch.pv = ridgeOff c' j + 1 := dot2_of_res_one ch.h01c'
    have h00 : dot2 (dirn c') ch.p00 = ridgeOff c' j := dot2_of_res_zero ch.h00c'
    linarith
  rw [h1, h2]
  ring

lemma chart_hasFDerivAt {c c' : Fin 3} {i j : ℤ} (ch : CrossChart c c' i j) (y : Vec 2) :
    HasFDerivAt ch.pt (crossLin ch) y := by
  have h := (crossLin ch).hasFDerivAt (x := y)
  have h2 := h.const_add ch.p00
  convert h2 using 1
  funext z
  simp [CrossChart.pt, crossLin_apply, add_assoc]

lemma chart_pt_contDiff {c c' : Fin 3} {i j : ℤ} (ch : CrossChart c c' i j) :
    ContDiff ℝ 2 ch.pt := by
  have hlin : ContDiff ℝ 2 (fun y : Vec 2 => crossLin ch y) := (crossLin ch).contDiff
  have hconst : ContDiff ℝ 2 (fun _ : Vec 2 => ch.p00) := contDiff_const
  have h := hconst.add hlin
  convert h using 1
  funext y
  simp [CrossChart.pt, crossLin_apply, add_assoc]

lemma ridgeSum_comp_hasFDerivAt {k : ℕ} {c c' : Fin 3} {i j : ℤ}
    (ch : CrossChart c c' i j) (y : Vec 2) :
    HasFDerivAt (fun y => ridgeSum k (ch.pt y))
      ((fderiv ℝ (ridgeSum k) (ch.pt y)).comp (crossLin ch)) y := by
  have h1 : HasFDerivAt (ridgeSum k) (fderiv ℝ (ridgeSum k) (ch.pt y)) (ch.pt y) :=
    ((ridgeSum_contDiff k).differentiable (by norm_num) (ch.pt y)).hasFDerivAt
  exact h1.comp y (chart_hasFDerivAt ch y)

lemma ridgeSum_comp_fderiv_apply {k : ℕ} {c c' : Fin 3} {i j : ℤ}
    (ch : CrossChart c c' i j) (y q : Vec 2) :
    fderiv ℝ (fun y => ridgeSum k (ch.pt y)) y q =
      fderiv ℝ (ridgeSum k) (ch.pt y) (crossLin ch q) := by
  rw [(ridgeSum_comp_hasFDerivAt (k := k) ch y).fderiv]
  simp [ContinuousLinearMap.comp_apply]

lemma ridgeSum_comp_contDiff {k : ℕ} {c c' : Fin 3} {i j : ℤ}
    (ch : CrossChart c c' i j) :
    ContDiff ℝ 2 (fun y => ridgeSum k (ch.pt y)) :=
  (ridgeSum_contDiff k).comp (chart_pt_contDiff ch)

lemma same_fam_tail_q_abs {k : ℕ} {c : Fin 3} {i : ℤ} {x : Vec 2} {u : ℝ}
    (hres : ridgeRes c i x = u) (hu : |u| ≤ 1) :
    ∑ l ∈ (ivs k c).filter (fun l => l ≠ i), |qR (ridgeRes c l x)| ≤ 5 / 8789 := by
  let Sc : Finset ℤ := (ivs k c).filter (fun l => l ≠ i)
  let g : ℤ → ℤ := fun l => i - l
  let T : Finset ℤ := Sc.image g
  change ∑ l ∈ Sc, |qR (ridgeRes c l x)| ≤ 5 / 8789
  have hinj : Set.InjOn g (Sc : Set ℤ) := by
    intro a ha b hb h
    dsimp [g] at h
    omega
  have hsum : ∑ l ∈ Sc, |qR (ridgeRes c l x)| =
      ∑ m ∈ T, |qR (u + L0 * (m : ℝ))| := by
    calc ∑ l ∈ Sc, |qR (ridgeRes c l x)|
        = ∑ l ∈ Sc, |qR (u + L0 * ((g l : ℤ) : ℝ))| := by
          refine Finset.sum_congr rfl ?_
          intro l hl
          rw [ridgeRes_same_family, hres]
      _ = ∑ m ∈ Sc.image g, |qR (u + L0 * (m : ℝ))| :=
          (Finset.sum_image (s := Sc) (g := g) (f := fun m : ℤ => |qR (u + L0 * (m : ℝ))|) hinj).symm
      _ = ∑ m ∈ T, |qR (u + L0 * (m : ℝ))| := by rfl
  have h0 : (0 : ℤ) ∉ T := by
    intro hmem
    simp only [T, Sc, Finset.mem_image, Finset.mem_filter] at hmem
    obtain ⟨l, ⟨hliv, hlne⟩, hlg⟩ := hmem
    dsimp [g] at hlg
    omega
  have htail := psi_q_tail_sums.1 u hu T h0
  calc ∑ l ∈ Sc, |qR (ridgeRes c l x)|
      = ∑ m ∈ T, |qR (u + L0 * (m : ℝ))| := hsum
    _ = ∑ m ∈ T, |(u + L0 * (m : ℝ)) * gf (u + L0 * (m : ℝ))| := by
        refine Finset.sum_congr rfl ?_
        intro m hm
        unfold qR
        rfl
    _ ≤ 5 / 8789 := htail.2

lemma same_fam_tail_q_sum_le {k : ℕ} {c : Fin 3} {i : ℤ} {x : Vec 2} {u : ℝ}
    (hres : ridgeRes c i x = u) (hu : |u| ≤ 1) :
    ∑ l ∈ (ivs k c).filter (fun l => l ≠ i), qR (ridgeRes c l x) ≤ 5 / 8789 := by
  calc ∑ l ∈ (ivs k c).filter (fun l => l ≠ i), qR (ridgeRes c l x)
      ≤ ∑ l ∈ (ivs k c).filter (fun l => l ≠ i), |qR (ridgeRes c l x)| :=
        Finset.sum_le_sum (fun l hl => le_abs_self _)
    _ ≤ 5 / 8789 := same_fam_tail_q_abs hres hu

lemma third_tail_q_abs {k : ℕ} {c c' c'' : Fin 3} (hc : c ≠ c') (h1 : c'' ≠ c) (h2 : c'' ≠ c')
    (i j : ℤ) {x : Vec 2} {u v : ℝ}
    (huc : ridgeRes c i x = u) (hvc : ridgeRes c' j x = v)
    (hd : |-(u + v)| ≤ 9 / 25) :
    ∑ l ∈ (ivs k c'').filter (fun l => ¬ (-(i + j + l) = 0 ∨ -(i + j + l) = 1)),
      |qR (ridgeRes c'' l x)| ≤ 5 / 8789 := by
  let Sc : Finset ℤ := (ivs k c'').filter (fun l => ¬ (-(i + j + l) = 0 ∨ -(i + j + l) = 1))
  let g : ℤ → ℤ := fun l => -(i + j + l)
  let T : Finset ℤ := Sc.image g
  change ∑ l ∈ Sc, |qR (ridgeRes c'' l x)| ≤ 5 / 8789
  have hinj : Set.InjOn g (Sc : Set ℤ) := by
    intro a ha b hb h
    dsimp [g] at h
    omega
  have hsum : ∑ l ∈ Sc, |qR (ridgeRes c'' l x)| =
      ∑ m ∈ T, |qR (-L0 / 2 + (-(u + v)) + L0 * (m : ℝ))| := by
    calc ∑ l ∈ Sc, |qR (ridgeRes c'' l x)|
        = ∑ l ∈ Sc, |qR (-L0 / 2 + (-(u + v)) + L0 * ((g l : ℤ) : ℝ))| := by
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
      _ = ∑ m ∈ Sc.image g, |qR (-L0 / 2 + (-(u + v)) + L0 * (m : ℝ))| :=
          (Finset.sum_image (s := Sc) (g := g) (f := fun m : ℤ => |qR (-L0 / 2 + (-(u + v)) + L0 * (m : ℝ))|) hinj).symm
      _ = ∑ m ∈ T, |qR (-L0 / 2 + (-(u + v)) + L0 * (m : ℝ))| := by rfl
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
  calc ∑ l ∈ Sc, |qR (ridgeRes c'' l x)|
      = ∑ m ∈ T, |qR (-L0 / 2 + (-(u + v)) + L0 * (m : ℝ))| := hsum
    _ = ∑ m ∈ T, |(-L0 / 2 + (-(u + v)) + L0 * (m : ℝ)) *
          gf (-L0 / 2 + (-(u + v)) + L0 * (m : ℝ))| := by
        refine Finset.sum_congr rfl ?_
        intro m hm
        unfold qR
        rfl
    _ ≤ 5 / 8789 := htail.2

lemma third_tail_q_sum_le {k : ℕ} {c c' c'' : Fin 3} (hc : c ≠ c') (h1 : c'' ≠ c) (h2 : c'' ≠ c')
    (i j : ℤ) {x : Vec 2} {u v : ℝ}
    (huc : ridgeRes c i x = u) (hvc : ridgeRes c' j x = v)
    (hd : |-(u + v)| ≤ 9 / 25) :
    ∑ l ∈ (ivs k c'').filter (fun l => ¬ (-(i + j + l) = 0 ∨ -(i + j + l) = 1)),
      qR (ridgeRes c'' l x) ≤ 5 / 8789 := by
  calc ∑ l ∈ (ivs k c'').filter (fun l => ¬ (-(i + j + l) = 0 ∨ -(i + j + l) = 1)),
          qR (ridgeRes c'' l x)
      ≤ ∑ l ∈ (ivs k c'').filter (fun l => ¬ (-(i + j + l) = 0 ∨ -(i + j + l) = 1)),
          |qR (ridgeRes c'' l x)| := Finset.sum_le_sum (fun l hl => le_abs_self _)
    _ ≤ 5 / 8789 := third_tail_q_abs hc h1 h2 i j huc hvc hd

lemma third_sum_q_bound {k : ℕ} {c c' c'' : Fin 3} (hc : c ≠ c')
    (h1 : c'' ≠ c) (h2 : c'' ≠ c') (i j : ℤ) {x : Vec 2} {u v : ℝ}
    (huc : ridgeRes c i x = u) (hvc : ridgeRes c' j x = v)
    (hu : |u| ≤ 9 / 50) (hv : |v| ≤ 9 / 50) :
    |∑ l ∈ ivs k c'', qR (ridgeRes c'' l x)| ≤ 153 / 1000 + 5 / 8789 := by
  let d : ℝ := -(u + v)
  have hd : |d| ≤ 9 / 25 := by
    have hle : |d| ≤ |u| + |v| := by
      dsimp [d]
      rw [abs_neg]
      exact abs_add_le u v
    linarith
  let f : ℤ → ℝ := fun l => qR (ridgeRes c'' l x)
  let nearP : ℤ → Prop := fun l => (-(i + j + l) = 0 ∨ -(i + j + l) = 1)
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := ivs k c'') (p := nearP) (f := f)
  have hnearL : |∑ l ∈ (ivs k c'').filter nearP, f l| ≤ 153 / 1000 := by
    let Tn : Finset ℤ := ((ivs k c'').filter nearP).image (fun l : ℤ => -(i + j + l))
    have hinj : Set.InjOn (fun l : ℤ => -(i + j + l)) (((ivs k c'').filter nearP) : Set ℤ) := by
      intro a ha b hb h
      dsimp at h
      omega
    have hsum : ∑ l ∈ (ivs k c'').filter nearP, f l =
        ∑ m ∈ Tn, qR (-L0 / 2 + d + L0 * (m : ℝ)) := by
      calc ∑ l ∈ (ivs k c'').filter nearP, f l
          = ∑ l ∈ (ivs k c'').filter nearP,
              qR (-L0 / 2 + d + L0 * (((fun l : ℤ => -(i + j + l)) l : ℤ) : ℝ)) := by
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
              qR (-L0 / 2 + d + L0 * (m : ℝ)) :=
            (Finset.sum_image (s := (ivs k c'').filter nearP)
              (g := fun l : ℤ => -(i + j + l))
              (f := fun m : ℤ => qR (-L0 / 2 + d + L0 * (m : ℝ))) hinj).symm
        _ = ∑ m ∈ Tn, qR (-L0 / 2 + d + L0 * (m : ℝ)) := by rfl
    have hTm : ∀ m ∈ Tn, m = 0 ∨ m = 1 := by
      intro m hm
      simp only [Tn, Finset.mem_image, Finset.mem_filter] at hm
      obtain ⟨l, ⟨hliv, hlp⟩, rfl⟩ := hm
      exact hlp
    rw [hsum]
    exact qR_third_near_subset_le hd Tn hTm
  have htailL : |∑ l ∈ (ivs k c'').filter (fun l => ¬ nearP l), f l| ≤ 5 / 8789 := by
    calc |∑ l ∈ (ivs k c'').filter (fun l => ¬ nearP l), f l|
        ≤ ∑ l ∈ (ivs k c'').filter (fun l => ¬ nearP l), |f l| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ 5 / 8789 := third_tail_q_abs hc h1 h2 i j huc hvc hd
  have htotal : ∑ l ∈ ivs k c'', qR (ridgeRes c'' l x) =
      ∑ l ∈ (ivs k c'').filter nearP, f l + ∑ l ∈ (ivs k c'').filter (fun l => ¬ nearP l), f l := by
    rw [← hsplit]
  rw [htotal]
  calc |∑ l ∈ (ivs k c'').filter nearP, f l +
          ∑ l ∈ (ivs k c'').filter (fun l => ¬ nearP l), f l|
      ≤ |∑ l ∈ (ivs k c'').filter nearP, f l| +
          |∑ l ∈ (ivs k c'').filter (fun l => ¬ nearP l), f l| := abs_add_le _ _
    _ ≤ 153 / 1000 + 5 / 8789 := by linarith [hnearL, htailL]

end GmmUniversal
