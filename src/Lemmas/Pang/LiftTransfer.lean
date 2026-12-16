module

public import Lemmas.Pang.LiftAnalytic
public import Lemmas.Pang.Basic
public import Mathlib

@[expose] public section

set_option autoImplicit false
open Set Filter
open scoped Topology

namespace GmmUniversal

noncomputable def diagScaleFun {s : ℕ} (a : ℝ) (x : Vec (s + 1)) : Vec (s + 1) :=
  fun i => (if i = 0 then a else 1) * x i

lemma diagScaleFun_add {s : ℕ} (a : ℝ) (x y : Vec (s + 1)) :
    diagScaleFun a (x + y) = diagScaleFun a x + diagScaleFun a y := by
  funext i; simp [diagScaleFun, mul_add]

lemma diagScaleFun_smul {s : ℕ} (a c : ℝ) (x : Vec (s + 1)) :
    diagScaleFun a (c • x) = c • diagScaleFun a x := by
  funext i; simp [diagScaleFun]; ring_nf

lemma diagScaleFun_inv_left {s : ℕ} (a : ℝ) (ha : a ≠ 0) (x : Vec (s + 1)) :
    diagScaleFun a (diagScaleFun a⁻¹ x) = x := by
  funext i
  by_cases hi : i = 0
  · subst hi; simp [diagScaleFun, ha]
  · simp [diagScaleFun, hi]

lemma diagScaleFun_inv_right {s : ℕ} (a : ℝ) (ha : a ≠ 0) (x : Vec (s + 1)) :
    diagScaleFun a⁻¹ (diagScaleFun a x) = x := by
  funext i
  by_cases hi : i = 0
  · subst hi; simp [diagScaleFun, ha]
  · simp [diagScaleFun, hi]

noncomputable def diagScaleLE {s : ℕ} (a : ℝ) (ha : a ≠ 0) :
    Vec (s + 1) ≃ₗ[ℝ] Vec (s + 1) :=
{ toFun := diagScaleFun a
  invFun := diagScaleFun a⁻¹
  map_add' := diagScaleFun_add a
  map_smul' := diagScaleFun_smul a
  left_inv := diagScaleFun_inv_right a ha
  right_inv := diagScaleFun_inv_left a ha }

noncomputable def diagScaleCLE {s : ℕ} (a : ℝ) (ha : a ≠ 0) :
    Vec (s + 1) ≃L[ℝ] Vec (s + 1) :=
  (diagScaleLE a ha).toContinuousLinearEquiv

lemma diagScaleCLE_apply {s : ℕ} (a : ℝ) (ha : a ≠ 0) (x : Vec (s + 1)) :
    diagScaleCLE (s := s) a ha x = diagScaleFun a x := rfl

lemma diagScaleCLE_symm_apply {s : ℕ} (a : ℝ) (ha : a ≠ 0) (x : Vec (s + 1)) :
    (diagScaleCLE (s := s) a ha).symm x = diagScaleFun a⁻¹ x := rfl

lemma liftTerm_sum_affine {s : ℕ} (g : ℕ → GaussianTerm s) (eps : ℝ) (heps : 0 < eps)
    (r k : ℕ) (u : Vec (s + 1)) :
    let a : ℝ := eps ^ (3 * r + 1)
    let L := diagScaleCLE (s := s) a (ne_of_gt (pow_pos heps _))
    let c : Vec (s + 1) := Fin.cons a (fun _ => 0)
    (∑ i ∈ Finset.range k, (liftTerm eps heps (g i) i).eval (c + L u)) =
      Sfun g eps r k u := by
  classical
  intro a L c
  have hx : c + L u = Fin.cons (a * (1 + u 0)) (tailVec u) := by
    funext i
    induction i using Fin.cases with
    | zero =>
        simp [c, L, diagScaleCLE_apply, diagScaleFun]
        ring
    | succ j =>
        have hne : j.succ ≠ (0 : Fin (s + 1)) := by simp
        simp [c, L, diagScaleCLE_apply, diagScaleFun, hne, tailVec]
  rw [hx]
  unfold Sfun
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [liftTerm_eval_cons eps heps (g i) i (a * (1 + u 0)) (tailVec u)]
  rfl

lemma S_mode_to_prefix_mode {s : ℕ} (g : ℕ → GaussianTerm s) (eps : ℝ) (heps : 0 < eps)
    (r k : ℕ) (u : Vec (s + 1))
    (hu : IsNondegMode (Sfun g eps r k) u) :
    IsNondegMode (fun x => ∑ i ∈ Finset.range k, (liftTerm eps heps (g i) i).eval x)
      (Fin.cons (eps ^ (3 * r + 1)) (fun _ => 0) +
        diagScaleCLE (s := s) (eps ^ (3 * r + 1)) (ne_of_gt (pow_pos heps _)) u) := by
  classical
  let a : ℝ := eps ^ (3 * r + 1)
  have ha : a ≠ 0 := ne_of_gt (pow_pos heps _)
  let L : Vec (s + 1) ≃L[ℝ] Vec (s + 1) := diagScaleCLE (s := s) a ha
  let c : Vec (s + 1) := Fin.cons a (fun _ => 0)
  have hpre := isNondegMode_affine_preimage L c (Sfun g eps r k) (S_contDiff2 g eps r k) hu
  have hfun : (fun x => Sfun g eps r k (L.symm (x - c))) =
      fun x => ∑ i ∈ Finset.range k, (liftTerm eps heps (g i) i).eval x := by
    funext x
    let u' : Vec (s + 1) := L.symm (x - c)
    have hx : x = c + L u' := by
      dsimp [u']
      rw [L.apply_symm_apply]
      abel
    calc Sfun g eps r k (L.symm (x - c))
        = Sfun g eps r k u' := by dsimp [u']
      _ = ∑ i ∈ Finset.range k, (liftTerm eps heps (g i) i).eval (c + L u') :=
          (liftTerm_sum_affine g eps heps r k u').symm
      _ = ∑ i ∈ Finset.range k, (liftTerm eps heps (g i) i).eval x := by
          rw [show c + L u' = x from hx.symm]
  rw [hfun] at hpre
  simpa [a, c, L] using hpre

end GmmUniversal
