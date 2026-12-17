/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Degree.Products
import Mathlib.Tactic

/-! # The degree spaces and the spectral projections -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Degree
open Finset Matrix ParticleLoss.Boson ParticleLoss.Okada ParticleLoss.Ladder ParticleLoss.Layers
open scoped ComplexConjugate
variable {q N n K j : ℕ}

theorem projected_lift (hq : 2 ≤ q) (hj : j ≤ n) (X : Endo q n) :
    part q (n+1) j (raiseBoth q n X) = raiseBoth q n (part q n j X) := by
  have he : raiseBoth q n X = ∑ i ∈ range (n+1), raiseBoth q n (part q n i X) := by
    rw [← map_sum,complete]
  have eig (i : ℕ) (hi : i ≤ n) : composite q (n+1) (raiseBoth q n (part q n i X)) =
      (value q (n+1) i : ℂ) • raiseBoth q n (part q n i X) := by
    rw [composite,LinearMap.comp_apply,lift_value _ (eigen hq hi _),map_smul]
  rw [he,map_sum,sum_eq_single j]
  · exact fixes hq (by omega) _ (eig j hj)
  · intro i hi hne
    have h := Nat.le_of_lt_succ (mem_range.mp hi)
    exact different hq (by omega) (by omega) (Ne.symm hne) _ (eig i h)
  · exact fun hnot => (hnot (mem_range.mpr (Nat.lt_succ_of_le hj))).elim

theorem extend_mem (hq : 2 ≤ q) (hj : j ≤ n) (X : Endo q n) :
    X ∈ LinearMap.range (extend q j n) ↔ ∀ i, j < i → i ≤ n → part q n i X = 0 := by
  induction n, hj using Nat.le_induction with
  | base => exact ⟨fun _ _ h e => (not_lt.mpr e h).elim,fun _ => ⟨_,same X⟩⟩
  | succ n hj ih =>
    constructor
    · rintro ⟨B,rfl⟩ i hi he
      rw [more hj]
      rcases he.eq_or_lt with rfl|lt
      · rw [highest]
        have hz : (∑ k ∈ range (n+1), part q (n+1) k (raiseBoth q n (extend q j n B))) =
            raiseBoth q n (extend q j n B) := by
          rw [sum_congr rfl (fun k hk => projected_lift hq
            (Nat.le_of_lt_succ (mem_range.mp hk)) _),← map_sum,complete]
        rw [hz,sub_self]
      · have hl := Nat.le_of_lt_succ lt
        rw [projected_lift hq hl,(ih _).mp ⟨B,rfl⟩ i hi hl,map_zero]
    · intro h
      have hc : contract q n X ∈ LinearMap.range (extend q j n) := by
        apply (ih _).mpr
        intro i hi he
        rw [← lower_contract hq he X (eigen hq he _),h i hi (by omega),map_zero]
      have ht := h (n+1) (by omega) le_rfl
      rw [highest,sub_eq_zero] at ht
      rw [ht]
      refine Submodule.sum_mem _ fun i hi => ?_
      have hl := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [lower hl]
      apply Submodule.smul_mem
      have hm : part q n i (contract q n X) ∈ LinearMap.range (extend q j n) := by
        apply (ih _).mpr
        intro k hk he
        rw [mutually hq he hl]
        split
        · subst k
          exact (ih _).mp hc i hk hl
        · rfl
      obtain ⟨B,hB⟩ := hm
      exact ⟨B,by rw [more hj,hB]⟩

/-- The first j+1 projections give exactly the operators of degree at most j. -/
theorem membership (hq : 2 ≤ q) (hj : j ≤ n) (X : Endo q n) :
    X ∈ degree q n j ↔ ∀ i, j < i → i ≤ n → part q n i X = 0 := by
  rw [range_eq hj,extend_mem hq hj]

/-- Every layer is the orthogonal difference of successive degrees. -/
theorem difference (hq : 2 ≤ q) (hj : j ≤ n) (X : Endo q n) :
    X ∈ LinearMap.range (part q n j) ↔
      X ∈ degree q n j ∧ ∀ i < j, ∀ Y ∈ degree q n i, hs Y X = 0 := by
  constructor
  · rintro ⟨Z,rfl⟩
    refine ⟨(membership hq hj _).mpr ?_,?_⟩
    · intro i hi he
      rw [mutually hq he hj,ite_eq_right (Ne.symm hi.ne)]
    · intro i hi Y hy
      have hz := (membership hq (hi.le.trans hj) _).mp hy j hi hj
      rw [← symmetry,← pairing hq hj Y _ (eigen hq hj Z),hz]
      simp [hs]
  · rintro ⟨hx,h⟩
    refine ⟨X,?_⟩
    have hs := complete X
    rw [sum_eq_single j] at hs
    · exact hs
    · intro i hi he
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      rcases lt_or_gt_of_ne he with lt|gt
      · have hm : part q n i X ∈ degree q n i := by
          apply (membership hq hi' _).mpr
          intro k hk hkn
          rw [mutually hq hkn hi',ite_eq_right (Ne.symm hk.ne)]
        rw [← hs_zero,pairing hq hi' X _ (eigen hq hi' X),h i lt _ hm]
      · exact (membership hq hj X).mp hx i gt hi'
    · exact fun hnot => (hnot (mem_range.mpr (Nat.lt_succ_of_le hj))).elim

end ParticleLoss.Degree
