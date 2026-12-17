/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Holes.Adjoint
import Mathlib.Tactic

/-! # Restricting the full-state formulas to fixed particle number -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Holes
open Finset ParticleLoss.Nested
open scoped ComplexConjugate
variable {q N K : ℕ}

variable {W : Fin K → Sector q N → ℂ}

theorem sum_sector {g : Finset (Fin q) → ℂ} (n : ℕ) (h : ∀ B : Finset (Fin q), B.card ≠ n → g B = 0) :
    ∑ B : Sector q n, g B.val = ∑ B, g B := by
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro B hB
    exact h B (fun e => hB ⟨⟨B,e⟩,rfl⟩)
  · intro B
    rfl

theorem extend_pair (x y : Sector q N → ℂ) :
    pairing (extend x) (extend y) = ∑ B, x B * conj (y B) := by
  have aux := sum_sector (g := fun B => extend x B * conj (extend y B)) N (by
    intro B hB
    simp [extend,hB])
  rw [pairing,← aux]
  apply sum_congr rfl
  intro B _
  simp only [extend,dite_eq_left B.property]

theorem extend_dual (hq : N ≤ q) (W : Fin K → Sector q N → ℂ) (k : Fin K) :
    extend (dual W k) = holes (extend (W k)) := by
  funext B
  by_cases h : B.card = q-N
  · rw [extend,dite_eq_left h]
    rfl
  · have size : (Bᶜ).card ≠ N := by
      rw [Finset.card_compl,Fintype.card_fin]
      have le : B.card ≤ q := by simpa using card_le_univ B
      omega
    simp [extend,holes,h,size]

theorem dual_orth (hq : N ≤ q) (h : Orth W) : Orth (dual W) := by
  intro k l
  rw [← extend_pair,extend_dual hq,extend_dual hq,hole_isometry,extend_pair,h k l]

theorem fermion_entry (hN : 1 ≤ N) (x : Sector q N → ℂ) (Y : Sector q (N-1)) (i : Fin q) :
    splitLoss q N 1 true x Y ⟨{i},card_singleton _⟩ =
      scale N * removeMode i (extend x) Y.val := by
  by_cases hi : i ∈ Y.val
  · have uni : Y.val ∪ {i} = Y.val := union_eq_left.mpr (singleton_subset_iff.mpr hi)
    have size : (Y.val ∪ {i}).card ≠ N := by rw [uni,Y.property]; omega
    simp only [splitLoss,dite_eq_right size,removeMode,ite_eq_left hi,mul_zero]
  · have hc : (insert i Y.val).card = N := by
      rw [card_insert_of_notMem hi,Y.property,Nat.sub_add_cancel hN]
    simp only [splitLoss, union_singleton, dite_eq_left hc, Nat.choose_one_right,
      removeMode,ite_eq_right hi,extend]
    change x ⟨insert i Y.val,hc⟩ * eps Y.val i * scale N =
      scale N * (eps Y.val i * x ⟨insert i Y.val,hc⟩)
    ring

def point (i : Fin q) : Sector q 1 := ⟨{i},card_singleton _⟩

theorem point_inj {i j : Fin q} : point i = point j ↔ i = j := by
  simp [point]

theorem point_surj (T : Sector q 1) : ∃ i, point i = T := by
  obtain ⟨i,hi⟩ := card_eq_one.mp T.property
  exact ⟨i,Subtype.ext hi.symm⟩

theorem remove_support (x : Sector q N → ℂ) (i : Fin q) (B : Finset (Fin q))
    (h : B.card ≠ N-1) : removeMode i (extend x) B = 0 := by
  by_cases hi : i ∈ B
  · simp [removeMode,hi]
  have size : (insert i B).card ≠ N := by rw [card_insert_of_notMem hi]; omega
  simp only [removeMode,ite_eq_right hi,extend,dite_eq_right size,mul_zero]

theorem particle_pair (hN : 1 ≤ N) (x y : Sector q N → ℂ) (i j : Fin q) :
    pairing (removeMode i (extend x)) (removeMode j (extend y)) =
      (N:ℂ) * marginal (splitLoss q N 1 true x) (splitLoss q N 1 true y) (point i) (point j) := by
  have aux := sum_sector (g := fun B => removeMode i (extend x) B *
    conj (removeMode j (extend y) B)) (N-1) (by
      intro B hB
      rw [remove_support x i B hB, zero_mul])
  rw [pairing,← aux,marginal,Finset.mul_sum]
  apply sum_congr rfl
  intro Y _
  rw [point,point,fermion_entry hN,fermion_entry hN,map_mul,conj_scale,mul_mul_mul_comm,
      ← mul_assoc,normalized N hN,one_mul]

end ParticleLoss.Holes
