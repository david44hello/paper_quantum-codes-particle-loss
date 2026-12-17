/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.RowPositions.Edges
import Mathlib.Tactic

/-! # Covering each group by the specified positions -/
@[expose] public section
noncomputable section

namespace ParticleLoss.RowPositions
open Finset ParticleLoss.Tripling ParticleLoss.ShiftParity ParticleLoss.RowPattern
open scoped ParticleLoss.ShiftParity
variable {n : ℕ}

/-- The positions used by the translated classes cover each group. -/
theorem full {n : ℕ} (i : Fin 3) (x : Position n) :
    (∃ a, special a i = x) ∨ (∃ k, x ∈ doubleEdge k) ∨
    (∃ j, j ≠ i ∧ ∃ k, companion j k i = x) ∨
    (∃ u k, x ∈ oddEdge i u k) ∨ (∃ j, j ≠ i ∧ spare i j = x) := by
  have hx : x.val < 12*n+8 := x.isLt
  rw [← val_pos x]
  by_cases hh : x.val < 4*n+2
  · exact .inr (.inl (beginning _ hh))
  fin_cases i
  · by_cases ha : x.val = 5*n+2
    · exact .inl ⟨0,by rw [ha]; rfl⟩
    by_cases hb : x.val = 9*n+5
    · exact .inl ⟨1,by rw [hb]; rfl⟩
    by_cases hc : x.val = 6*n+3
    · exact .inr (.inr (.inr (.inr ⟨1,by decide,by rw [hc]; rfl⟩)))
    by_cases hd : x.val = 12*n+7
    · exact .inr (.inr (.inr (.inr ⟨2,by decide,by rw [hd]; rfl⟩)))
    by_cases hw0 : 6*n+4 ≤ x.val ∧ x.val ≤ 8*n+4
    · refine .inr (.inr (.inl ⟨1,by decide,⟨x.val-(6*n+4),by omega⟩,?_⟩))
      norm_num [companion]
      congr 1
      omega
    by_cases hw1 : 10*n+6 ≤ x.val ∧ x.val ≤ 12*n+6
    · refine .inr (.inr (.inl ⟨2,by decide,⟨x.val-(10*n+6),by omega⟩,?_⟩))
      norm_num [companion]
      congr 1
      omega
    exact .inr (.inr (.inr (.inl (odd_positions _ _ (by norm_num [low,high]; omega)))))
  · by_cases ha : x.val = 9*n+5
    · exact .inl ⟨0,by rw [ha]; rfl⟩
    by_cases hb : x.val = 12*n+7
    · exact .inl ⟨1,by rw [hb]; rfl⟩
    by_cases hc : x.val = 4*n+2
    · exact .inr (.inr (.inr (.inr ⟨0,by decide,by rw [hc]; rfl⟩)))
    by_cases hd : x.val = 7*n+4
    · exact .inr (.inr (.inr (.inr ⟨2,by decide,by rw [hd]; rfl⟩)))
    by_cases hw0 : 4*n+3 ≤ x.val ∧ x.val ≤ 6*n+3
    · refine .inr (.inr (.inl ⟨0,by decide,⟨x.val-(4*n+3),by omega⟩,?_⟩))
      norm_num [companion]
      congr 1
      omega
    by_cases hw1 : 10*n+6 ≤ x.val ∧ x.val ≤ 12*n+6
    · refine .inr (.inr (.inl ⟨2,by decide,⟨12*n+6-x.val,by omega⟩,?_⟩))
      norm_num [companion]
      congr 1
      omega
    exact .inr (.inr (.inr (.inl (odd_positions _ _ (by norm_num [low,high]; omega)))))
  · by_cases ha : x.val = 12*n+7
    · exact .inl ⟨0,by rw [ha]; rfl⟩
    by_cases hb : x.val = 5*n+3
    · exact .inl ⟨1,by rw [hb]; rfl⟩
    by_cases hc : x.val = 4*n+2
    · exact .inr (.inr (.inr (.inr ⟨0,by decide,by rw [hc]; rfl⟩)))
    by_cases hd : x.val = 7*n+4
    · exact .inr (.inr (.inr (.inr ⟨1,by decide,by rw [hd]; rfl⟩)))
    by_cases hw0 : 8*n+5 ≤ x.val ∧ x.val ≤ 10*n+5
    · refine .inr (.inr (.inl ⟨0,by decide,⟨10*n+5-x.val,by omega⟩,?_⟩))
      norm_num [companion]
      congr 1
      omega
    by_cases hw1 : 10*n+6 ≤ x.val ∧ x.val ≤ 12*n+6
    · refine .inr (.inr (.inl ⟨1,by decide,⟨12*n+6-x.val,by omega⟩,?_⟩))
      norm_num [companion]
      congr 1
      omega
    exact .inr (.inr (.inr (.inl (odd_positions _ _ (by norm_num [low,high]; omega)))))

end ParticleLoss.RowPositions
