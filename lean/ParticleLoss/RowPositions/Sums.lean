/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.RowPositions.Coverage
import Mathlib.Tactic

/-! # Two initial sums and three consecutive intervals -/
@[expose] public section
noncomputable section

namespace ParticleLoss.RowPositions
open Finset ParticleLoss.Tripling ParticleLoss.ShiftParity ParticleLoss.RowPattern
open scoped ParticleLoss.ShiftParity
variable {n : ℕ}

theorem sum_first (n : ℕ) :
    total (special (n := n) 0) = pos (14*n+6) := by
  change pos (n := n) (5*n+2) + pos (9*n+5) + pos (12*n+7) = _
  rw [← pos_add,← pos_add,show 5*n+2+(9*n+5)+(12*n+7) = 14*n+6+width n by unfold width; omega,
    pos_cycle]

theorem sum_second (n : ℕ) :
    total (special (n := n) 1) = pos (14*n+7) := by
  change pos (n := n) (9*n+5) + pos (12*n+7) + pos (5*n+3) = _
  rw [← pos_add,← pos_add,show 9*n+5+(12*n+7)+(5*n+3) = 14*n+7+width n by unfold width; omega,
    pos_cycle]

def base (n : ℕ) (i : Fin 3) := if i = 0 then 14*n+8 else if i = 1 then 18*n+10 else 22*n+12

theorem sum_interval (R : Residual n) (i : Fin 3) (k : Double n) (a : ℕ) :
    total (vector (setup R) i k (pos a)) = pos (base n i + a) := by
  fin_cases i <;> norm_num [total,vector,setup,companion,base,← pos_add] <;> congr 1 <;> omega

/-- The two special sums and three consecutive intervals cover the residues. -/
theorem sums {n : ℕ} (R : Residual n) (z : Position n) :
    (∃ a, total (special a) = z) ∨
    (∃ i k, ∃ x ∈ doubleEdge k, total (vector (setup R) i k x) = z) := by
  let t := z-pos (14*n+6)
  have eq : pos (14*n+6+t.val) = z := by rw [pos_add,val_pos]; exact add_sub_cancel _ _
  by_cases ht : t.val = 0
  · exact .inl ⟨0,by rw [sum_first,← eq,ht,Nat.add_zero]⟩
  by_cases hu : t.val = 1
  · exact .inl ⟨1,by rw [sum_second,← eq,hu]⟩
  have hb : t.val < 12*n+8 := t.isLt
  have he : ∃ i : Fin 3, ∃ a < 4*n+2, base n i + a = 14*n+6+t.val := by
    by_cases h1 : t.val < 4*n+4
    · exact ⟨0,t.val-2,by omega,by norm_num [base]; omega⟩
    by_cases h2 : t.val < 8*n+6
    · exact ⟨1,t.val-(4*n+4),by omega,by norm_num [base]; omega⟩
    · exact ⟨2,t.val-(8*n+6),by omega,by norm_num [base]; omega⟩
  obtain ⟨i,a,ha,hpos⟩ := he
  obtain ⟨k,hk⟩ := beginning (n := n) a ha
  exact .inr ⟨i,k,pos a,hk,by rw [sum_interval,hpos,eq]⟩

/-- The only remaining obligations concern factors and the repeated edges. -/
theorem sufficient {n : ℕ} (R : Residual n) (hf : ∀ i f k, (R i f k).card ≤ 2)
    (hp : ∀ i f x, ∃ k, x ∈ R i f k)
    (he : ∀ i x y, x ≠ y → (∃ k, Takes (doubleEdge k) x y) ∨
      (∃ u k, Takes (oddEdge i u k) x y) ∨ (∃ f k, x ∈ R i f k ∧ y ∈ R i f k)) :
    FrameAt n := by
  exact build (setup R) ⟨fun _ _ => card_le_two,fun _ _ _ => card_le_two,hf,opposite,full,hp,
    sums R,he⟩

end ParticleLoss.RowPositions
