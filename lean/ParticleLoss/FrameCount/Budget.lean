/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FrameCount.Targets
import Mathlib.Tactic

/-! # The sum of all active row sizes -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FrameCount
open Finset ParticleLoss.StemGlue ParticleLoss.Tripling ParticleLoss.SlotCount
variable {V : Type} {n : ℕ}

theorem polynomial (a : ℕ) : 6*weight (a+2) = (a+2)*(a+1)*(a+6) := by
  have h2 : 2*(a+2).choose 2 = (a+1)*(a+2) := by
    change (2 : ℕ).factorial * (a+2).choose 2 = _
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    simp [Nat.descFactorial]
  have h3 : 6*(a+2).choose 3 = a*((a+1)*(a+2)) := by
    change (3 : ℕ).factorial * (a+2).choose 3 = _
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    simp [Nat.descFactorial]
  rw [weight,h2,mul_add,h3]
  ring

theorem available (n : ℕ) :
    Fintype.card (Slot (active (n := n))) =
    3*((4*n+5)*(6*n+4))*(2*width n) + (width n*width n)*(3*width n+2) := by
  have ha (p : Tripling.Group × Partial n) :
      (active (n := n) (.inl p)).card = 2*width n := by
    rcases p with ⟨i,r⟩
    rw [active,card_compl,ground_card,hole,piece_card]
    omega
  have hb (p : FullRow n) : (active (n := n) (.inr p)).card = 3*width n+2 := by
    rw [active,card_compl,ground_card,hole,card_empty,Nat.sub_zero]
  rw [Fintype.card_sigma,Fintype.sum_sum_type]
  simp only [Fintype.card_coe,ha,hb,sum_const,card_univ,smul_eq_mul,
    Tripling.Group,Partial,FullRow,Position,Fintype.card_prod,Fintype.card_fin]

/-- The sum of available positions is exactly the required target count. -/
theorem budget (n : ℕ) :
    Fintype.card (Slot (active (n := n))) =
      Nat.card {p : Target (Ground n) // external (points p)} := by
  have he : Fintype.card (Slot (active (n := n))) + 3*weight (width n+2) =
      weight (3*width n+2) + 4 := by
    rw [available]
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6)
    rw [mul_add,mul_add (6 : ℕ) (weight _),mul_left_comm (6 : ℕ) 3 _,polynomial,polynomial]
    unfold width
    ring
  exact Nat.add_right_cancel (he.trans (required n).symm)

/-- Proving coverage and the partitions is enough for a valid frame. -/
theorem sufficient {n : ℕ} (H : Pattern n) (h : CoversAll H active external) :
    Complete (piece (Position n)) H := by
  obtain ⟨hq,hp⟩ := SlotCount.incidence H active external h (budget n).le
  refine ⟨h.size,?_,?_,hq,hp⟩
  · intro i B hb
    exact subset_compl_iff_disjoint_right.mp (h.support _ _ hb)
  · intro i x hx
    exact h.row i x (mem_compl.mpr hx)

end ParticleLoss.FrameCount
