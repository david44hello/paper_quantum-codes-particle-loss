/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.TriplingSeries.Model
public import ParticleLoss.ResidualFactors.Statements
public import ParticleLoss.NineSeries.Statements
public import ParticleLoss.TwentyTwo.Statements
import Mathlib.Tactic

/-! # The augmented orders reached by the three-group step -/
@[expose] public section
noncomputable section

namespace ParticleLoss.TriplingSeries
open ParticleLoss.Families ParticleLoss.FourDesigns ParticleLoss.SortedDesign
variable {v : ℕ}

theorem with_decoder (hv : 2 ≤ v) (h : Series v) : Family v := by
  refine ⟨h,?_⟩
  intro r
  obtain ⟨k,D,hd⟩ := (h r).1
  have hq : 2 ≤ v*2^r := hv.trans (Nat.le_mul_of_pos_right _ (by positivity))
  exact ⟨k,D,hd,quartic_code hq hd⟩

/-- No additional frame or compatibility condition is needed on the smaller design. -/
theorem grow {v : ℕ} (hv : v % 12 = 10) (ha : Aug v) : Family (3*v-4) := by
  let n := v / 12
  have eq : v = 12*n+10 := by unfold n; omega
  have hd : Aug (12*n+10) := eq ▸ ha
  have hs := Tripling.tripling (ResidualFactors.frame n) hd
  rw [show 3*v-4 = 36*n+26 by omega]
  exact with_decoder (by omega) hs

/-- All augmented orders follow from precisely the restricted remaining orders. -/
theorem reduction : AugmentedInput ↔ RemainingOrders := by
  refine ⟨?_,Tripling.reduce ResidualFactors.frame⟩
  intro h v hv hr
  exact h v hv (by omega)

theorem residue (g : ℕ) : 9^(g+1) % 12 = 9 := by
  induction g with
  | zero => decide
  | succ g ih =>
    rw [pow_succ _ (g+1),Nat.mul_mod,ih]

/-- Applying tripling to the affine series, including the order-two endpoint. -/
theorem odd_powers (g : ℕ) : Family (3*9^g-1) := by
  cases g with
  | zero => exact with_decoder (by decide) (NineSeries.family 0)
  | succ g =>
    have hr := residue g
    have hv : (9^(g+1)+1) % 12 = 10 := by omega
    have ha : Aug (9^(g+1)+1) := by
      simpa only [pow_zero,mul_one] using (NineSeries.family (g+1) 0).1
    rw [show 3*9^(g+1)-1 = 3*(9^(g+1)+1)-4 by omega]
    exact TriplingSeries.grow hv ha

/-- The 22-point seed gives a further family starting at 62. -/
theorem sixty_two : Family 62 := by
  exact TriplingSeries.grow (v := 22) (by decide) ⟨91,_,TwentyTwo.codes.1⟩

/-- Three concrete new instances of the four-particle optimum. -/
theorem examples : Optimal 26 4 126 ∧ Optimal 62 4 672 ∧ Optimal 242 4 9882 := by
  exact ⟨((odd_powers 1).1 0).2.1,(sixty_two.1 0).2.1,((odd_powers 2).1 0).2.1⟩

end ParticleLoss.TriplingSeries
