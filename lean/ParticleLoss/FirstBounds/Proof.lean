/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FirstBounds.Model
public import ParticleLoss.FourRates.Statements
public import ParticleLoss.FirstRange.Statements
import Mathlib.Tactic

/-! # A final window starting at 136 -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FirstBounds
open Finset Families FourDesigns ThreeRates FourRates
variable {q : ℕ}
theorem unrestricted_proof (hq : 2 ≤ q) (hu : q < 70) (he : Even q) (hd : ¬ 3 ∣ q) :
    Witness q := by
  have h := FirstRange.first_range hq hu he hd
  have ho := (h.1 0).2.1
  have hr := h.2 0
  rw [pow_zero,mul_one] at ho hr
  obtain ⟨m,D,hs,hw,hc⟩ := hr
  refine ⟨ho,m,D,hs,hw,?_⟩
  rw [← hc,Nat.mul_div_cancel_left _ (by decide : 0 < 6)]

theorem ordinary_orders_proof (hu : q < 140) (hr : q % 12 = 4 ∨ q % 12 = 8) :
    AllCodes q ∧ ExactAt q 4 1 (q.choose 3 / q) := by
  obtain ⟨h,ha⟩ := FirstRange.ordinary hu hr
  exact ⟨ha,FourRates.ordinary (by omega) h⟩

theorem estimates_proof (hq : 4 ≤ q) (hu : q ≤ 143) : Estimate q := by
  by_cases ht : q < 140
  · obtain ⟨u,hl,hq',gap,hr⟩ := FourRates.nearby hq
    exact FourRates.window hl hq' gap (FirstRange.ordinary (lt_of_le_of_lt hq' ht) hr).1
  · have h := FirstRange.ordinary (v := 136) (by decide) (by decide)
    exact FourRates.window (u := 136) (by decide) (by omega) (by omega) h.1

end ParticleLoss.FirstBounds
