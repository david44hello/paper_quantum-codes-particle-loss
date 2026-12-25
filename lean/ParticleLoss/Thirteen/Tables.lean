/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Thirteen.Model
import Mathlib.Tactic

/-! # The three vacancies away from the special row -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Thirteen
open Finset Families Hanani
variable {K : ℕ} {D : Blocks 13 K} {r : Fin K}

abbrev Label := Fin 5
abbrev Point := Fin 13

/-- Relabel the three ordinary blocks. The exceptional block and
the hole have already been fixed at 0 and 4. -/
def relabel : Fin 6 → Label → Label :=
  ![![0,1,2,3,4], ![0,1,3,2,4], ![0,2,1,3,4],
    ![0,2,3,1,4], ![0,3,1,2,4], ![0,3,2,1,4]]

theorem rename_inj (s : Fin 6) : Function.Injective (relabel s) := by
  intro a b
  exact (show ∀ s : Fin 6, ∀ a b : Label, relabel s a = relabel s b → a = b
    from by decide +kernel) s a b

theorem place_inj (t : Bool) : Function.Injective (place t) := by
  intro i j
  exact (show ∀ t : Bool, ∀ i j : Point, place t i = place t j → i = j
    from by decide +kernel) t i j

def capacity (b : Label) : ℕ := if b = 4 then 1 else 3

/-- Row 4 already occupies column 0. Each of rows 1,2,3 has a
single gap among columns 0 through 3. -/
def used (x y z b : Label) : ℕ :=
  (if b ≠ 4 ∧ b ≠ x then 1 else 0) +
  (if b ≠ 4 ∧ b ≠ y then 1 else 0) +
  (if b ≠ 4 ∧ b ≠ z then 1 else 0) +
  (if b = 0 then 1 else 0)

def filled (x y z a b : Label) : Bool :=
  if a = 0 then decide (used x y z b < capacity b)
  else if a = 4 then decide (b = 0)
  else decide (b ≠ 4 ∧ b ≠ (if a = 1 then x else if a = 2 then y else z))

set_option maxHeartbeats 1000000 in
/-- Every column still needs zero or one entry in row zero.
Checking the possible three gaps suffices to relabel the table. -/
theorem normalize_table : ∀ x y z : Label, x ≠ 4 → y ≠ 4 → z ≠ 4 →
    (∀ b, used x y z b ≤ capacity b ∧ capacity b ≤ used x y z b + 1) →
    ∃ (t : Bool) (u v : Fin 6), ∀ i : Point,
      filled x y z (relabel u (place t i).1) (relabel v (place t i).2) = true := by
  decide +kernel

end ParticleLoss.Thirteen
