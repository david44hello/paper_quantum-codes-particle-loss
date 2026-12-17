/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.CycleColors.Model
public import ParticleLoss.RowPositions.Statements
import Mathlib.Tactic

/-! # Pairing the parity classes -/
@[expose] public section
noncomputable section

namespace ParticleLoss.CycleColors
open Finset ParticleLoss.Tripling ParticleLoss.ShiftParity ParticleLoss.RowPattern
open ParticleLoss.RowPositions
open ParticleLoss.RowDistances
open scoped ParticleLoss.ShiftParity
variable {n : ℕ}

theorem pos_ne {d : ℕ} (hd : 0 < d) (hb : d < width n) : pos (n := n) d ≠ 0 := by
  intro eq
  have e : d % width n = 0 := congrArg Fin.val eq
  rw [Nat.mod_eq_of_lt hb] at e
  omega

/-- Translation by a half turn is a perfect matching. -/
theorem half_turn (n : ℕ) :
    Matching (fun x : Position n => x + pos (diameter n)) := by
  constructor
  · intro x
    have he : diameter n + diameter n = width n := by unfold width diameter; omega
    have hz : pos (n := n) (width n) = 0 := Fin.ext (by simp [pos])
    change x + pos (diameter n) + pos (diameter n) = x
    rw [add_assoc,← pos_add,he,hz,add_zero]
  · intro x h
    exact pos_ne (n := n) (d := diameter n) (by unfold diameter; omega)
      (by unfold diameter width; omega) (add_left_cancel (h.trans (add_zero x).symm))

theorem parity_sub (x y : Position n) : parity (x-y) = parity x - parity y := by
  rw [eq_sub_iff_add_eq,← parity_add,sub_add_cancel]

theorem flip {u : Position n} (hu : parity u = 1) (x : Position n) :
    parity (partner u x) ≠ parity x := by
  unfold partner
  split
  · rw [parity_add,hu]
    exact (show ∀ z : Fin 2, z+1 ≠ z by decide) _
  · rw [parity_sub,hu]
    exact (show ∀ z : Fin 2, z-1 ≠ z by decide) _

theorem flip_zero {u : Position n} (hu : parity u = 1) (x : Position n) :
    parity (partner u x) = 0 ↔ parity x ≠ 0 :=
  (show ∀ a b : Fin 2, a ≠ b → (a = 0 ↔ b ≠ 0) by decide) _ _ (flip hu x)

/-- Any odd translation gives one matching from even to odd vertices. -/
theorem vertical {n : ℕ} (u : Position n) (hu : parity u = 1) :
    Matching (partner u) := by
  constructor
  · intro x
    rw [partner]
    simp only [flip_zero hu]
    by_cases hx : parity x = 0 <;> simp [partner,hx]
  · intro x h
    exact flip hu x (congrArg parity h)

theorem same_bottom {u : Position n} (hu : parity u = 1) (x : Position n) :
    bottom u (partner u x) = bottom u x := by
  rw [bottom]
  simp only [flip_zero hu]
  by_cases hx : parity x = 0 <;> simp [bottom,partner,hx]

theorem even_parity {d : ℕ} (he : d % 2 = 0) :
    parity (pos (n := n) d) = 0 := Fin.ext ((pos_parity _).trans he)

theorem forward {d : ℕ} (he : d % 2 = 0) (u x : Position n) :
    bottom u (x+pos d) = bottom u x + pos d := by
  unfold bottom
  rw [parity_add,even_parity he,add_zero]
  split <;> abel

theorem backward {d : ℕ} (he : d % 2 = 0) (u x : Position n) :
    bottom u (x-pos d) = bottom u x - pos d := by
  rw [eq_sub_iff_add_eq,← forward he,sub_add_cancel]

end ParticleLoss.CycleColors
