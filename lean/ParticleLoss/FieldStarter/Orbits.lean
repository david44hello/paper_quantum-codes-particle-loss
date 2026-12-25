/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FieldStarter.Coordinates
import Mathlib.Tactic

/-! # The three cyclic neighbours in a first-copy cell -/

@[expose] public section
noncomputable section

namespace ParticleLoss.FieldStarter
open Finset Families Kirkman Starter
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {h : F}

variable {x u : F}

theorem first_orbit (root : h^3 = 1) (ne : h ≠ 1) (hu : u ≠ 0) (hp : ¬ positive u) :
    label h (some (false,x)) = some (false,u^3) ↔
      x = (1-h)*u ∨ x = (1-h)*(h*u) ∨ x = (1-h)*(h^2*u) := by
  have ha := sub_ne_zero.mpr ne.symm
  have hh := root_ne root
  by_cases hx : x = 0
  · simp [hx, label, ha, hu, hh]
  obtain ⟨v,hv,rfl⟩ := param ne hx
  rw [first ne hv]
  simp only [mul_right_inj' ha, ← orbit_proof root ne]
  split
  · rename_i hpos
    have hn : v^3 ≠ u^3 := fun he => hp (by unfold positive at *; rwa [he] at hpos)
    simp [hn]
  · simp

theorem no_second_orbit (h x u : F) :
    label h (some (true,x)) ≠ some (false,u^3) := by
  by_cases hx : x = 0 <;> simp [label, hx]
  split <;> simp

omit [Fintype F] [DecidableEq F] in
theorem distinct (root : h^3 = 1) (ne : h ≠ 1) (hu : u ≠ 0) :
    u ≠ h*u ∧ u ≠ h^2*u ∧ h*u ≠ h^2*u := by
  have htwo : h^2 ≠ 1 := by
    intro he
    rw [pow_succ, he, one_mul] at root
    exact ne root
  have hn : h ≠ h^2 := by
    intro he
    exact ne (mul_left_cancel₀ (root_ne root) (by rw [← sq, mul_one, ← he]))
  exact ⟨fun he => ne (mul_right_cancel₀ hu (by rw [one_mul, ← he])),
    fun he => htwo (mul_right_cancel₀ hu (by rw [one_mul, ← he])),
    fun he => hn (mul_right_cancel₀ hu he)⟩

end ParticleLoss.FieldStarter
