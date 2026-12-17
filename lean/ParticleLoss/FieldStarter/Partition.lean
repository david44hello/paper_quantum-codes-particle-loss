/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FieldStarter.Orbits
import Mathlib.Tactic

/-! # Exactly three points in every cell -/

@[expose] public section
noncomputable section

namespace ParticleLoss.FieldStarter
open Finset Families Kirkman Starter
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {h : F}

variable {u : F}

omit [Fintype F] [DecidableEq F] in
theorem sep (two : (2 : F) ≠ 0) (root : h^3 = 1) (ne : h ≠ 1) :
    (2 : F) ≠ -2*h := by
  intro e
  apply mul_ne_zero two (plus_ne root ne)
  linear_combination e

theorem infinity_cell (h : F) :
    (univ.filter fun q => label h q = none).card = 3 := by
  refine card_eq_three.mpr ⟨none, some (false,0), some (true,0), by simp, by simp, by simp, ?_⟩
  ext p
  rcases p with _ | ⟨b,x⟩
  · simp [label]
  · cases b <;> simp [zero_iff]

theorem mixed_cell (two : (2 : F) ≠ 0) (root : h^3 = 1) (ne : h ≠ 1) (hp : positive u) :
    (univ.filter fun q => label h q = some (true,u)).card = 3 := by
  have hd := (mul_left_inj' (positive_ne hp)).not.mpr (sep two root ne)
  refine card_eq_three.mpr ⟨some (false,(1-h)*u), some (true,2*u), some (true,(-2*h)*u),
    by simp, by simp, by simpa using hd, ?_⟩
  ext p
  rcases p with _ | ⟨b,x⟩
  · simp [label]
  · cases b
    · simp only [mem_filter, mem_univ, true_and, mixed_first ne hp, mem_insert, mem_singleton]
      simp
    · simp only [mem_filter, mem_univ, true_and, mixed_second two root hp, mem_insert, mem_singleton]
      simp

theorem orbit_cell (root : h^3 = 1) (ne : h ≠ 1) (hu : u ≠ 0) (hp : ¬ positive u) :
    (univ.filter fun q => label h q = some (false,u^3)).card = 3 := by
  have hd := distinct root ne hu
  have ha := sub_ne_zero.mpr ne.symm
  refine card_eq_three.mpr ⟨some (false,(1-h)*u), some (false,(1-h)*(h*u)),
    some (false,(1-h)*(h^2*u)), ?_, ?_, ?_, ?_⟩
  · simpa only [ne_eq, Option.some.injEq, Prod.mk.injEq, true_and, mul_right_inj' ha] using hd.1
  · simpa only [ne_eq, Option.some.injEq, Prod.mk.injEq, true_and, mul_right_inj' ha] using hd.2.1
  · simpa only [ne_eq, Option.some.injEq, Prod.mk.injEq, true_and, mul_right_inj' ha] using hd.2.2
  ext p
  rcases p with _ | ⟨b,x⟩
  · simp [label]
  · cases b
    · simp [first_orbit root ne hu hp]
    · simp [no_second_orbit]

theorem partition_proof (two : (2 : F) ≠ 0) (root : h^3 = 1) (ne : h ≠ 1) (p : Point F) :
    (univ.filter fun q => label h q = label h p).card = 3 := by
  rcases possibilities two root ne p with e | ⟨u,hp,e⟩ | ⟨u,hu,hp,e⟩
  · rw [e]
    exact infinity_cell h
  · rw [e]
    exact mixed_cell two root ne hp
  · rw [e]
    exact orbit_cell root ne hu hp

end ParticleLoss.FieldStarter
