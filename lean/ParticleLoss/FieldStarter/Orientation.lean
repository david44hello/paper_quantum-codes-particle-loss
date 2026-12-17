/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FieldStarter.Model
import Mathlib.Tactic

/-! # Choosing consistent signs on the orbits of a cube root of unity -/

@[expose] public section
noncomputable section

namespace ParticleLoss.FieldStarter
open Finset Families Kirkman Starter
variable {F : Type} [Field F] [Fintype F] {h : F}

theorem rotates (root : h^3 = 1) (x : F) : positive (h*x) ↔ positive x := by
  unfold positive
  rw [mul_pow, root, one_mul]

theorem flips (two : (2 : F) ≠ 0) {x : F} (hx : x ≠ 0) :
    positive (-x) ↔ ¬ positive x := by
  have neq : Fintype.equivFin F (x^3) ≠ Fintype.equivFin F (-(x^3)) := by
    apply (Fintype.equivFin F).injective.ne
    intro he
    apply mul_ne_zero two (pow_ne_zero 3 hx)
    rw [two_mul, ← sub_neg_eq_add, ← he, sub_self]
  unfold positive
  rw [show (-x)^3 = -(x^3) by ring, neg_neg, not_lt]
  exact ⟨le_of_lt, fun hl => lt_of_le_of_ne hl neq.symm⟩

theorem orientation_proof (two : (2 : F) ≠ 0) (root : h^3 = 1) {x : F} (hx : x ≠ 0) :
    (positive (-x) ↔ ¬ positive x) ∧ (positive (h*x) ↔ positive x) :=
  ⟨flips two hx, rotates root x⟩

theorem positive_ne {x : F} (hx : positive x) : x ≠ 0 := by
  rintro rfl
  simp [positive] at hx

omit [Fintype F] in
theorem root_ne (root : h^3 = 1) : h ≠ 0 := by
  rintro rfl
  simp at root

omit [Fintype F] in
theorem cyclotomic (root : h^3 = 1) (ne : h ≠ 1) : h^2+h+1 = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination root

omit [Fintype F] in
theorem plus_ne (root : h^3 = 1) (ne : h ≠ 1) : 1+h ≠ 0 := by
  rw [show 1+h = -(h^2) by linear_combination cyclotomic root ne]
  exact neg_ne_zero.mpr (pow_ne_zero 2 (root_ne root))

omit [Fintype F] in
theorem orbit_proof (root : h^3 = 1) (ne : h ≠ 1) (x y : F) :
    y^3 = x^3 ↔ y = x ∨ y = h*x ∨ y = h^2*x := by
  have fac : y^3-x^3 = (y-x)*((y-h*x)*(y-h^2*x)) := by
    linear_combination (x*y^2-h*y*x^2) * (cyclotomic root ne) + x^3 * root
  rw [← sub_eq_zero, fac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]

end ParticleLoss.FieldStarter
