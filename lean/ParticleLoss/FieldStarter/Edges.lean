/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FieldStarter.Partition
import Mathlib.Tactic

/-! # Recovering an ordered pair from a signed difference -/

@[expose] public section
noncomputable section

namespace ParticleLoss.FieldStarter
open Finset Families Kirkman Starter
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {h : F}

variable {d k : F}

omit [Fintype F] [DecidableEq F] in
/-- A forward edge has difference k*u, and a second edge has
difference k*(-u). The sign condition selects exactly one edge. -/
theorem signed_origin (hd : d ≠ 0) (hk : k ≠ 0) (P : F → Prop)
    (flip : ∀ u, u ≠ 0 → (P (-u) ↔ ¬ P u))
    (a b c e : F → F)
    (forward : ∀ u, b u - a u = k*u) (backward : ∀ u, e u - c u = k*(-u))
    (R : F → Prop) (pairs : ∀ x, R x ↔
      ∃ u, P u ∧ ((x = a u ∧ x+d = b u) ∨ (x = c u ∧ x+d = e u))) :
    ∃! x, R x := by
  let z := d/k
  have hz : z ≠ 0 := div_ne_zero hd hk
  have eq : k*z = d := mul_div_cancel₀ _ hk
  have recover (x) : R x ↔ (P z ∧ x = a z) ∨ (¬ P z ∧ x = c (-z)) := by
    rw [pairs]
    constructor
    · rintro ⟨u,hp,⟨hx,hy⟩ | ⟨hx,hy⟩⟩
      · have hu : u = z := by
          apply mul_left_cancel₀ hk
          rw [← forward, eq, ← hy, ← hx, add_sub_cancel_left]
        subst u
        exact Or.inl ⟨hp,hx⟩
      · have hu : -u = z := by
          apply mul_left_cancel₀ hk
          rw [← backward, eq, ← hy, ← hx, add_sub_cancel_left]
        have he : u = -z := by rw [← hu, neg_neg]
        subst u
        exact Or.inr ⟨(flip z hz).mp hp,hx⟩
    · rintro (⟨hp,rfl⟩ | ⟨hp,rfl⟩)
      · exact ⟨z,hp,Or.inl ⟨rfl, by rw [← eq, ← forward, add_sub_cancel]⟩⟩
      · exact ⟨-z,(flip z hz).mpr hp,Or.inr ⟨rfl, by
          have he := backward (-z)
          rw [neg_neg, eq] at he
          rw [← he,add_sub_cancel]⟩⟩
  by_cases hp : P z
  · exact ⟨a z,(recover _).mpr (Or.inl ⟨hp,rfl⟩),fun x hx => by
      simpa only [hp, true_and, not_true, false_and, or_false] using (recover x).mp hx⟩
  · exact ⟨c (-z),(recover _).mpr (Or.inr ⟨hp,rfl⟩),fun x hx => by
      simpa only [hp, false_and, not_false_eq_true, true_and, false_or] using (recover x).mp hx⟩

theorem nonzero_origin (h : F) (b c : Bool) {x : F} (hd : d ≠ 0)
    (eq : label h (some (b,x)) = label h (some (c,x+d))) : x ≠ 0 := by
  rintro rfl
  have hh := (zero_iff h c (0+d)).mp (eq.symm.trans ((zero_iff h b 0).mpr rfl))
  exact hd (by simpa using hh)

end ParticleLoss.FieldStarter
