/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FieldStarter.Codes

@[expose] public section
noncomputable section

namespace ParticleLoss.FieldStarter
open Finset Families Kirkman Starter
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {h : F}

theorem orientation (two : (2 : F) ≠ 0) (root : h^3 = 1) {x : F} (hx : x ≠ 0) :
    (positive (-x) ↔ ¬ positive x) ∧ (positive (h*x) ↔ positive x) := by
  exact orientation_proof two root hx

theorem orbit (root : h^3 = 1) (ne : h ≠ 1) (x y : F) :
    y^3 = x^3 ↔ y = x ∨ y = h*x ∨ y = h^2*x := by
  exact orbit_proof root ne x y

theorem partition (two : (2 : F) ≠ 0) (root : h^3 = 1) (ne : h ≠ 1) (p : Point F) :
    (univ.filter fun q => label h q = label h p).card = 3 := by
  exact partition_proof two root ne p

theorem differences (two : (2 : F) ≠ 0) (root : h^3 = 1) (ne : h ≠ 1)
    (b c : Bool) (d : F) (ok : b ≠ c ∨ d ≠ 0) :
    ∃! x, label h (some (b,x)) = label h (some (c,x+d)) := by
  exact differences_proof two root ne b c d ok

theorem valid (two : (2 : F) ≠ 0) (root : h^3 = 1) (ne : h ≠ 1) :
    Valid (label h) := by
  exact valid_proof two root ne

/-- Three-particle optima at order 2v+1 for a finite field of
order v congruent to one modulo six. -/
theorem codes (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (res : Fintype.card F % 6 = 1) :
    let q := 2 * Fintype.card F + 1
    ∃ h : F, h^3 = 1 ∧ h ≠ 1 ∧
      let D := classes (develop (label h))
      Uniform D 3 2 ∧ Full D ∧ Affine.Realized 3 D ∧
        Attains 3 (cubic (extend D)) ∧ Optimal q 3 (Fintype.card F + 1) := by
  exact codes_proof F res

end ParticleLoss.FieldStarter
