/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Printed.Coherent
public import ParticleLoss.Printed.Energy
import Mathlib.Tactic

/-! # The j(j+1) vectors in dimension 4j -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Printed
open Finset ParticleLoss.TwoMode ParticleLoss.Symmetric
open scoped ComplexConjugate
variable {M N K n r p j : ℕ}

theorem count (hj : 1 ≤ j) {x : Word} (uniform : Uniform (4*j) (2*j-1) x) :
    j*(j+1) ≤ 4*j ∧ j ≤ 3 := by
  have dim := (images_independent hj uniform).fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_fin] at dim
  have formula : Fintype.card (Index j) = j*(j+1) := by
    simp [Index]
  rw [formula, out, Nat.sub_add_cancel (by omega : 1 ≤ 4*j)] at dim
  refine ⟨dim,?_⟩
  rw [mul_comm 4] at dim
  have := Nat.le_of_mul_le_mul_left dim hj
  omega

theorem printed_obstruction (hj : 2 ≤ j) {C : Encoder j} {G : Gram}
    (orth : Orthonormal (2*j) C) (h : Flat (2*j) C G) :
    j*(j+1) ≤ 4*j ∧ j ≤ 3 := by
  obtain ⟨v,_,_,_,_,_,_,uniform⟩ := symmetric_vector (by omega) rfl orth h
  have top := uniform (2*j-1) le_rfl
  rw [show 2*(2*j) = 4*j by omega] at top
  exact count (by omega) top

theorem first_excluded : 4*(4+1) = (20:ℕ) ∧ 4*4 = (16:ℕ) ∧
    ¬ ∃ x : Word, Uniform 16 7 x := by
  refine ⟨rfl,rfl,?_⟩
  rintro ⟨x,h⟩
  have bad := (count (j := 4) (by decide) h).2
  omega

end ParticleLoss.Printed
