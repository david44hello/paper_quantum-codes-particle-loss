/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Pairing.Model
public import Mathlib.Data.Finset.Sum

/-! # Doubling an augmented quadruple resolution -/
@[expose] public section
noncomputable section

namespace ParticleLoss.DoubleDesign
open Finset ParticleLoss.Families ParticleLoss.Pairing
variable {q K L : ℕ} {D : Blocks q K} {F : Cross q L}

abbrev Label (K L : ℕ) := Fin K ⊕ Fin L
abbrev Two (q : ℕ) := Side q × Side q

/-- On a row of the old resolution copy each four-set separately
and double each pair. The new rows pair off disjoint edges. -/
def row (D : Blocks q K) (F : Cross q L) : Label K L → Two q → Prop
  | .inl k, (A,B) =>
      (D k A ∧ A.card = 4 ∧ B = ∅) ∨
      (D k B ∧ B.card = 4 ∧ A = ∅) ∨
      (D k A ∧ A.card = 2 ∧ B = A)
  | .inr l, (A,B) => F l A B

def halves (q : ℕ) : Finset (Fin (q+q)) ≃ Two q :=
  (Equiv.finsetCongr finSumFinEquiv.symm).trans Finset.sumEquiv.toEquiv

def design (D : Blocks q K) (F : Cross q L) : Blocks (q+q) (K+L) :=
  fun k B => row D F (finSumFinEquiv.symm k) (halves q B)

end ParticleLoss.DoubleDesign
