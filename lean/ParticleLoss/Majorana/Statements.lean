/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Majorana.Channel

@[expose] public section
noncomputable section

namespace ParticleLoss.Majorana
open Finset Nested
open scoped ComplexConjugate

/-- Stabilizer space, including the vacuum plus filled-state direction. -/
theorem full_space (v : State) : Stabilized v ↔ ∃ x, v = encode basis x := by
  exact full_space_proof v

/-- Intersection with the four-particle sector. -/
theorem intersection (v : State) :
    Stabilized v ∧ WeightFour v ↔ ∃ x, v = embed (encode four x) := by
  exact intersection_proof v

/-- A basis of seven orthonormal sums, using the same words and
one-loss channel as the eight-mode construction. -/
theorem plane_words : Orth four ∧ Corrects (Nested.splitLoss 8 4 1 true) four ∧
    ∃ D : Design 8 4 1 7, Affine.Linked Affine.planes D ∧ four = word D (fun _ => 1) := by
  exact via_errors_proof

/-- All seventeen images of the full code are mutually orthogonal
isometric copies, including the identity error. -/
theorem error_gram (k l : Fin 8) (e f : Fault) :
    (∑ B, error e (basis k) B * conj (error f (basis l) B)) =
      if k = l ∧ e = f then 1 else 0 := by
  exact error_gram_proof k l e f

/-- A single recovery works for every normalized noise channel in
the linear span of the identity and the sixteen single errors. -/
theorem correction : Orth basis ∧
    ∃ R : Recovery 8 Occupation (Occupation ⊕ Occupation),
      ∀ (E : Type) [Fintype E] (w : E → Fault → ℂ), Bound.Normalized (noise w) →
        Recovers (noise w) basis R := by
  exact correction_proof

/-- Every single annihilation lies in the complex error span. -/
theorem annihilation (i : Mode) (v : State) :
    lower i v = (2 : ℂ)⁻¹ •
      (error (some (i,false)) v + Complex.I • error (some (i,true)) v) := by
  exact annihilation_proof i v

/-- Moving the lost mode past three survivors changes the global sign. -/
theorem one_loss (i : Mode) (v : Sector 8 4 → ℂ) (Y : Sector 8 3) :
    Nested.splitLoss 8 4 1 true v Y (singleMode i) =
      -(scale 4 * lower i (embed v) Y.val) := by
  exact one_loss_proof i v Y

end ParticleLoss.Majorana
