/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiFrame.Assembly

@[expose] public section
noncomputable section

namespace ParticleLoss.HananiFrame
open Finset Kirkman KirkmanGlue Starter GroupDesign
variable {X G I : Type} {g : X → G} {L : I → Finset X}

theorem support (h : Design g L) {A : I → Rows X} (ha : ∀ j, Centered (L j) (A j))
    (i : X) (B : Finset (Point X)) (hb : trim A i B) :
    ∀ x ∈ B, outside g i x := by
  exact support_proof h ha i B hb

theorem partition (h : Design g L) {A : I → Rows X} (ha : ∀ j, Centered (L j) (A j))
    (i : X) (x : Point X) (hx : outside g i x) : ∃! B, trim A i B ∧ x ∈ B := by
  exact partition_proof h ha i x hx

theorem crossing (h : Design g L) {A : I → Rows X} (ha : ∀ j, Centered (L j) (A j))
    (b c : Bool) (x y : X) (hne : g x ≠ g y) :
    ∃! p : X × Finset (Point X), trim A p.1 p.2 ∧ some (b,x) ∈ p.2 ∧ some (c,y) ∈ p.2 := by
  exact crossing_proof h ha b c x y hne

theorem assemble (h : Design g L) {A : I → Rows X} (ha : ∀ j, Centered (L j) (A j)) :
    Frame g (trim A) := by
  exact assemble_proof h ha

/-- Nine-point Kirkman copies on the blocks suffice. -/
theorem make (h : Four g) : ∃ D, Frame g D := by
  exact make_proof h

end ParticleLoss.HananiFrame
