/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.NineGeometry.Model
public import ParticleLoss.PlaneCover.Model
public import ParticleLoss.LineIndex.Model

/-! # Using a fixed chart on each incident plane -/
@[expose] public section
noncomputable section

namespace ParticleLoss.MixedLift
open Finset ParticleLoss.Starters
open ParticleLoss.NineGeometry ParticleLoss.LineGlue
open scoped ParticleLoss.Starters
variable {V : Type} [AddCommGroup V] [Module Nine V] [DecidableEq V]

abbrev Parent := {P : Finset Plane // LineIndex.IsLine P}
abbrev Names := ∀ P : Parent, Fin 12 ≃ LineIndex.Rows P.val

def indexed (n : Names) (P : Parent) (r : Fin 12) (A : Finset Plane) : Prop :=
  PlaneRows.Mixed (n P r).val A

structure Atlas (V : Type) [AddCommGroup V] [Module Nine V] [DecidableEq V] where
  f : Flat V → Plane ↪ V
  ok : ∀ U, Chart U (f U)
  names : Names

/-- The local line and the local block use the same chart. -/
def patch (T : Atlas V) (i : Extra (Line V)) (B : Finset V) : Prop :=
  ∃ U : Flat V, ∃ P : Parent, ∃ A : Finset Plane,
    P.val.map (T.f U) = i.1.val ∧ indexed T.names P i.2 A ∧ A.map (T.f U) = B

def lift (T : Atlas V) : Completion V (Line V) :=
  fun i C => ∃ B, patch T i B ∧ B.map Function.Embedding.some = C

end ParticleLoss.MixedLift
