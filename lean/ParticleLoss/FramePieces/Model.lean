/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiFrame.Model
public import ParticleLoss.HananiGlue.Model
public import ParticleLoss.KirkmanGlue.Center

/-! # Placing one frame on every block of a group-divisible design -/

@[expose] public section
noncomputable section

namespace ParticleLoss.FramePieces
open Finset Starter KirkmanGlue GroupDesign HananiFrame
variable {X Y G K I : Type}

/-- The permitted indices and their fibers inside a single block. -/
def allowed (P : X → Prop) : Point X → Prop
  | none => False
  | some (_,i) => P i

structure Piece (g : X → G) (P : X → Prop) (D : Rows X) : Prop where
  size : ∀ i B, D i B → B.card = 3
  support : ∀ i B, D i B → P i ∧ ∀ x ∈ B, allowed P x ∧ outside g i x
  row : ∀ i x, P i → allowed P x → outside g i x → ∃! B, D i B ∧ x ∈ B
  distinct : ∀ i B, D i B → ∀ b c x y, some (b,x) ∈ B → some (c,y) ∈ B →
    g x = g y → (b,x) = (c,y)
  cross : ∀ b c x y, P x → P y → g x ≠ g y →
    ∃! p : X × Finset (Point X), D p.1 p.2 ∧ some (b,x) ∈ p.2 ∧ some (c,y) ∈ p.2

def join (D : I → Rows X) : Rows X := fun i B => ∃ j, D j i B

/-- Six points and three missing rows over each element of X. -/
def Small (X : Type) : Prop :=
  ∃ D, Frame (Prod.fst : X × Fin 3 → X) D

end ParticleLoss.FramePieces
