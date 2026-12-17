/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.GroupDesign.Inflation

@[expose] public section
noncomputable section

namespace ParticleLoss.GroupDesign
open Finset Kirkman KirkmanGlue
variable {X Y G I : Type}

theorem balanced [Fintype X] [DecidableEq G] {g : X → G} {B : I → Finset X}
    (h : Design g B) : Balanced (cap g B) := by
  exact balanced_proof h

/-- A four-block design with groups of size 3r reduces the target
to the orders 6r+3 and the nine-point system. -/
theorem fill [Fintype X] [DecidableEq G] {g : X → G} (h : Four g) (nine : K 1)
    (hs : ∀ a, ExistsAt (2*((fiber g a).card+1)+1)) :
    ExistsAt (2*(Fintype.card X+1)+1) := by
  exact fill_proof h nine hs

theorem tile_congr (e : X ≃ Y) (h : Tile X) : Tile Y := by
  exact tile_congr_proof e h

/-- Replace each point by three and each old block by a local
design with four-point blocks. -/
theorem inflate {g : X → G} {B : I → Finset X} (h : Design g B)
    (small : ∀ i, Tile ↥(B i)) : Four (fun p : X × Fin 3 => g p.1) := by
  exact inflate_proof h small

/-- The step used with truncated transversal designs. -/
theorem step [Fintype X] [DecidableEq G] {g : X → G} {B : I → Finset X}
    (h : Design g B) (sizes : ∀ i, (B i).card = 4 ∨ (B i).card = 5)
    (four : Tile (Fin 4)) (five : Tile (Fin 5)) (nine : K 1)
    (hs : ∀ a, K (fiber g a).card) : K (Fintype.card X) := by
  exact step_proof h sizes four five nine hs

end ParticleLoss.GroupDesign
