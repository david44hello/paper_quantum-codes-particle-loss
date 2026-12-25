/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.KirkmanProduct.Codes

@[expose] public section
noncomputable section

namespace ParticleLoss.KirkmanProduct
open Finset Families Kirkman
variable {m n K L : ℕ} {α β : Type} [DecidableEq α] [DecidableEq β]

/-- The points within each triple can be numbered separately in
every row. -/
theorem positions {u : Fin K → Fin m → α} (h : Table u) :
    ∃ s : Fin K → Fin m → Fin 3, Separates u s := by
  exact positions_proof h

/-- Combine two tables by resolving each pair of distinct fibers
with cyclic shifts, and each single fiber with the inner table. -/
theorem multiply [NeZero n] {u : Fin K → Fin m → α} {v : Fin L → Fin n → β}
    {s : Fin K → Fin m → Fin 3} (hu : Table u) (hv : Table v) (hs : Separates u s)
    (odd : Odd n) : Table (product u v s) := by
  exact multiply_proof hu hv hs odd

/-- Product closure for arbitrary supplied resolutions. -/
theorem closure (hm : ExistsAt m) (hn : ExistsAt n) (pos : 1 ≤ n) :
    ExistsAt (m*n) := by
  exact closure_proof hm hn pos

/-- An unconditional family beyond powers of three. -/
theorem codes (a b : ℕ) (ha : 1 ≤ a) :
    let q := 15^a * 3^b
    ∃ D : Blocks q ((q-1)/2), Uniform D 3 2 ∧ Full D ∧ Affine.Realized 3 D ∧
      Attains 3 (cubic (extend D)) ∧ Optimal q 3 ((q+1)/2) := by
  exact codes_proof a b ha

end ParticleLoss.KirkmanProduct
