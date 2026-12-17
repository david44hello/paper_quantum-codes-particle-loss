/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Tensor.Grouping

@[expose] public section
noncomputable section

namespace ParticleLoss.Tensor
open Finset Nested SquareFree Ordered
open scoped ComplexConjugate
variable {q N t : ℕ}

theorem orientations (fermion : Bool) (Y E : StringOf q) (hd : (Y ++ E).Nodup) :
    orient fermion (Y ++ E) =
      orient fermion Y * orient fermion E * parity fermion Y.toFinset E.toFinset := by
  exact orientations_proof fermion Y E hd

theorem symmetric_perm (v : Boson.Occ q N → ℂ) {L M : StringOf q} (h : L.Perm M) :
    symmetric v L = symmetric v M := by
  exact symmetric_perm_proof v h

theorem square_swap (fermion : Bool) (v : Sector q N → ℂ)
    (A B : StringOf q) (i j : Fin q) :
    squareFree fermion v (A ++ i :: j :: B) =
      (if fermion then -1 else 1) * squareFree fermion v (A ++ j :: i :: B) := by
  exact square_swap_proof fermion v A B i j

theorem symmetric_cross (v w : Boson.Occ q N → ℂ)
    {P Q : List (Fin q × Fin q)} (h : P.Perm Q) :
    cross (symmetric v) (symmetric w) P = cross (symmetric v) (symmetric w) Q := by
  exact symmetric_cross_proof v w h

theorem square_cross (fermion : Bool) (v w : Sector q N → ℂ)
    {P Q : List (Fin q × Fin q)} (h : P.Perm Q) :
    cross (squareFree fermion v) (squareFree fermion w) P =
      cross (squareFree fermion v) (squareFree fermion w) Q := by
  exact square_cross_proof fermion v w h

/-- Splitting the raw tensor into two ordered groups yields the
occupation isometry, including the multiplicity factors. -/
theorem symmetric_group (ht : t ≤ N) (v : Boson.Occ q N → ℂ)
    (Y E : StringOf q) (hy : Y.length = N-t) (he : E.length = t) :
    symmetric v (Y ++ E) =
      symmetric (fun A => symmetric (Boson.splitLoss q N t v A) E) Y := by
  exact symmetric_group_proof ht v Y E hy he

theorem square_group (ht : t ≤ N) (fermion : Bool) (v : Sector q N → ℂ)
    (Y E : StringOf q) (hy : Y.length = N-t) (he : E.length = t) :
    squareFree fermion v (Y ++ E) = squareFree fermion
      (fun A => squareFree fermion (splitLoss q N t fermion v A) E) Y := by
  exact square_group_proof ht fermion v Y E hy he

end ParticleLoss.Tensor
