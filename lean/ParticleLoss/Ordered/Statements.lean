/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Ordered.Channel

@[expose] public section
noncomputable section

namespace ParticleLoss.Ordered
open Finset Nested SquareFree
open scoped ComplexConjugate
variable {q N t : ℕ}

/-- Any order gives the same bosonic coefficient, including repeated modes. -/
theorem bose_product (v : Fock q) (L : List (Fin q)) (Y : Multiset (Fin q)) :
    let E : Multiset (Fin q) := L
    bose v L Y =
      (Real.sqrt ((multiplicity E * Boson.ways (Y+E) E : ℕ) : ℝ) : ℂ) * v (Y+E) := by
  exact bose_product_proof v L Y

/-- In increasing order only crossings of survivors and lost labels remain. -/
theorem square_product (fermion : Bool) (v : Binary q) (L : List (Fin q))
    (hs : L.Pairwise (· < ·)) (Y : Finset (Fin q)) :
    square fermion v L Y = if Disjoint Y L.toFinset then
      parity fermion Y L.toFinset * v (Y ∪ L.toFinset) else 0 := by
  exact square_product_proof fermion v L hs Y

theorem bose_entry (ht : t ≤ N) (v : Boson.Occ q N → ℂ)
    (E : Boson.Occ q t) (Y : Boson.Occ q (N-t)) :
    Boson.splitLoss q N t v Y E =
      scale (N.choose t) * scale (multiplicity E.toMultiset) * boseImage v E Y := by
  exact bose_entry_proof ht v E Y

theorem square_entry (ht : t ≤ N) (fermion : Bool) (v : Sector q N → ℂ)
    (E : Sector q t) (Y : Sector q (N-t)) :
    splitLoss q N t fermion v Y E = scale (N.choose t) * squareImage fermion v E Y := by
  exact square_entry_proof ht fermion v E Y

/-- The annihilation formula on all input cross terms. -/
theorem bose_channel (ht : t ≤ N) (v w : Boson.Occ q N → ℂ) (Y Z : Boson.Occ q (N-t)) :
    Damping.traceLost (Boson.splitLoss q N t) v w Y Z =
      (N.choose t : ℂ)⁻¹ * ∑ E : Boson.Occ q t,
        (boseImage v E Y * conj (boseImage w E Z)) / (multiplicity E.toMultiset : ℂ) := by
  exact bose_channel_proof ht v w Y Z

/-- For both square-free sectors all loss factorials are one. -/
theorem square_channel (ht : t ≤ N) (fermion : Bool) (v w : Sector q N → ℂ)
    (Y Z : Sector q (N-t)) :
    Damping.traceLost (splitLoss q N t fermion) v w Y Z =
      (N.choose t : ℂ)⁻¹ * ∑ E : Sector q t,
        squareImage fermion v E Y * conj (squareImage fermion w E Z) := by
  exact square_channel_proof ht fermion v w Y Z

end ParticleLoss.Ordered
