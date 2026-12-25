/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Ordered.Boson
public import ParticleLoss.Ordered.Square
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Ordered
open Finset Nested SquareFree
open scoped ComplexConjugate
variable {q N t : ℕ}

/-- The annihilation formula on all input cross terms. -/
theorem bose_channel_proof (ht : t ≤ N) (v w : Boson.Occ q N → ℂ) (Y Z : Boson.Occ q (N-t)) :
    Damping.traceLost (Boson.splitLoss q N t) v w Y Z =
      (N.choose t : ℂ)⁻¹ * ∑ E : Boson.Occ q t,
        (boseImage v E Y * conj (boseImage w E Z)) / (multiplicity E.toMultiset : ℂ) := by
  unfold Damping.traceLost
  rw [mul_sum]
  apply sum_congr rfl
  intro E _
  rw [bose_entry_proof ht, bose_entry_proof ht, map_mul, map_mul, conj_scale,
    conj_scale, mul_mul_mul_comm, mul_mul_mul_comm (scale _) (scale _) (scale _),
    scale_sq, scale_sq, div_eq_mul_inv]
  ring

/-- For both square-free sectors all loss factorials are one. -/
theorem square_channel_proof (ht : t ≤ N) (fermion : Bool) (v w : Sector q N → ℂ)
    (Y Z : Sector q (N-t)) :
    Damping.traceLost (splitLoss q N t fermion) v w Y Z =
      (N.choose t : ℂ)⁻¹ * ∑ E : Sector q t,
        squareImage fermion v E Y * conj (squareImage fermion w E Z) := by
  unfold Damping.traceLost
  rw [mul_sum]
  apply sum_congr rfl
  intro E _
  rw [square_entry_proof ht, square_entry_proof ht, map_mul, conj_scale,
    mul_mul_mul_comm, scale_sq]

end ParticleLoss.Ordered
