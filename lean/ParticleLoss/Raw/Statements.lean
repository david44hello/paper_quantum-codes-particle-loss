/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Raw.Trace

/-! # Isometry, erasure at arbitrary positions and independent losses
for both statistics. All identities hold on arbitrary
cross terms, including off-diagonal matrix units. -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Raw
open Finset Nested Tensor Damping
open scoped ComplexConjugate
variable {q N t m : ℕ} {A I E : Type}

theorem boson_isometry (v w : Boson.Occ q N → ℂ) :
    (∑ Y : Tuple q N, symmetric v (List.ofFn Y) * conj (symmetric w (List.ofFn Y))) =
      ∑ B, v B * conj (w B) := by
  exact boson_isometry_proof v w

theorem boson_survivors (ht : t ≤ N) (v w : Boson.Occ q N → ℂ)
    (σ : Equiv.Perm (Fin (N-t+t))) (Y Z : Tuple q (N-t)) :
    survivors σ (symmetric v) (symmetric w) Y Z =
      expand symmetric (traceLost (Boson.splitLoss q N t) v w) Y Z := by
  exact boson_survivors_proof ht v w σ Y Z

theorem boson_lost (ht : t ≤ N) (v w : Boson.Occ q N → ℂ)
    (σ : Equiv.Perm (Fin (N-t+t))) (L R : Tuple q t) :
    lost σ (symmetric v) (symmetric w) L R =
      expand symmetric (marginal (Boson.splitLoss q N t v) (Boson.splitLoss q N t w)) L R := by
  exact boson_lost_proof ht v w σ L R

theorem boson_count (ht : t ≤ N) (γ : ℝ) (v w : Boson.Occ q N → ℂ)
    (σ : Sector N t → Equiv.Perm (Fin (N-t+t))) (Y Z : Tuple q (N-t)) :
    (∑ P, (trial γ P.val : ℂ) * survivors (σ P) (symmetric v) (symmetric w) Y Z) =
      (probability γ N t : ℂ) * expand symmetric (traceLost (Boson.splitLoss q N t) v w) Y Z := by
  exact boson_count_proof ht γ v w σ Y Z

theorem square_isometry (fermion : Bool) (v w : Sector q N → ℂ) :
    (∑ Y : Tuple q N, squareFree fermion v (List.ofFn Y) * conj (squareFree fermion w (List.ofFn Y))) =
      ∑ B, v B * conj (w B) := by
  exact square_isometry_proof fermion v w

theorem square_survivors (ht : t ≤ N) (fermion : Bool) (v w : Sector q N → ℂ)
    (σ : Equiv.Perm (Fin (N-t+t))) (Y Z : Tuple q (N-t)) :
    survivors σ (squareFree fermion v) (squareFree fermion w) Y Z =
      expand (squareFree fermion) (traceLost (splitLoss q N t fermion) v w) Y Z := by
  exact square_survivors_proof ht fermion v w σ Y Z

theorem square_lost (ht : t ≤ N) (fermion : Bool) (v w : Sector q N → ℂ)
    (σ : Equiv.Perm (Fin (N-t+t))) (L R : Tuple q t) :
    lost σ (squareFree fermion v) (squareFree fermion w) L R =
      expand (squareFree fermion) (marginal (splitLoss q N t fermion v) (splitLoss q N t fermion w)) L R := by
  exact square_lost_proof ht fermion v w σ L R

theorem square_count (ht : t ≤ N) (γ : ℝ) (fermion : Bool) (v w : Sector q N → ℂ)
    (σ : Sector N t → Equiv.Perm (Fin (N-t+t))) (Y Z : Tuple q (N-t)) :
    (∑ P, (trial γ P.val : ℂ) * survivors (σ P) (squareFree fermion v) (squareFree fermion w) Y Z) =
      (probability γ N t : ℂ) * expand (squareFree fermion) (traceLost (splitLoss q N t fermion) v w) Y Z := by
  exact square_count_proof ht γ fermion v w σ Y Z

end ParticleLoss.Raw
