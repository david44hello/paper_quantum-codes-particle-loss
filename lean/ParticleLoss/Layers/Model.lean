/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Ladder.Model

/-! # Orthogonal layers of symmetric tensors -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Layers
open Finset Matrix ParticleLoss.Boson ParticleLoss.Okada ParticleLoss.Ladder
open scoped ComplexConjugate
variable {q N n K j : ℕ}

/-- Eigenvalue of the contraction followed by its adjoint. -/
def value (q n j : ℕ) : ℝ := ((n:ℝ)-j) * (n+(j:ℝ)+q-1)

/-- A lift of a projection from the preceding degree, normalized by
the eigenvalue for the new degree. -/
def lifted (j : ℕ) (F : Endo q n →ₗ[ℂ] Endo q n) : Endo q (n+1) →ₗ[ℂ] Endo q (n+1) :=
  (value q (n+1) j : ℂ)⁻¹ • ((raiseBoth q n).comp (F.comp (contract q n)))

/-- The last projection is the orthogonal difference after removing
the lifted components. Only indices from zero through the degree are used. -/
def part (q : ℕ) : (n : ℕ) → ℕ → Endo q n →ₗ[ℂ] Endo q n
  | 0, _ => LinearMap.id
  | n+1, j =>
    if j < n+1 then lifted j (part q n j)
    else LinearMap.id - ∑ k ∈ range (n+1), lifted k (part q n k)

end ParticleLoss.Layers
