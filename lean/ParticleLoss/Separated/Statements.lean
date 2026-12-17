/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Separated.Code

/-! # Correction for general separated binary families -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Separated
open Finset Nested Balance
open scoped ComplexConjugate
variable {q N t K : ℕ} {F : Finset (Sector q N)}

theorem distance (F : Finset (Sector q N)) (t : ℕ) :
    Packing F t ↔ ∀ B ∈ F, ∀ C ∈ F, B ≠ C →
      t+1 ≤ ((B.val \ C.val).card + (C.val \ B.val).card) / 2 := by
  exact distance_proof F t

theorem probabilities (ht : t ≤ N) (B : F) :
    Probability (prob F t B) := by
  exact probabilities_proof ht B

/-- Different lost patterns have no coherence on a separated family.
The diagonal formula also retains the cross terms between codewords. -/
theorem loss_matrix (ht : t ≤ N) (hs : Packing F t) (fermion : Bool)
    {v w : Sector q N → ℂ} (hv : Supported F v) (hw : Supported F w) (T U : Sector q t) :
    marginal (splitLoss q N t fermion v) (splitLoss q N t fermion w) T U =
      if T = U then ∑ B : F, (prob F t B T : ℂ) * (v B.val * conj (w B.val)) else 0 := by
  exact loss_matrix_proof ht hs fermion hv hw T U

theorem orthogonal {μ : Fin K → F → ℝ} (h : Balanced (prob F t) μ) :
    Orth (encoder F μ) := by
  exact orthogonal_proof h

theorem common (ht : t ≤ N) (hs : Packing F t) (fermion : Bool)
    {μ : Fin K → F → ℝ} (h : Balanced (prob F t) μ) (k : Fin K) :
    Common (splitLoss q N t fermion) (encoder F μ)
      (fun T U => if T = U then (mix (prob F t) (μ k) T : ℂ) else 0) := by
  exact common_proof ht hs fermion h k

/-- The general cap-one guarantee, without a nested design.
The same nonnegative words work for hard-core bosons and fermions. -/
theorem guarantee (ht : t ≤ N) (hf : F.Nonempty) (hs : Packing F t) :
    0 < F.card ⌈/⌉ q.choose t ∧
    ∃ μ : Fin (F.card ⌈/⌉ q.choose t) → F → ℝ, Balanced (prob F t) μ ∧
      (∀ k, Supported F (encoder F μ k)) ∧
      ∀ fermion : Bool, Corrects (splitLoss q N t fermion) (encoder F μ) := by
  exact guarantee_proof ht hf hs

end ParticleLoss.Separated
