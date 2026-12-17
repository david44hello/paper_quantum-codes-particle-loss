/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Physical.Sectors

@[expose] public section
noncomputable section

namespace ParticleLoss.Physical
open Finset Matrix Entropy Input
open scoped ComplexConjugate ComplexOrder
variable {I A E S : Type} {K q N t : ℕ}
variable [Fintype I] [Fintype A] [Fintype E] [DecidableEq I] [DecidableEq A]
variable {V : Split I A E} {W : Fin K → I → ℂ}

theorem supported_iff (ho : Orth W) (M : Matrix I I ℂ) :
    Supported W M ↔ ∃ X, M = insertCode W X := by
  exact supported_iff_proof ho M

/-- Re-encoding the decoder output works even for arbitrary matrices
supported on the code, with no positivity hypothesis. -/
theorem reencode (hl : LinearSplit V) (h : Corrects V W) :
    ∃ (S : Type) (_ : Fintype S) (F : S → Matrix I A ℂ), IsChannel F ∧
      ∀ M, Supported W M → send F (send (keep V) M) = M := by
  exact reencode_proof hl h

/-- Physical recovery with a nonempty logical register for the reverse direction. -/
theorem equivalent (hk : 0 < K) (hl : LinearSplit V) :
    Restores V W ↔ Corrects V W := by
  exact equivalent_proof hk hl

theorem boson (hk : 0 < K) (W : Fin K → Boson.Occ q N → ℂ) :
    Restores (Boson.splitLoss q N t) W ↔ Corrects (Boson.splitLoss q N t) W := by
  exact boson_proof hk W

theorem square (hk : 0 < K) (W : Fin K → Nested.Sector q N → ℂ) (fermion : Bool) :
    Restores (Nested.splitLoss q N t fermion) W ↔ Corrects (Nested.splitLoss q N t fermion) W := by
  exact square_proof hk W fermion

end ParticleLoss.Physical
