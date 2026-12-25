/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Polarization.Bound

@[expose] public section
noncomputable section

namespace ParticleLoss.Polarization
open Finset Nested
open scoped ComplexConjugate

variable {q N t K : ℕ} {I A E : Type} [Fintype I] [Fintype A]

/-- Polarization of all entries of the lost state. -/
theorem same_iff_common {V : Split I A E} {W : Fin K → I → ℂ} {G : E → E → ℂ}
    (ho : Orth W) (he : Expands V W) :
    SameMarginal V W G ↔ Common V W G := by
  exact same_iff_common_proof ho he

/-- Polarization for the square-free split. -/
theorem square_free_iff (fermion : Bool) {W : Fin K → Sector q N → ℂ}
    {G : Sector q t → Sector q t → ℂ} (ho : Orth W) :
    SameMarginal (splitLoss q N t fermion) W G ↔
      Common (splitLoss q N t fermion) W G := by
  exact square_free_iff_proof fermion ho

/-- Polarization for the unrestricted split. -/
theorem boson_iff {W : Fin K → Boson.Occ q N → ℂ}
    {G : Boson.Occ q t → Boson.Occ q t → ℂ} (ho : Orth W) :
    SameMarginal (Boson.splitLoss q N t) W G ↔
      Common (Boson.splitLoss q N t) W G := by
  exact boson_iff_proof ho

/-- Corollary 5, upper bound for any subspace presented by an orthonormal
basis, including dimension zero. -/
theorem marginal_bound (hq : N ≤ q) (ht : 1 ≤ t) (hh : 2*t ≤ N)
    {W : Fin K → Sector q N → ℂ} {G : Sector q t → Sector q t → ℂ}
    (ho : Orth W) (h : SameMarginal (splitLoss q N t true) W G) :
    K * q.choose t ≤ q.choose (N-t) := by
  exact marginal_bound_proof hq ht hh ho h

end ParticleLoss.Polarization
