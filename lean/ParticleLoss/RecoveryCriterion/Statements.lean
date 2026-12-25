/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.RecoveryCriterion.Equivalence

@[expose] public section
noncomputable section

namespace ParticleLoss.RecoveryCriterion
open Finset Matrix ParticleLoss.Bound
open scoped ComplexConjugate

variable {q N t K : ℕ} {I A E : Type} [Fintype I] [Fintype A] [Fintype E]
variable [DecidableEq A] [DecidableEq E]

/-- Sufficiency of the common matrix conditions, including a singular
lost state. A decoder returning a logical state needs a logical label. -/
theorem common_corrects {V : Split I A E} {W : Fin K → I → ℂ} {G : E → E → ℂ}
    (hk : 0 < K) (hn : Normalized V) (ho : Orth W) (hc : Common V W G) :
    Corrects V W := by
  exact common_corrects_proof hk hn ho hc

/-- The correction criterion at a positive logical dimension,
tested on every unit vector of the encoded span. -/
theorem correction_iff {V : Split I A E} {W : Fin K → I → ℂ}
    (hk : 0 < K) (hn : Normalized V) (ho : Orth W) (he : Polarization.Expands V W) :
    Corrects V W ↔ ∃ G, Polarization.SameMarginal V W G := by
  exact correction_iff_proof hk hn ho he

/-- The unreported loss criterion in both square-free sectors. -/
theorem square_criterion (fermion : Bool) (ht : t ≤ N) (hk : 0 < K)
    {W : Fin K → Nested.Sector q N → ℂ} (ho : Orth W) :
    Corrects (Nested.splitLoss q N t fermion) W ↔
      ∃ G, Polarization.SameMarginal (Nested.splitLoss q N t fermion) W G := by
  exact square_criterion_proof fermion ht hk ho

/-- The unreported loss criterion in the unrestricted sector. -/
theorem boson_criterion (ht : t ≤ N) (hk : 0 < K)
    {W : Fin K → Boson.Occ q N → ℂ} (ho : Orth W) :
    Corrects (Boson.splitLoss q N t) W ↔
      ∃ G, Polarization.SameMarginal (Boson.splitLoss q N t) W G := by
  exact boson_criterion_proof ht hk ho

end ParticleLoss.RecoveryCriterion
