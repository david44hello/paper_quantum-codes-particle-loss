/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.RecoveryCriterion.Decoder
public import ParticleLoss.Polarization.Statements
public import ParticleLoss.Boson.Statements

@[expose] public section
noncomputable section

namespace ParticleLoss.RecoveryCriterion
open Finset Matrix ParticleLoss.Bound
open scoped ComplexConjugate

variable {q N t K : ℕ} {I A E : Type} [Fintype I] [Fintype A] [Fintype E]
variable [DecidableEq A] [DecidableEq E]

theorem correction_iff_proof {V : Split I A E} {W : Fin K → I → ℂ}
    (hk : 0 < K) (hn : Normalized V) (ho : Orth W) (he : Polarization.Expands V W) :
    Corrects V W ↔ ∃ G, Polarization.SameMarginal V W G := by
  constructor
  · intro h
    obtain ⟨G,hc⟩ := ParticleLoss.Bound.recovery_common h
    exact ⟨G,(Polarization.same_iff_common ho he).mpr hc⟩
  · rintro ⟨G,hG⟩
    exact common_corrects_proof hk hn ho ((Polarization.same_iff_common ho he).mp hG)

theorem square_criterion_proof (fermion : Bool) (ht : t ≤ N) (hk : 0 < K)
    {W : Fin K → Nested.Sector q N → ℂ} (ho : Orth W) :
    Corrects (Nested.splitLoss q N t fermion) W ↔
      ∃ G, Polarization.SameMarginal (Nested.splitLoss q N t fermion) W G := by
  constructor
  · intro h
    obtain ⟨G,hc⟩ := ParticleLoss.Bound.recovery_common h
    exact ⟨G,(Polarization.square_free_iff fermion ho).mpr hc⟩
  · rintro ⟨G,hG⟩
    exact common_corrects_proof hk (SquareFree.normalized_split ht fermion) ho
      ((Polarization.square_free_iff fermion ho).mp hG)

theorem boson_criterion_proof (ht : t ≤ N) (hk : 0 < K)
    {W : Fin K → Boson.Occ q N → ℂ} (ho : Orth W) :
    Corrects (Boson.splitLoss q N t) W ↔
      ∃ G, Polarization.SameMarginal (Boson.splitLoss q N t) W G := by
  constructor
  · intro h
    obtain ⟨G,hc⟩ := ParticleLoss.Bound.recovery_common h
    exact ⟨G,(Polarization.boson_iff ho).mpr hc⟩
  · rintro ⟨G,hG⟩
    exact common_corrects_proof hk (Boson.normalized_split ht) ho
      ((Polarization.boson_iff ho).mp hG)

end ParticleLoss.RecoveryCriterion
