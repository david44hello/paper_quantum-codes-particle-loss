/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Padding.Embeddings

@[expose] public section
noncomputable section

namespace ParticleLoss.Padding
open Finset Nested
open scoped ComplexConjugate

variable {q u m N t K : ℕ} {I I' A A' E E' : Type}

/-- Extend a recovery to a larger survivor space. The complementary
coordinate subspace can be sent to a fixed logical state. -/
theorem transport [Fintype I] [Fintype I'] [Fintype A] [Fintype A']
    [Fintype E] [Fintype E'] [DecidableEq A] [DecidableEq A']
    {V : Split I A E} {V' : Split I' A' E'} {W : Fin K → I → ℂ}
    {ι : I ↪ I'} {α : A ↪ A'} {ε : E ↪ E'} (hc : Compatible ι α ε V V')
    (hk : 0 < K) (h : Corrects V W) : Corrects V' (pushCode ι W) := by
  exact transport_proof hc hk h

/-- Vacant modes preserve every split coefficient, including its sign. -/
theorem vacant_compatible (h : u ≤ q) (N t : ℕ) (fermion : Bool) :
    Compatible (vacant h N) (vacant h (N-t)) (vacant h t)
      (splitLoss u N t fermion) (splitLoss q N t fermion) := by
  exact vacant_compatible_proof h N t fermion

/-- The square-free bosonic split is the restriction of the unrestricted one. -/
theorem uncapped_compatible (q N t : ℕ) (ht : t ≤ N) :
    Compatible (uncapped q N) (uncapped q (N-t)) (uncapped q t)
      (splitLoss q N t false) (Boson.splitLoss q N t) := by
  exact uncapped_compatible_proof q N t ht

/-- The same dimension survives padding with empty modes. -/
theorem leave_vacant (hu : u ≤ q) (hk : 0 < K) (fermion : Bool)
    {W : Fin K → Sector u N → ℂ} (h : Corrects (splitLoss u N t fermion) W) :
    Corrects (splitLoss q N t fermion) (pushCode (vacant hu N) W) := by
  exact leave_vacant_proof hu hk fermion h

/-- Full symmetric output recovery for the hard-core encoder. -/
theorem hard_core_boson (ht : t ≤ N) (hk : 0 < K)
    {W : Fin K → Sector q N → ℂ} (h : Corrects (splitLoss q N t false) W) :
    Corrects (Boson.splitLoss q N t) (pushCode (uncapped q N) W) := by
  exact hard_core_boson_proof ht hk h

end ParticleLoss.Padding
