/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.AllLosses.Proof

@[expose] public section
noncomputable section

namespace ParticleLoss.AllLosses
open Finset Matrix ParticleLoss.Bound ParticleLoss.Entropy ParticleLoss.Input
open ParticleLoss.Covariance ParticleLoss.Power ParticleLoss.Raw ParticleLoss.Tensor
open scoped ComplexOrder ComplexConjugate
variable {I A E : Type} [Fintype I] [Fintype A] [Fintype E]
variable [DecidableEq I] [DecidableEq A] [DecidableEq E]
variable {V : Split I A E} {q N m t : ℕ} {X : Modes q}

omit [DecidableEq A] [DecidableEq E] in
theorem outputs (hl : LinearSplit V) (hn : Normalized V)
    (M : Matrix I I ℂ) (hm : Density M) : Both V M := by
  exact outputs_proof hl hn M hm

theorem boson (ht : t ≤ N) (M : Matrix (Boson.Occ q N) (Boson.Occ q N) ℂ)
    (hm : Density M) : Both (Boson.splitLoss q N t) M := by
  exact boson_proof ht M hm

theorem square_free (ht : t ≤ N) (fermion : Bool)
    (M : Matrix (Nested.Sector q N) (Nested.Sector q N) ℂ)
    (hm : Density M) : Both (Nested.splitLoss q N t fermion) M := by
  exact square_free_proof ht fermion M hm

/-- Input-sector stability suffices. The output sectors only need isometric embeddings. -/
theorem invariant (T : Expansion q I) (L : Expansion q A) (R : Expansion q E)
    (hg : Groups T L R N m t V) (hc : Coords T N) (hl : Coords L m) (hr : Coords R t)
    (hi : Raw.Isometry T N) (ha : Raw.Isometry L m) (he : Raw.Isometry R t)
    (hx : Xᴴ * X = 1) (hs : Stable T N X) (lin : LinearSplit V) (hn : Normalized V)
    (M : Matrix I I ℂ) (hm : Density M) : Unchanged V (sector T N X) M := by
  exact invariant_proof T L R hg hc hl hr hi ha he hx hs lin hn M hm

theorem hard_core (ht : t ≤ N) (hx : Xᴴ * X = 1)
    (hs : Stable (squareFree (q := q) (N := N) false) N X)
    (M : Matrix (Nested.Sector q N) (Nested.Sector q N) ℂ) (hm : Density M) :
    Unchanged (Nested.splitLoss q N t false)
      (sector (squareFree (q := q) (N := N) false) N X) M := by
  exact hard_core_proof ht hx hs M hm

end ParticleLoss.AllLosses
