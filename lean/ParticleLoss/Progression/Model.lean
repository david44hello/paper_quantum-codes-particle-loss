/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Nested.Model
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat

@[expose] public section
noncomputable section

namespace ParticleLoss.Progression
open Finset Nested
open scoped ComplexConjugate

variable {q n m r N t K : ℕ}

def modulus (N : ℕ) : ℕ := (range N).lcm Nat.succ

/-- For strengths 1 through N−1 the part containing B is a Steiner
system. The parts at the next lower strength partition each such system.
Representing a partition by its part at each block avoids any numbering
of the systems at a level. -/
structure Resolution (q N : ℕ) where
  part : ℕ → Sector q N → Finset (Sector q N)
  own : ∀ r, 1 ≤ r → r < N → ∀ B, B ∈ part r B
  same : ∀ r, 1 ≤ r → r < N → ∀ B C, C ∈ part r B → part r C = part r B
  refine : ∀ r, 1 ≤ r → r+1 < N → ∀ B, part r B ⊆ part (r+1) B
  steiner : ∀ r, 1 ≤ r → r < N → ∀ B, ∀ T : Sector q r,
    ∃! C, C ∈ part r B ∧ T.val ⊆ C.val

/-- Explicit external input from Peter Keevash, The existence of designs II,
arXiv:1802.05900v1 (UNREFEREED), page 3, Theorem 1.3 and the preceding
definition. The fixed block size is N and the ground-set size is q.
There is no numerical value asserted for the threshold. -/
def CompleteResolutionInput (N : ℕ) : Prop :=
  ∃ q₀, ∀ q : ℕ, q₀ < q → Nat.ModEq (modulus N) q N → Nonempty (Resolution q N)

/-- A maximum is witnessed by an encoder and bounds all competing encoders. -/
def Maximum (q N t : ℕ) (fermion : Bool) (K : ℕ) : Prop :=
  (∃ W : Fin K → Sector q N → ℂ, Corrects (splitLoss q N t fermion) W) ∧
  ∀ L, ∀ W : Fin L → Sector q N → ℂ, Corrects (splitLoss q N t fermion) W → L ≤ K

end ParticleLoss.Progression
