/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Rates.Model
public import ParticleLoss.Separated.Model

/-! # A lower bound from maximal separated families

The shadow comprises the possible surviving sets. Every block in the
ambient sector contains at least one member of the shadow of a maximal
packing. Counting extensions gives a uniform lower bound on its size.
-/

@[expose] public section
noncomputable section

namespace ParticleLoss.Growth
open Finset Nested Rates
variable {q N t : ℕ}

def shadow (F : Finset (Sector q N)) (t : ℕ) : Finset (Finset (Fin q)) :=
  F.biUnion fun B => B.val.powersetCard (N-t)

def Covers (F : Finset (Sector q N)) (t : ℕ) : Prop :=
  ∀ B : Sector q N, ∃ Y ∈ shadow F t, Y ⊆ B.val

def extensions (t : ℕ) (Y : Finset (Fin q)) : Finset (Finset (Fin q)) :=
  (Yᶜ.powersetCard t).image (fun T => Y ∪ T)

end ParticleLoss.Growth
