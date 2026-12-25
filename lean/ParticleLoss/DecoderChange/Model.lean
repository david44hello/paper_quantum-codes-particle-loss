/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Binary.Model

/-! # Decoder coordinates for two-mode one-particle loss -/
@[expose] public section
noncomputable section

namespace ParticleLoss.DecoderChange
open Finset Matrix ParticleLoss.Binary ParticleLoss.Boson
open scoped ComplexConjugate
variable {n K r : ℕ} {S : Type} [Fintype S]

def encodeWord (n : ℕ) (C : TwoMode.Encoder K) : Fin K → H (n+1) :=
  fun k => physical (n+1) (C k)

def decoder (n : ℕ) (R : TwoMode.Recovery K r) : Recovery K (Occ 2 n) (Fin r) :=
  fun a x Y => R a x (index Y) / root n (index Y)

def rawDecoder (R : Recovery K (Occ 2 n) S) : TwoMode.Recovery K (Fintype.card S) :=
  fun a x i => ∑ Y, if index Y = i then root n i * R ((Fintype.equivFin S).symm a) x Y else 0

def rawWord (v : H n) : TwoMode.Word :=
  fun i => ∑ Y, if index Y = i then v Y / root n i else 0

end ParticleLoss.DecoderChange
