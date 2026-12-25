/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiTables.Model

/-! # Additional translated near parallel rows

Ordinary rows use the low-byte format of HananiTables.unpack.
The first half of the copies supply the residual cosets.
-/

@[expose] public section
noncomputable section

namespace ParticleLoss.EightyFive
open Finset Hanani HananiGlue HananiDevelopment
open HananiTables

def row14 : Fin 2 → Point (Fin 4) (Fin 21) → ℕ :=
  unpack ![0x1c16130c0e08070d0c080a100a12120d0f1011090b170102030513161a0402090f060b0d09051406071907040508030b0e010c1c1802041117060114150a031519171b160f1c10141813151b111b181a19120e1a00,
    0x1c0613021214011707010819050c1418110809071c0b030c16160213061c151b031005110910010a030d0b040f050204170a0e0e090d0608120f07151a1804001a1419150a0c11171312191018160e1b1b0f1a0b0d]

def covered : Finset ℕ := {14}

def remaining : Finset ℕ := {8,18,22,26,46}

end ParticleLoss.EightyFive
