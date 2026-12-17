/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.EightyFive.Model

/-! # Additional translated near parallel rows

Ordinary rows use the low-byte format of HananiTables.unpack.
The first half of the copies supply the residual cosets.
-/

@[expose] public section
noncomputable section

namespace ParticleLoss.OneOhNine
open Finset Hanani HananiGlue HananiDevelopment
open HananiTables

def row18 : Fin 2 → Point (Fin 4) (Fin 27) → ℕ :=
  unpack ![0x2406160d0204070611080a052414201a05030a041f0c1513091113122103020118171d090e0c04030f05061c010b011012231d080b070224150c1b0b19081c1a19091e0e17221016181b0d140f0a070f0e0d22171e1520101322161a2021121f1814211f1c1e1d1923111b2300,
    0x24050315141006181f032211131d17040d070b070a0a0910120302040e012318080206201c21050224170f19041d051a1e1b080101090b0c0611190a160c16151c0b0f13140d0d0e0c120f070e081b091a001e1211212022201a1f1416131522211e1c192423231b1f1810171d]

def covered : Finset ℕ := {18}

def remaining : Finset ℕ := {8,22,26,46}

end ParticleLoss.OneOhNine
