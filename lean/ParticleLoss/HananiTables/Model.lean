/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiCodes.Model

/-! # Cyclic near resolutions with one or more starting classes

Read each table from its low byte upward. The points are ordered by
copy, then cyclic coordinate. Infinity comes last. Each table gives
ordinary rows only. Zero marks the omission. In the residual row
the first half of the copies split into cosets of order three.
-/

@[expose] public section
noncomputable section

namespace ParticleLoss.HananiTables
open Finset Hanani HananiGlue HananiDevelopment

def unpack {t c p : ℕ} (digits : Fin t → ℕ) (i : Fin t) (x : Point (Fin c) (Fin p)) : ℕ :=
  let j := match x with
    | none => c*p
    | some (b,y) => b.val*p+y.val
  digits i / 256^j % 256

def lastRow {c p : ℕ} : Point (Fin c) (Fin p) → ℕ
  | none => 0
  | some (b,y) => if b.val < c/2 then 1+b.val*(p/3)+y.val%(p/3) else 0

def row4 : Fin 4 → Point (Fin 8) (Fin 3) → ℕ :=
  unpack ![0x03020101040602010504080605030702030408060705080700,
    0x07080301010202040607060103020305050408040500070608,
    0x04020307040608020101020504010503060300080705070806,
    0x06060804050704050207010103030200050108060708020304]

def row6 : Fin 2 → Point (Fin 4) (Fin 9) → ℕ :=
  unpack ![0x05010b0308060a0604010205090801030702040906050809070a0c0b03020c0c04070b0a00,
    0x040601070509010503040a020b010308020206080806090c070a07000a0c030c0b0905040b]

def row10 : Fin 2 → Point (Fin 4) (Fin 15) → ℕ :=
  unpack ![0x14021101080c02100b030f030d130a0104050b0106100a0911040e0214030405080f070c07070609080d050e06121013110a12140f0b090e130c120d00,
    0x141406130d0212040108080601030b040a02070e020e030f05010709050c11070406090a0503100d0c0b14080f0012120d0a0c130b0e1310110911100f]

def row11 : Fin 1 → Point (Fin 2) (Fin 33) → ℕ :=
  unpack ![0x16140803040b01030c0713120208020703050d1105010e1009040a0606011602040f10150e050a08120a1007140e0b150906120d13151111130c0d0c0f16090b140f00]

def row13 : Fin 1 → Point (Fin 2) (Fin 39) → ℕ :=
  unpack ![0x1a150204010213021a040803070d0912160a09100107190f0b0e0c04060a01030805050611140b031708090b18120e1919110d1a1412170c0f13150f151006170a1016130d140e181605070c181100]

def row17 : Fin 1 → Point (Fin 2) (Fin 51) → ℕ :=
  unpack ![0x2210070c1904182009050c0b0a1f0f0d15010203120709160a0e1c0208142206080b060317030d05051a02010604131b112104012121181d111c1a0e0d10141c0a0717141e201e1d0f1b0e091812171e15101a19110f221f1516191f1d130b1213081b160c2000]

def row29 : Fin 1 → Point (Fin 2) (Fin 87) → ℕ :=
  unpack ![0x3a0417323001050a24021018391c0f38031d1b2a14121d19270e0b0f15130d19153418111b03010e07071102140625090c13290a1c220206070b05170410201e1a2321120d04011f060c263a1a0335082f08162c09162805321e31382e1e132f0f221f262137262f2d3324362e112a1f322b2e2d35311d3909150d27231424283010292c25251a2734302c20310a1708292a280e162d362b0c3821363520373a3733340b12231b192b2239331c1800]

def covered : Finset ℕ := {4,6,10,11,13,17,29}

def remaining : Finset ℕ := {8,14,18,22,26,46}

end ParticleLoss.HananiTables
