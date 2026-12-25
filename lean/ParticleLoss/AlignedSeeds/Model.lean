/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Alignment.Model
public import ParticleLoss.ResidualFactors.Model

/-! # A fourteen-point seed with four shared rows -/
@[expose] public section
noncomputable section

namespace ParticleLoss.AlignedSeeds
open Finset ParticleLoss.Relabel ParticleLoss.Families ParticleLoss.Alignment
open ParticleLoss.StemGlue ParticleLoss.Tripling
variable {V R : Type} {v : ℕ}

/-- Cell colors, least significant digit first. The first four rows
close on points zero to three. The remaining rows need no symmetry. -/
def digits : ℕ → ℕ
  | 0 => 53324521410000
  | 1 => 63564425321100
  | 2 => 64332546521010
  | 3 => 32566454320110
  | 4 => 21201330002121
  | 5 => 32122101203010
  | 6 => 20221132013100
  | 7 => 1021223321010
  | 8 => 22031210110320
  | 9 => 1221110232003
  | 10 => 21320100112302
  | 11 => 3112202213100
  | 12 => 31021201210023
  | 13 => 11003223212100
  | 14 => 12321001321002
  | 15 => 32311021200201
  | 16 => 13020123201102
  | 17 => 10023210011232
  | 18 => 30222113112
  | 19 => 11200321200321
  | 20 => 23111210200032
  | 21 => 1202132301201
  | 22 => 12201020130312
  | 23 => 2321100032211
  | 24 => 2200031122131
  | 25 => 211322020113
  | 26 => 10212203102103
  | 27 => 10231200210231
  | 28 => 10032121312002
  | 29 => 32010212031210
  | 30 => 2014311004132
  | 31 => 3042001141312
  | 32 => 402401313211
  | 33 => 34041032101120
  | 34 => 20004043111321
  | 35 => 10201410334102
  | 36 => 66454523013210
  | 37 => 26346504153210
  | 38 => 65106544233210
  | _ => 0

def color (k : Fin 39) (x : Fin 14) : ℕ :=
  digits k.val / 10^x.val % 10

end ParticleLoss.AlignedSeeds
