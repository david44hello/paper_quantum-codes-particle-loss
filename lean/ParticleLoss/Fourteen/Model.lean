/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FourDesigns.Model
public import ParticleLoss.Ten.Model

/-! # An augmented resolution at fourteen modes -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Fourteen
open Finset ParticleLoss.Families ParticleLoss.FourDesigns

/-- Each digit records a cell, starting at point 0 in the units place.
The first 35 rows develop five starters by shifts on two copies of
seven points. The last four rows are fixed matchings. -/
def digits : ℕ → ℕ
  | 0 => 33313221101000
  | 1 => 33132231010001
  | 2 => 31322330100011
  | 3 => 13223331000110
  | 4 => 32233310001101
  | 5 => 22333130011010
  | 6 => 23331320110100
  | 7 => 2113303321100
  | 8 => 21133003211003
  | 9 => 11330022110033
  | 10 => 13300211100332
  | 11 => 33002111003321
  | 12 => 30021130033211
  | 13 => 211330332110
  | 14 => 21302012321010
  | 15 => 13020123210102
  | 16 => 30201212101023
  | 17 => 2012131010232
  | 18 => 20121300102321
  | 19 => 1213021023210
  | 20 => 12130200232101
  | 21 => 24042021330210
  | 22 => 40420223302101
  | 23 => 4202243021013
  | 24 => 42022400210133
  | 25 => 20224042101330
  | 26 => 2240421013302
  | 27 => 22404200133021
  | 28 => 2430423210210
  | 29 => 24304202102103
  | 30 => 43042021021032
  | 31 => 30420240210321
  | 32 => 4202432103210
  | 33 => 42024301032102
  | 34 => 20243040321021
  | 35 => 65432106543210
  | 36 => 43210656543210
  | 37 => 32106546543210
  | 38 => 10654326543210
  | _ => 0

def color (k : Fin 39) (x : Fin 14) : ℕ :=
  digits k.val / 10^x.val % 10

end ParticleLoss.Fourteen
