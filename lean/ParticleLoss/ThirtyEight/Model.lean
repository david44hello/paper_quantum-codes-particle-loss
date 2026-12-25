/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.OrbitCert.Model

/-! # A cyclic resolution at 38 modes -/
@[expose] public section
noncomputable section

namespace ParticleLoss.ThirtyEight
open Finset ParticleLoss.OrbitCert ParticleLoss.Families ParticleLoss.SortedDesign
variable {p : ℕ}

/-- Each point is tagged by its copy and residue. -/
def index (x : Point 19) := x.1.val*19 + x.2.val

/-- Successive groups of three hexadecimal digits store natural numbers. -/
def entry (v j : ℕ) := v / 4096^j % 4096

/-- The first thirteen rows are translated by the group of order nineteen.
Twelve more rows are matchings. -/
def color (digits : ℕ → ℕ) : Color 19 13 12 :=
  fun k x => entry (digits (Sum.elim Fin.val (fun a => 13+a.val) k)) (index x)

def pairLabel (j : ℕ) : Label 19 13 12 :=
  if j < 247 then .inl (Fin.ofNat 13 (j/19),Fin.ofNat 19 j) else .inr (Fin.ofNat 12 (j-247))

def tripleLabel (j : ℕ) : Fin 13 × Fin 19 := (Fin.ofNat 13 (j/19),Fin.ofNat 19 j)

end ParticleLoss.ThirtyEight
