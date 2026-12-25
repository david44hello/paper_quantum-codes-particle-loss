/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.OrbitCert.Model
public import ParticleLoss.StemChain.Model

/-! # Sixteen starters and seven matchings on two copies of twenty-three -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FortySix
open Finset ParticleLoss.OrbitCert ParticleLoss.Families ParticleLoss.SortedDesign
open ParticleLoss.TriplingSeries
variable {p : ℕ}

/-- Each point is tagged by its copy and residue. -/
def index (x : Point 23) := x.1.val*23 + x.2.val

/-- Successive groups of three hexadecimal digits store natural numbers. -/
def entry (v j : ℕ) := v / 4096^j % 4096

/-- The first sixteen rows are translated by the group of order twenty-three.
Seven more rows are matchings. -/
def color (digits : ℕ → ℕ) : Color 23 16 7 :=
  fun k x => entry (digits (Sum.elim Fin.val (fun a => 16+a.val) k)) (index x)

def pairLabel (j : ℕ) : Label 23 16 7 :=
  if j < 368 then .inl (Fin.ofNat 16 (j/23),Fin.ofNat 23 j) else .inr (Fin.ofNat 7 (j-368))

def tripleLabel (j : ℕ) : Fin 16 × Fin 23 := (Fin.ofNat 16 (j/23),Fin.ofNat 23 j)

end ParticleLoss.FortySix
