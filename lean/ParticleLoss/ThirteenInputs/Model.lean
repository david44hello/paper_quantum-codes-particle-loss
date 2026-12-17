/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.AlternateParents.Model

/-! # A finite certificate of embeddings used in strong induction -/
@[expose] public section
noncomputable section

namespace ParticleLoss.ThirteenInputs
open ParticleLoss.Subsystem ParticleLoss.FourDesigns ParticleLoss.Families
open ParticleLoss.FiniteStart ParticleLoss.SevenOrders

abbrev Link := ℕ × ℕ

/-- Each pair asks for its own embedding, allowing different resolutions. -/
def Holds (links : List Link) : Prop := ∀ p ∈ links, Extension p.1 p.2

/-- The thirteen open extension assertions. -/
def requests : List Link :=
  [(10,34),(16,34),(10,38),(16,38),(10,46),(14,46),(16,46),
   (14,50),(16,50),(14,58),(14,62),(16,62),(34,70)]

/-- These inputs use only the binary embedding and previous constructions. -/
def initial : List Link :=
  [(4,10),(2,10),(4,14),(8,16),(10,22),(8,22),(10,26),(4,26),(10,50),(10,62)]

/-- A command (s,v,t) adds s inside v by growing from t inside s
when t is smaller than s, or by composing through t otherwise. -/
abbrev Command := ℕ × ℕ × ℕ

def legal (seen : List Link) (s v t : ℕ) : Bool :=
  if t < s then
    decide (2 ≤ t ∧ t%2 = 0 ∧ 2*t+6 ≤ s ∧ (s-2*t)%12 = 6 ∧ v = 3*s-2*t) &&
    seen.contains (t,s)
  else
    decide (2 ≤ t) && seen.contains (s,t) && seen.contains (t,v)

def check (goal : List Link) (seen : List Link) : List Command → Bool
  | [] => goal.all fun p => seen.contains p
  | (s,v,t) :: rest => legal seen s v t && check goal ((s,v)::seen) rest

/-- The induction needs only the ten-point witness at these orders. -/
def weak : List ℕ := [38,58,82,94,146,230,266,278,418,670,766,802]

/-- The other eligible initial orders and the nonexceptional successors
of exceptional orders. All three embeddings will be supplied here. -/
def strong : List ℕ :=
  [34,46,50,62,70,106,158,170,218,242,254,406,430,658,682,778,790,814,826,
   1226,1238,1250,1982,1994,2006,2270,2282,2294,2378,2390,2402]

def targets : List Link :=
  weak.map (fun v => (10,v)) ++ strong.flatMap fun v => [(10,v),(14,v),(16,v)]

end ParticleLoss.ThirteenInputs
