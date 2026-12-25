/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Thirteen.Tables
import Mathlib.Tactic

/-! # Exhaustion of the uncovered pairs -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Thirteen
open Finset Families Hanani
variable {K : ℕ} {D : Blocks 13 K} {r : Fin K}

/-- Bit positions for points and ordered pairs are in separate masks.
The first mask of each tile represents the three pairs in increasing order. -/
abbrev Tile := ℕ × ℕ

def edge (i j : Point) : ℕ := 2 ^ (13*i.val+j.val)

def tile (i j k : Point) : Tile :=
  (edge i j ||| edge i k ||| edge j k, 2 ^ i.val ||| 2 ^ j.val ||| 2 ^ k.val)

def free (t : Bool) (i j : Point) : Bool :=
  decide (i < j ∧ (place t i).1 ≠ (place t j).1 ∧ (place t i).2 ≠ (place t j).2)

def points := List.finRange 13

def edges (t : Bool) : List ℕ :=
  points.flatMap fun i => (points.filter (free t i)).map (edge i)

def tiles (t : Bool) : List Tile :=
  points.flatMap fun i => (points.filter (free t i)).flatMap fun j =>
    (points.filter fun k => free t i k && free t j k).map (tile i j)

/-- Possible unions of n pairwise disjoint blocks extending the set m. -/
def unions (pool : List ℕ) : ℕ → ℕ → List ℕ
  | 0, m => [m]
  | n+1, m => pool.flatMap fun x =>
      if x &&& m = 0 then unions pool n (x ||| m) else []

def few (pool : List ℕ) : Bool :=
  decide ((unions pool 4 0).eraseDups.length ≤ 2)

/-- Select an uncovered pair, branch on each available third point,
and remove all triples reusing any pair of the selected block.
At a leaf retain all remaining possibilities, even spurious ones. -/
def check : ℕ → List ℕ → List Tile → List ℕ → Bool
  | 0, _, pool, taken => few (taken ++ pool.map Prod.snd)
  | _+1, [], pool, taken => few (taken ++ pool.map Prod.snd)
  | n+1, e::es, pool, taken =>
      pool.all fun x => x.1 &&& e == 0 ||
        check n (es.filter fun p => x.1 &&& p == 0)
          (pool.filter fun y => x.1 &&& y.1 == 0) (x.2::taken)

end ParticleLoss.Thirteen
