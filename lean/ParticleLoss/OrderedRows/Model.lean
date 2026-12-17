/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.CellWord.Model

/-! # Row checks on strictly increasing pairs and triples -/
@[expose] public section

namespace ParticleLoss.OrderedRows
open ParticleLoss.RowWitness
variable {q m : ℕ}

/-- Test the first k points with their original bounds, starting at the largest. -/
def scan {n : ℕ} (p : Fin n → Bool) : (k : ℕ) → k ≤ n → Bool
  | 0, _ => true
  | k+1, hk => p ⟨k,hk⟩ && scan p k (Nat.le_of_succ_le hk)

/-- A gap of zero names the point immediately following x. -/
def later (x : Fin q) (j : Fin (q - x.val - 1)) : Fin q :=
  ⟨x.val + 1 + j.val, by omega⟩

/-- The last point has an empty range of successors. -/
def allAfter (x : Fin q) (p : Fin q → Bool) : Bool :=
  scan (fun j => p (later x j)) (q - x.val - 1) le_rfl

def pairTest (u : Colors q m) (row : Fin q → Fin q → Fin m) (x : Fin q) : Bool :=
  allAfter x fun y => CellWord.pairCheck u x y (row x y)

def tripleTest (u : Colors q m) (row : Fin q → Fin q → Fin q → Fin m)
    (x : Fin q) : Bool :=
  allAfter x fun y => allAfter y fun z =>
    let i := row x y z
    u i y == u i x && u i z == u i x

end ParticleLoss.OrderedRows
