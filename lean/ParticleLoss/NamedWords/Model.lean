/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Families.Matchings

/-! # The three-mode code and the round-robin words -/

@[expose] public section
noncomputable section

namespace ParticleLoss.NamedWords
open Finset Boson Families
open scoped Classical
variable {q : ℕ}

/-- Row zero is the empty class. Row one contains the whole triple. -/
def three : Blocks 3 2 := extend (fun (_ : Fin 1) B => B = univ)

def pure (X : Multiset (Fin q)) (n : ℕ) : Prop :=
  ∃ i, X = Multiset.replicate n i

/-- The round centered at r pairs infinity with r. The other points
are paired by reflection about r in the odd residue group. -/
def pairAt (f : Fin q ≃ Option (ZMod (q-1))) (r : ZMod (q-1)) (B : Finset (Fin q)) : Prop :=
  B = {f.symm none,f.symm (some r)} ∨
    ∃ x, x ≠ r ∧ B = {f.symm (some x),f.symm (some (r+r-x))}

def atRound (f : Fin q ≃ Option (ZMod (q-1))) (r : ZMod (q-1)) (X : Multiset (Fin q)) : Prop :=
  ∃ B, pairAt f r B ∧ X = B.val + B.val

end ParticleLoss.NamedWords
