/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiCodes.Proof

@[expose] public section
noncomputable section

namespace ParticleLoss.HananiCodes
open Finset Families Hanani HananiGlue Links
variable {n q t : ℕ}

theorem realize (h : Present q) : Realized q := by
  exact realize_proof h

/-- The two explicit systems on 31 and 55 points, including their decoder maps. -/
theorem examples : Realized 31 ∧ Realized 55 := by
  exact examples_proof

theorem powers (k : ℕ) : Realized (6*5^(k+1)+1) := by
  exact powers_proof k

theorem intervals (k : ℕ) (ht : t ≤ 5^(k+1)) (hs : H t) :
    Realized (6*(4*5^(k+1)+t)+1) := by
  exact intervals_proof k ht hs

/-- The finite base cases suffice for both branches of Theorem 6(i).
The premise concerns only the unresolved orders of the Hanani construction. -/
theorem both_branches (cases : ∀ i ∈ FortyThree.remaining, H i)
    (hq : 3 ≤ q) (hr : q % 6 = 1 ∨ q % 6 = 3) (h7 : q ≠ 7) (h13 : q ≠ 13) :
    ∃ D : Blocks q ((q+1)/2), Uniform D 3 2 ∧ Attains 3 (cubic D) ∧
      Optimal q 3 ((q+1)/2) := by
  exact both_branches_proof cases hq hr h7 h13

end ParticleLoss.HananiCodes
