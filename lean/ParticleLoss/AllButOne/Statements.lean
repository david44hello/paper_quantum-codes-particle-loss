/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.AllButOne.Proof

@[expose] public section
noncomputable section

namespace ParticleLoss.AllButOne
open Finset GroupDesign Hanani HananiGlue KirkmanOrders Families
open SixGroups (Label entry)
variable {R : Type} [Field R] [Fintype R] [DecidableEq R] {n q : ℕ}

theorem incidence (S T : Finset R) (a : Fin 5 ↪ R) :
    Design (index S T) (cells S T a) ∧
    ∀ p, (cells S T a p).card = 4 ∨ (cells S T a p).card = 5 ∨ (cells S T a p).card = 6 := by
  exact incidence_proof S T a

theorem step (S T : Finset R) (hq : 5 ≤ Fintype.card R)
    (h : H (Fintype.card R)) (hs : H S.card) (ht : H T.card) :
    H (4*Fintype.card R + S.card + T.card) := by
  exact step_proof S T hq h hs ht

theorem exceptions : H 37 ∧ H 38 ∧ H 60 := by
  exact exceptions_proof

theorem locate (hn : 16 ≤ n) (skip : n ∉ HananiOrders.small)
    (h27 : n ≠ 27) (h37 : n ≠ 37) (h38 : n ≠ 38) (h60 : n ≠ 60) (h66 : n ≠ 66) :
    ∃ q t, Usable q ∧ 3 ≤ q ∧ q ≠ 8 ∧ (t = 0 ∨ 3 ≤ t) ∧ t ≠ 8 ∧
      t ≤ q ∧ q < n ∧ n = 4*q+t := by
  exact locate_proof hn skip h27 h37 h38 h60 h66

theorem systems (hn : 3 ≤ n) (h8 : n ≠ 8) : H n := by
  exact systems_proof hn h8

theorem realized (hq : 3 ≤ q) (hr : q % 6 = 1) (h7 : q ≠ 7) (h13 : q ≠ 13)
    (h49 : q ≠ 49) : HananiCodes.Realized q := by
  exact realized_proof hq hr h7 h13 h49

theorem both_branches (hq : 3 ≤ q) (hr : q % 6 = 1 ∨ q % 6 = 3)
    (h7 : q ≠ 7) (h13 : q ≠ 13) (h49 : q ≠ 49) :
    ∃ D : Blocks q ((q+1)/2), Uniform D 3 2 ∧ Attains 3 (cubic D) ∧
      Optimal q 3 ((q+1)/2) := by
  exact both_branches_proof hq hr h7 h13 h49

end ParticleLoss.AllButOne
