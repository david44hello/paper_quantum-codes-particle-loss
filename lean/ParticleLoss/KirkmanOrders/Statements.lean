/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.KirkmanOrders.Induction

@[expose] public section
noncomputable section

namespace ParticleLoss.KirkmanOrders
open Finset Families Kirkman GroupDesign
variable {n q p r : ℕ}

theorem modular (hq : q % 6 = 1 ∨ q % 6 = 5) : Window q := by
  exact modular_proof hq

theorem prime_power (hp : p.Prime) (hr : r ≠ 0) (hq : 4 ≤ p^r) : Window (p^r) := by
  exact prime_power_proof hp hr hq

theorem window (hq : Usable q) : Window q := by
  exact window_proof hq

theorem field_case (hp : p.Prime) (hr : r ≠ 0) (hs : p^r = 3*n+1)
    (he : Even n) : K n := by
  exact field_case_proof hp hr hs he

theorem product (hn : K n) : K (3*n+1) := by
  exact product_proof hn

/-- Below the recursive intervals, including the two gaps. -/
theorem initial (hn : n < 16 ∨ n = 26 ∨ n = 27) : K n := by
  exact initial_proof hn

/-- Every other index lies in a usable interval with smaller inputs. -/
theorem locate (hn : 16 ≤ n) (h26 : n ≠ 26) (h27 : n ≠ 27) :
    ∃ q t, Usable q ∧ t ≤ q ∧ q < n ∧ n = 4*q+t := by
  exact locate_proof hn h26 h27

theorem every (n : ℕ) : K n := by
  exact every_proof n

/-- The entire Kirkman input used by the three-particle constructions. -/
theorem kirkman : KirkmanInput := by
  exact kirkman_proof

theorem codes {q : ℕ} (hq : 3 ≤ q) (hs : q % 6 = 3) :
    ∃ D : Blocks q ((q-1)/2), Uniform D 3 2 ∧ Full D ∧ Affine.Realized 3 D ∧
      Attains 3 (cubic (extend D)) ∧ Optimal q 3 ((q+1)/2) := by
  exact codes_proof hq hs

end ParticleLoss.KirkmanOrders
