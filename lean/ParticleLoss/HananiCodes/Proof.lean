/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiCodes.Model
public import ParticleLoss.FortyThree.Statements
public import ParticleLoss.TripleCodes.Statements
import Mathlib.Tactic

/-! # Turning near resolutions into optimal three-particle codes -/
@[expose] public section
noncomputable section

namespace ParticleLoss.HananiCodes
open Finset Families Hanani HananiGlue Links
variable {n q t : ℕ}
theorem realize_proof (h : Present q) : Realized q := by
  obtain ⟨m,D,r,hd⟩ := h
  have hq : 1 ≤ q := by have := hd.count; omega
  obtain ⟨hw,eq⟩ := cubic_code hq hd.sts hd.count
  obtain ⟨short,long⟩ := Hanani.sizes hd
  subst m
  exact ⟨D,r,hd,short,long,hw,optimal_of_attains hq (by decide) hw⟩

theorem examples_proof : Realized 31 ∧ Realized 55 :=
  ⟨realize_proof HananiSeeds.systems.1,realize_proof HananiSeeds.systems.2⟩

theorem window5 (k : ℕ) : HananiOrders.Interval (5^(k+1)) := by
  apply HananiOrders.field_power (p := 5) (r := k+1) (by decide) (by omega)
  have : 1 ≤ 5^k := Nat.succ_le_of_lt (by positivity)
  rw [pow_succ]
  omega

theorem full (k : ℕ) : H (5^(k+1)) := by
  induction k with
  | zero => exact HananiSeeds.systems.1
  | succ k ih =>
    have hx := window5 k _ le_rfl ih ih
    rw [pow_succ 5 (k+1)]
    rw [show 4 * 5^(k+1)+5^(k+1) = 5^(k+1)*5 by ring] at hx
    exact hx

theorem powers_proof (k : ℕ) : Realized (6*5^(k+1)+1) :=
  realize_proof (full k)

theorem intervals_proof (k : ℕ) (ht : t ≤ 5^(k+1)) (hs : H t) :
    Realized (6*(4*5^(k+1)+t)+1) :=
  realize_proof (window5 k t ht (full k) hs)

theorem both_branches_proof (cases : ∀ i ∈ FortyThree.remaining, H i)
    (hq : 3 ≤ q) (hr : q % 6 = 1 ∨ q % 6 = 3) (h7 : q ≠ 7) (h13 : q ≠ 13) :
    ∃ D : Blocks q ((q+1)/2), Uniform D 3 2 ∧ Attains 3 (cubic D) ∧
      Optimal q 3 ((q+1)/2) := by
  apply TripleCodes.witness hq hr
  exact fun he => Hanani.forget_sizes (FortyThree.reduction.mpr cases) q hq he h7 h13

end ParticleLoss.HananiCodes
