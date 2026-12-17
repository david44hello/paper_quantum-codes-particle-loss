/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Layers.Model
public import ParticleLoss.Ladder.Statements
import Mathlib.Tactic

/-! # Eigenvalues from the contraction recurrence -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Layers
open Finset Matrix ParticleLoss.Boson ParticleLoss.Okada ParticleLoss.Ladder
open scoped ComplexConjugate
variable {q N n K j : ℕ}

theorem lower (hj : j ≤ n) (X : Endo q (n+1)) :
    part q (n+1) j X = (value q (n+1) j : ℂ)⁻¹ •
      raiseBoth q n (part q n j (contract q n X)) := by
  rw [part,ite_eq_left (Nat.lt_succ_of_le hj)]
  rfl

theorem highest (X : Endo q (n+1)) :
    part q (n+1) (n+1) X = X - ∑ i ∈ range (n+1), part q (n+1) i X := by
  rw [part,ite_eq_right (lt_irrefl _),LinearMap.sub_apply,LinearMap.id_apply,LinearMap.sum_apply]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [part,ite_eq_left (mem_range.mp hi)]

/-- The finite sum gives the identity. -/
theorem complete (X : Endo q n) : ∑ j ∈ range (n+1), part q n j X = X := by
  cases n with
  | zero => simp [part]
  | succ n => rw [sum_range_succ,highest,add_sub_cancel]

/-- These eigenvalues are distinct. -/
theorem strict (hq : 2 ≤ q) {i : ℕ} (h : i < j) (hj : j ≤ n) :
    value q n j < value q n i := by
  have h' : (0:ℝ) < ((j:ℝ)-i) * ((j:ℝ)+i+q-1) := by
    apply mul_pos
    · exact sub_pos.mpr (by exact_mod_cast h)
    · exact sub_pos.mpr (by exact_mod_cast (show 1 < j+i+q by omega))
  unfold value
  nlinarith only [h']

theorem value_ne (hq : 2 ≤ q) (hj : j ≤ n) : (value q (n+1) j : ℂ) ≠ 0 := by
  have he := strict hq (Nat.lt_succ_of_le hj) le_rfl
  rw [show value q (n+1) (n+1) = 0 by simp [value]] at he
  exact Complex.ofReal_ne_zero.mpr he.ne'

theorem shift (q n j : ℕ) :
    (value q n j : ℂ) + (2*(n:ℂ)+q) = (value q (n+1) j : ℂ) := by
  unfold value
  push_cast
  ring

theorem lift_value (X : Endo q n) (h : composite q n X = (value q n j : ℂ) • X) :
    contract q n (raiseBoth q n X) = (value q (n+1) j : ℂ) • X := by
  rw [Ladder.commutator,h,← add_smul,shift]

theorem lower_contract (hq : 2 ≤ q) (hj : j ≤ n) (X : Endo q (n+1))
    (h : composite q n (part q n j (contract q n X)) =
      (value q n j : ℂ) • part q n j (contract q n X)) :
    contract q n (part q (n+1) j X) = part q n j (contract q n X) := by
  rw [lower hj,map_smul,lift_value _ h,inv_smul_smul₀ (value_ne hq hj)]

/-- Each component is an eigenvector of contraction followed by lifting. -/
theorem eigen (hq : 2 ≤ q) (hj : j ≤ n) (X : Endo q n) :
    composite q n (part q n j X) = (value q n j : ℂ) • part q n j X := by
  induction n generalizing j with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simp [composite,value]
  | succ n ih =>
    have he (i : ℕ) (hi : i ≤ n) :=
      lower_contract hq hi X (ih hi (contract q n X))
    rw [composite,LinearMap.comp_apply]
    rcases hj.eq_or_lt with rfl | lt
    · rw [highest,map_sub,map_sum,sum_congr rfl (fun i hi => he i (Nat.le_of_lt_succ
        (mem_range.mp hi))),complete,sub_self,map_zero]
      simp [value]
    · have hj' := Nat.le_of_lt_succ lt
      rw [he j hj',lower hj',smul_inv_smul₀ (value_ne hq hj')]

theorem killed (hq : 2 ≤ q) (X : Endo q (n+1)) :
    contract q n (part q (n+1) (n+1) X) = 0 := by
  rw [highest,map_sub,map_sum]
  have h (i : ℕ) (hi : i ∈ range (n+1)) :=
    lower_contract hq (Nat.le_of_lt_succ (mem_range.mp hi)) X
      (eigen hq (Nat.le_of_lt_succ (mem_range.mp hi)) _)
  rw [sum_congr rfl h,complete,sub_self]

end ParticleLoss.Layers
