/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Ladder.Modes
import Mathlib.Tactic

/-! # Simultaneous contractions on the bra and ket indices -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Ladder
open Finset Matrix ParticleLoss.Boson ParticleLoss.Okada
open scoped ComplexConjugate
variable {q N n K j : ℕ}

/-- The lift is the Hilbert–Schmidt adjoint of contraction. -/
theorem duality (X : Endo q n) (Y : Endo q (n+1)) :
    hs (raiseBoth q n X) Y = hs X (contract q n Y) := by
  simp only [hs,raiseBoth,contract,LinearMap.coe_mk,AddHom.coe_mk,conjTranspose_sum,
    conjTranspose_mul,conjTranspose_conjTranspose,Matrix.sum_mul,Matrix.mul_sum,trace_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_assoc,trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The composite is the sum of sandwiches by all one-body units. -/
theorem sandwich (X : Endo q n) :
    composite q n X = ∑ i, ∑ k, gen n i k * X * (gen n i k)ᴴ := by
  cases n with
  | zero => simp [composite,gen]
  | succ n =>
    simp only [composite,LinearMap.comp_apply,raiseBoth,contract,LinearMap.coe_mk,AddHom.coe_mk,
      gen,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.sum_mul,Matrix.mul_sum,
      Matrix.mul_assoc]

theorem swap_term (X : Endo q n) (i k : Fin q) :
    (ann n i * (ann n k)ᴴ) * X * (ann n i * (ann n k)ᴴ)ᴴ =
      gen n k i * X * (gen n k i)ᴴ +
      if i = k then gen n k k * X + X * gen n k k + X else 0 := by
  rw [ccr]
  by_cases he : i = k
  · subst i
    have h : (gen n k k)ᴴ = gen n k k := by
      cases n <;> simp [gen]
    simp only [↓reduceIte,conjTranspose_add,h,conjTranspose_one,Matrix.add_mul,Matrix.mul_add,
      Matrix.one_mul,Matrix.mul_one]
    abel
  · rw [ite_eq_right he,ite_eq_right he,add_zero,add_zero]

/-- The doubled creation and annihilation commute up to a scalar. -/
theorem commutator (X : Endo q n) :
    contract q n (raiseBoth q n X) = composite q n X + (2*(n:ℂ)+q) • X := by
  have hr : contract q n (raiseBoth q n X) =
      ∑ k : Fin q, ∑ i : Fin q, (ann n i * (ann n k)ᴴ) * X * (ann n i * (ann n k)ᴴ)ᴴ := by
    rw [sum_comm]
    simp only [raiseBoth,contract,LinearMap.coe_mk,AddHom.coe_mk,Matrix.sum_mul,Matrix.mul_sum,
      Matrix.mul_assoc,conjTranspose_mul,conjTranspose_conjTranspose]
  rw [hr,sandwich]
  simp only [swap_term,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte,← Matrix.sum_mul,
    ← Matrix.mul_sum,total,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
    sum_const,card_univ,Fintype.card_fin]
  simp only [two_mul,add_smul,Nat.cast_smul_eq_nsmul]

theorem interchange (n : ℕ) (i k t : Fin q) :
    (ann (n+1) t)ᴴ * gen (n+1) i k * ann (n+1) t =
      (ann (n+1) i)ᴴ * gen (n+1) t t * ann (n+1) k := by
  rw [gen,gen,← Matrix.mul_assoc,← conjTranspose_mul,commute n i t,conjTranspose_mul]
  simp only [Matrix.mul_assoc,commute n k t]

/-- Lifting a one-body unit through one more particle. -/
theorem lift_unit (n : ℕ) (i k : Fin q) :
    raiseBoth q n (gen n i k) = (n:ℂ) • gen (n+1) i k := by
  cases n with
  | zero => simp [gen]
  | succ n =>
    have he : raiseBoth q (n+1) (gen (n+1) i k) =
        ∑ t, (ann (n+1) i)ᴴ * gen (n+1) t t * ann (n+1) k :=
      by
        simp only [raiseBoth,LinearMap.coe_mk,AddHom.coe_mk]
        refine sum_congr rfl fun t _ => ?_
        exact interchange n i k t
    rw [he,← Matrix.sum_mul,← Matrix.mul_sum,total,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.mul_one]
    rfl

end ParticleLoss.Ladder
