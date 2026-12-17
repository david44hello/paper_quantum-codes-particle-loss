/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Degree.Model
public import ParticleLoss.Layers.Statements
import Mathlib.Tactic

/-! # Inserting a pair of indices into a lifted operator -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Degree
open Finset Matrix ParticleLoss.Boson ParticleLoss.Okada ParticleLoss.Ladder ParticleLoss.Layers
open scoped ComplexConjugate
variable {q N n K j : ℕ}

theorem same (X : Endo q j) : extend q j j X = X := by
  cases j <;> simp [extend]

theorem more (hj : j ≤ n) (X : Endo q j) :
    extend q j (n+1) X = raiseBoth q n (extend q j n X) := by
  rw [extend,dif_neg (by omega : j ≠ n+1)]
  rfl

theorem after (hj : j ≤ n) (X : Endo q j) :
    extend q (j+1) (n+1) (raiseBoth q j X) = extend q j (n+1) X := by
  induction n, hj using Nat.le_induction with
  | base => rw [same,more le_rfl,same]
  | succ n _ ih => rw [more (by omega : j+1 ≤ n+1),ih,← more (by omega : j ≤ n+1)]

theorem insert_commutes (i k : Fin q) (X : Endo q n) :
    insertPair i k (raiseBoth q n X) = raiseBoth q (n+1) (insertPair i k X) := by
  simp only [insertPair,raiseBoth,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun t _ => ?_
  simp only [← Matrix.mul_assoc]
  rw [← conjTranspose_mul,Ladder.commute n t i,conjTranspose_mul]
  simp only [Matrix.mul_assoc,Ladder.commute n t k]

theorem inserted (hj : j ≤ n) (i k : Fin q) (X : Endo q j) :
    insertPair i k (extend q j n X) = extend q (j+1) (n+1) (insertPair i k X) := by
  induction n, hj using Nat.le_induction with
  | base => rw [same,same]
  | succ n _ ih =>
    rw [more (by omega : j ≤ n),insert_commutes,ih,← more (by omega : j+1 ≤ n+1)]

theorem gen_term (i k t : Fin q) (X : Endo q n) :
    gen (n+1) i k * ((ann n t)ᴴ * X * ann n t) =
      (ann n t)ᴴ * (gen n i k * X) * ann n t +
      if k = t then insertPair i k X else 0 := by
  have he : (ann n i)ᴴ * gen n t k = (ann n t)ᴴ * gen n i k := by
    cases n with
    | zero => simp [gen]
    | succ n =>
      rw [gen,gen,← Matrix.mul_assoc,← Matrix.mul_assoc,← conjTranspose_mul,
        Ladder.commute n t i,conjTranspose_mul]
  rw [gen,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (ann n k),ccr,
    Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,he]
  by_cases e : k = t
  · subst t
    simp only [↓reduceIte,Matrix.mul_one,insertPair,Matrix.mul_assoc]
  · simp only [ite_eq_right e,Matrix.mul_zero,Matrix.zero_mul,add_zero,Matrix.mul_assoc]

theorem across (i k : Fin q) (X : Endo q n) :
    gen (n+1) i k * raiseBoth q n X =
      raiseBoth q n (gen n i k * X) + insertPair i k X := by
  simp only [raiseBoth,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mul_sum,
    gen_term,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte]

/-- Commuting a generator across all the lifts. -/
theorem move (hj : j ≤ n) (i k : Fin q) (X : Endo q j) :
    gen (n+1) i k * extend q j (n+1) X =
      extend q j (n+1) (gen j i k * X) +
        ((n+1-j:ℕ):ℂ) • extend q (j+1) (n+1) (insertPair i k X) := by
  induction n, hj using Nat.le_induction with
  | base =>
    rw [more le_rfl,more le_rfl,same,same,same,across,show j+1-j=1 by omega,Nat.cast_one,one_smul]
  | succ n h ih =>
    rw [more (by omega : j ≤ n+1),across,ih,map_add,map_smul,inserted (by omega : j ≤ n+1),
      ← more (by omega : j ≤ n+1),← more (by omega : j+1 ≤ n+1),
      show n+1+1-j=n+1-j+1 by omega,Nat.cast_succ,add_smul,one_smul]
    exact add_assoc _ _ _

end ParticleLoss.Degree
