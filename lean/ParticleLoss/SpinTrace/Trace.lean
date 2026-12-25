/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SpinTrace.Model
public import ParticleLoss.Rotation.Statements
public import ParticleLoss.Input.Statements
public import ParticleLoss.Symmetric.Statements
import Mathlib.Tactic

/-! # One-particle reduction in the orthonormal basis -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SpinTrace
open Finset Matrix ParticleLoss.Binary ParticleLoss.Boson ParticleLoss.Input
open ParticleLoss.Entropy ParticleLoss.SectorAction ParticleLoss.Covariance ParticleLoss.Rotation
open scoped ComplexConjugate
variable {n : ℕ} {U : Power.Modes 2}

/-- Every physical matrix has raw entries in the binomial coordinates. -/
theorem operator_onto (n : ℕ) : Function.Surjective (operator n) := by
  intro X
  let B : ℕ → Occ 2 n := fun i => (coord n).symm ⟨min i n,Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hb (Y : Occ 2 n) : B (index Y) = Y := by
    apply (coord n).injective
    unfold B
    rw [Equiv.apply_symm_apply]
    exact Fin.ext (min_eq_left (index_le Y))
  refine ⟨fun i j => X (B i) (B j) / (root n i * root n j),?_⟩
  ext Y Z
  rw [operator, of_apply, hb, hb, mul_div_cancel₀ _ (mul_ne_zero
    (root_ne (index_le Y)) (root_ne (index_le Z)))]

theorem slice_vector (b : Bool) (x : TwoMode.Word) (Y : Occ 2 n) :
    (loss n (bit b) *ᵥ physical (n+1) x) Y =
      root n (index Y) * x (index Y + b.toNat) := by
  have h := (boson_linear 2 (n+1) 1 (physical (n+1) x) Y (bit b)).symm
  exact h.trans (one_loss x Y b)

theorem left_slice (b : Bool) (A : ℕ → TwoMode.Word) (Y : Occ 2 n) (Z : Occ 2 (n+1)) :
    (loss n (bit b) * operator (n+1) A) Y Z =
      root n (index Y) * (root (n+1) (index Z) * A (index Y + b.toNat) (index Z)) := by
  rw [← slice_vector b (fun i => root (n+1) (index Z) * A i (index Z)) Y]
  simp only [Matrix.mul_apply,operator,of_apply,mulVec,dotProduct,physical_entry,mul_assoc]

theorem both_slices (b : Bool) (A : ℕ → TwoMode.Word) (Y Z : Occ 2 n) :
    (loss n (bit b) * operator (n+1) A * (loss n (bit b))ᴴ) Y Z =
      root n (index Y) * root n (index Z) * A (index Y + b.toNat) (index Z + b.toNat) := by
  have h := congrArg (star : ℂ → ℂ)
    (slice_vector b (fun j => star (A (index Y + b.toNat) j)) Z)
  simp only [mulVec,dotProduct,physical_entry,star_sum,star_mul,star_star,
    show ∀ m i, star (root m i) = root m i from root_real] at h
  rw [Matrix.mul_apply,mul_assoc,← mul_comm (A _ _) (root n (index Z)),← h,Finset.mul_sum]
  refine sum_congr rfl fun B _ => ?_
  rw [left_slice,conjTranspose_apply]
  ring

/-- The physical partial trace is exactly the raw two-term reduction. -/
theorem reduction (n : ℕ) (A : ℕ → TwoMode.Word) :
    down n (operator (n+1) A) = operator n (Symmetric.reduceOne A) := by
  change send (loss n) _ = _
  ext Y Z
  rw [send,Matrix.sum_apply, ← Equiv.sum_comp bits]
  simp only [bits,Equiv.ofBijective_apply,both_slices,Fintype.sum_bool,Bool.toNat_true,
    Bool.toNat_false,Nat.add_zero]
  rw [operator,of_apply,Symmetric.reduceOne]
  ring

/-- The physical one-particle trace is onto. -/
theorem onto (n : ℕ) : Function.Surjective (down n) := by
  intro X
  obtain ⟨A,rfl⟩ := operator_onto n X
  obtain ⟨B,hb⟩ := Symmetric.trace_onto (n+1) A
  refine ⟨operator (n+1) B,?_⟩
  rw [reduction]
  ext Y Z
  rw [operator,operator,of_apply,of_apply,hb (index Y) (countIndex Y).isLt (index Z) (countIndex Z).isLt]

end ParticleLoss.SpinTrace
