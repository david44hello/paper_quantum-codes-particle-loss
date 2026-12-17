/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SpinKernel.Model
public import ParticleLoss.SpinTrace.Statements
public import ParticleLoss.DecoderChange.Statements
import Mathlib.Tactic

/-! # Removing the dual factor in physical coordinates -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SpinKernel
open Finset Matrix ParticleLoss.Binary ParticleLoss.Boson ParticleLoss.Power
open ParticleLoss.SectorAction ParticleLoss.Covariance ParticleLoss.Rotation ParticleLoss.SpinTrace
open scoped ComplexConjugate
variable {n : ℕ} {U : Modes 2}

/-- A unitary on the dual factor preserves the first marginal. -/
theorem first (A : Op n) : turn A * (turn A)ᴴ = A * Aᴴ := by
  rw [turn,← (reversal n).2,conjTranspose_mul,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc,Matrix.mul_assoc A,(reversal n).1,Matrix.mul_one]

/-- The embedding removes the dual identification to give the actual split. -/
theorem undo (v : H (n+n)) : turn (topMap n v) = Binary.split n n v := by
  change Binary.split n n v * reverse n * (reverse n)ᵀ = _
  rw [← (reversal n).2,Matrix.mul_assoc,mul_eq_one_comm.mp (reversal n).1,Matrix.mul_one]

theorem turn_injective (n : ℕ) : Function.Injective (turn (n := n)) := by
  intro A B h
  have he := congrArg (fun M => M * reverse n) h
  simpa only [turn,← (reversal n).2,Matrix.mul_assoc,(reversal n).1,Matrix.mul_one] using he

theorem turn_entry (A : ℕ → TwoMode.Word) (Y Z : Occ 2 n) :
    turn (SpinTrace.operator n A) Y Z =
      root n (index Y) * root n (index Z) * ((-1:ℂ)^index Z * A (index Y) (n-index Z)) := by
  have he := Rotation.signed (A (index Y)) Z
  rw [turn,Matrix.mul_apply,mul_assoc _ (root n (index Z)),← he]
  simp only [SpinTrace.operator,of_apply,transpose_apply,mulVec,dotProduct,physical_entry,mul_sum]
  refine sum_congr rfl fun B _ => ?_
  ring

/-- Signed raw reversal and the equal split in orthonormal coordinates agree exactly. -/
theorem signed_iff (A : ℕ → TwoMode.Word) (v : TwoMode.Word) :
    Symmetric.Signed n A v ↔
      SpinTrace.operator n A = topMap n (physical (n+n) v) := by
  rw [← (turn_injective n).eq_iff,undo]
  constructor
  · intro h
    ext Y Z
    rw [turn_entry,split_entry,h _ (index_le Y) _ (index_le Z)]
  · intro he i hi j hj
    obtain ⟨Y,rfl⟩ := DecoderChange.index_onto (Nat.lt_succ_of_le hi)
    obtain ⟨Z,rfl⟩ := DecoderChange.index_onto (Nat.lt_succ_of_le hj)
    have hg := congrArg (fun M : Op n => M Y Z) he.symm
    rw [split_entry,turn_entry] at hg
    exact mul_left_cancel₀ (mul_ne_zero (root_ne hi) (root_ne hj)) hg

theorem zero_iff (A : ℕ → TwoMode.Word) :
    SpinTrace.operator n A = 0 ↔ ∀ i < n+1, ∀ j < n+1, A i j = 0 := by
  constructor
  · intro he i hi j hj
    obtain ⟨Y,rfl⟩ := DecoderChange.index_onto hi
    obtain ⟨Z,rfl⟩ := DecoderChange.index_onto hj
    have hg := congrArg (fun M : Op n => M Y Z) he
    change root n (index Y) * root n (index Z) * A (index Y) (index Z) = 0 at hg
    exact (mul_eq_zero.mp hg).resolve_left (mul_ne_zero (root_ne (index_le Y)) (root_ne (index_le Z)))
  · intro h
    ext Y Z
    rw [SpinTrace.operator,of_apply,h (index Y) (countIndex Y).isLt (index Z) (countIndex Z).isLt,
      mul_zero,Matrix.zero_apply]

/-- The full kernel of the physical trace is the top spin. -/
theorem kernel (n : ℕ) :
    LinearMap.ker (down n) = LinearMap.range (topMap (n+1)) := by
  ext A
  obtain ⟨B,rfl⟩ := operator_onto (n+1) A
  rw [LinearMap.mem_ker,reduction,zero_iff,Symmetric.kernel_iff,LinearMap.mem_range]
  constructor
  · rintro ⟨v,_,hv⟩
    exact ⟨_,((signed_iff B v).mp hv).symm⟩
  · rintro ⟨x,hx⟩
    obtain ⟨v,hs,rfl⟩ := represent x
    exact ⟨v,fun i hi => hs i (by omega),(signed_iff B v).mpr hx.symm⟩

end ParticleLoss.SpinKernel
