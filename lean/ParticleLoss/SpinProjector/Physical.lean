/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SpinProjector.Model
public import ParticleLoss.SpinKernel.Statements
import Mathlib.Tactic

/-! # Conversion of raw operators and marginal entries -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SpinProjector
open Finset Matrix ParticleLoss.Binary ParticleLoss.Boson ParticleLoss.Power
open ParticleLoss.SectorAction ParticleLoss.Covariance ParticleLoss.Rotation ParticleLoss.SpinTrace
open ParticleLoss.SpinKernel
open scoped ComplexConjugate
variable {n N K M r : ℕ}

theorem delta (Y Z : Occ 2 n) :
    root n (index Y) * root n (index Z) * TwoMode.delta n (index Y) (index Z) =
    (1 : Op n) Y Z := by
  by_cases he : Y = Z
  · subst Z
    rw [TwoMode.delta,ite_eq_left rfl,root_sq,mul_inv_cancel₀ (TwoMode.weight_ne (index_le Y)),
      Matrix.one_apply_eq]
  · rw [TwoMode.delta,ite_eq_right (index_inj.ne he),mul_zero,Matrix.one_apply_ne he]

theorem op_scalar (A : ℕ → TwoMode.Word) (a : ℂ)
    (h : ∀ i ≤ n, ∀ j ≤ n, A i j = a * TwoMode.delta n i j) :
    SpinTrace.operator n A = a • (1 : Op n) := by
  ext Y Z
  rw [SpinTrace.operator,of_apply,h _ (index_le Y) _ (index_le Z),mul_left_comm,delta,
    Matrix.smul_apply,smul_eq_mul]

/-- Conversion of the two physical operators from the raw encoder. -/
theorem operators (N : ℕ) (C : TwoMode.Encoder K) :
    projector (fun k => physical N (C k)) = SpinTrace.operator N (TwoMode.projector C) ∧
    centered (fun k => physical N (C k)) = SpinTrace.operator N (TwoMode.centered N C) := by
  have hp : projector (fun k => physical N (C k)) =
      SpinTrace.operator N (TwoMode.projector C) := by
    ext Y Z
    simp only [projector,Matrix.sum_apply,vecMulVec_apply,Pi.star_apply,physical_entry]
    simp only [← starRingEnd_apply,map_mul,root_real,SpinTrace.operator,of_apply,TwoMode.projector,
      Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  refine ⟨hp,?_⟩
  rw [centered,hp]
  ext Y Z
  rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,SpinTrace.operator,SpinTrace.operator,
    of_apply,of_apply,TwoMode.centered_eq,mul_sub,mul_left_comm _ ((K:ℂ)/(N+1)),delta]

theorem entry {t : ℕ} (he : r+t = M) (x : TwoMode.Word) (Y : Occ 2 r) (Z : Occ 2 t) :
    (cut 2 M t r Y *ᵥ physical M x) Z =
      root r (index Y) * root t (index Z) * x (index Y+index Z) := by
  subst M
  exact split_entry x Y Z

/-- Convert every reduced kernel to the physical marginal. -/
theorem marginals (hr : r ≤ M) (x : TwoMode.Word) :
    marginal r (physical M x) = SpinTrace.operator r (Symmetric.reduced M r x) := by
  ext Y Z
  simp only [marginal,Matrix.mul_apply,of_apply,conjTranspose_apply,entry (Nat.add_sub_of_le hr),
    ← starRingEnd_apply,map_mul,root_real,SpinTrace.operator,Symmetric.reduced,← pairing,
    physical_entry,TwoMode.window,Finset.mul_sum]
  refine sum_congr rfl fun B _ => ?_
  ring

/-- The physical one-particle trace on the identity. -/
theorem identity (n : ℕ) :
    down n 1 = (((n:ℂ)+2)/(n+1)) • (1 : Op n) := by
  have hid : SpinTrace.operator (n+1) (TwoMode.delta (n+1)) = 1 :=
    Matrix.ext fun Y Z => delta Y Z
  rw [← hid,reduction]
  apply op_scalar
  intro i hi j _
  exact TwoMode.delta_split n i j hi

theorem gram (A : ℕ → TwoMode.Word) (Y Z : Occ 2 n) :
    (SpinTrace.operator n A * (SpinTrace.operator n A)ᴴ) Y Z =
      root n (index Y) * root n (index Z) * TwoMode.pair n (A (index Y)) (A (index Z)) := by
  simp only [Matrix.mul_apply,SpinTrace.operator,of_apply,conjTranspose_apply,← starRingEnd_apply,
    map_mul,root_real,← pairing,physical_entry,Finset.mul_sum]
  refine sum_congr rfl fun B _ => ?_
  ring

theorem gram_trace (A : ℕ → TwoMode.Word) (n : ℕ) :
    trace (SpinTrace.operator n A * (SpinTrace.operator n A)ᴴ) = Symmetric.squareTrace n A := by
  rw [trace,Symmetric.squareTrace,← sum_index]
  refine sum_congr rfl fun Y _ => ?_
  rw [diag_apply,gram,root_sq]

end ParticleLoss.SpinProjector
