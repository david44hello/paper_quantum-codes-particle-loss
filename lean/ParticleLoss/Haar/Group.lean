/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Haar.Model
public import ParticleLoss.Linkage.Statements
import Mathlib.Tactic

/-! # Compactness, probability Haar measure and the two continuous actions -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Haar
open Finset Matrix MeasureTheory ParticleLoss.Bound ParticleLoss.Entropy
open ParticleLoss.Schur ParticleLoss.Power ParticleLoss.SectorAction ParticleLoss.Covariance
open scoped Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
variable {q n : ℕ} {A : Type} [Fintype A] [DecidableEq A]
variable {D : Modes q → Matrix A A ℂ}

/-- Compactness is obtained even for the empty one-particle index. -/
theorem compact (q : ℕ) : CompactSpace (UG q) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : Modes q) ‖(1 : Modes q)‖).of_isClosed_subset isClosed_unitary
  intro X hx
  rw [Metric.mem_closedBall,dist_zero_right]
  have he := CStarRing.norm_coe_unitary_mul (⟨X,hx⟩ : UG q) (1 : Modes q)
  simpa only [Matrix.mul_one] using he.le

/-- The full mode group admits a probability Haar measure. -/
theorem exists_probability (q : ℕ) :
    ∃ μ : Measure (UG q), IsProbabilityMeasure μ ∧ μ.IsHaarMeasure := by
  letI := compact q
  let K : TopologicalSpace.PositiveCompacts (UG q) :=
    ⟨⟨Set.univ,isCompact_univ⟩,by change (interior (Set.univ : Set (UG q))).Nonempty; simp⟩
  exact ⟨Measure.haarMeasure K, ⟨Measure.haarMeasure_self (K₀ := K)⟩, inferInstance⟩

theorem tensor_cont (q n : ℕ) : Continuous fun X : UG q => tensor X.val n := by
  apply continuous_matrix
  intro i j
  have h : Continuous (fun X : UG q => X.val) := continuous_subtype_val
  exact continuous_finsetProd univ fun a _ => h.matrix_elem (i a) (j a)

theorem sector_cont (T : Raw.Expansion q A) (n : ℕ) :
    Continuous fun X : UG q => sector T n X.val :=
  (continuous_const.matrix_mul (tensor_cont q n)).matrix_mul continuous_const

/-- Continuity and the representation law for both full actions. -/
theorem actions (q n : ℕ) :
    Action (fun X : Modes q => sym X n) ∧ Action (fun X : Modes q => extPower X n) := by
  refine ⟨⟨sector_cont (Tensor.symmetric (q := q) (N := n)) n,fun X => ?_,fun X Y => ?_⟩,
    ⟨sector_cont (Tensor.squareFree (q := q) (N := n) true) n,fun X => ?_,fun X Y => ?_⟩⟩
  · exact (symmetric_laws (X := X.val) X.property.1 n X.val).1
  · exact (symmetric_laws (X := Y.val) Y.property.1 n X.val).2
  · exact (exterior_laws (X := X.val) X.property.1 n X.val).1
  · exact (exterior_laws (X := Y.val) Y.property.1 n X.val).2

end ParticleLoss.Haar
