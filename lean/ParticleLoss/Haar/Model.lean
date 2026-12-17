/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Linkage.Model
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Basic

/-! # Haar averaging over the full unitary mode group -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Haar
open Finset Matrix MeasureTheory ParticleLoss.Bound ParticleLoss.Entropy
open ParticleLoss.Schur ParticleLoss.Power ParticleLoss.SectorAction ParticleLoss.Covariance
open scoped Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
variable {q n : ℕ} {A : Type} [Fintype A] [DecidableEq A]
variable {D : Modes q → Matrix A A ℂ}

abbrev UG (q : ℕ) := ↥(unitary (Modes q))

scoped instance measurable (q : ℕ) : MeasurableSpace (UG q) := borel _
scoped instance borelSpace (q : ℕ) : BorelSpace (UG q) := ⟨rfl⟩

/-- Continuous unitary representation with the argument restricted to U(q). -/
structure Action (D : Modes q → Matrix A A ℂ) : Prop where
  cont : Continuous (fun U : UG q => D U.val)
  unit : ∀ U : UG q, (D U.val)ᴴ * D U.val = 1
  mul : ∀ U V : UG q, D (U*V).val = D U.val * D V.val

def orbit (D : Modes q → Matrix A A ℂ) (M : Matrix A A ℂ) (U : UG q) :=
  act (D U.val) M

def average (μ : Measure (UG q)) (D : Modes q → Matrix A A ℂ) (M : Matrix A A ℂ) :=
  ∫ U, orbit D M U ∂μ

end ParticleLoss.Haar
