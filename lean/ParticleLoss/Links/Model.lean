/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Comparison.Model
public import ParticleLoss.Affine.Model
public import ParticleLoss.TwoMode.Model
public import Mathlib.Analysis.Matrix.PosDef

/-! # Boundary cases, class sizes and matrix elements -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Links
open Finset Nested Progression Families Comparison
open scoped ComplexConjugate ComplexOrder
variable {q N t K : ℕ} {I A E S : Type}

open scoped Classical in
def classSize (D : Blocks q K) (k : Fin K) (b : ℕ) : ℕ :=
  (univ.filter fun B : Finset (Fin q) => D k B ∧ B.card = b).card

open scoped Classical in
def missed (D : Blocks q K) (k : Fin K) : ℕ :=
  (univ.filter fun i : Fin q => ¬ Through D 3 i k).card

/-- Trace over the survivors in the uniform purification, retaining
the reference and the loss register. -/
def reference [Fintype A] (V : Split I A E) (W : Fin K → I → ℂ)
    (k l : Fin K) (e f : E) : ℂ :=
  ∑ a, (scale K * V (W k) a e) * conj (scale K * V (W l) a f)

/-- Linear extension of the decoded matrix units to any logical matrix. -/
def throughDecoder [Fintype A] [Fintype E] [Fintype S] (V : Split I A E)
    (W : Fin K → I → ℂ) (R : Recovery K A S) (ρ : Matrix (Fin K) (Fin K) ℂ)
    (x y : Fin K) : ℂ :=
  ∑ k, ∑ l, ρ k l * ∑ s, ∑ e, decode R (V (W k)) s x e *
    conj (decode R (V (W l)) s y e)

end ParticleLoss.Links
