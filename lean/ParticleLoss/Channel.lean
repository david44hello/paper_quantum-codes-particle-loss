/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Prod

/-! # Finite particle loss and recovery

The convention here is linear in the first vector. The indices of a split
are the survivor and the lost occupation, in that order. Recovery has a
separate Kraus index, with no access to the lost occupation.
-/

@[expose] public section
noncomputable section

namespace ParticleLoss
open scoped ComplexConjugate

def scale (m : ℕ) : ℂ := (Real.sqrt (m : ℝ) : ℂ)⁻¹

variable {I A E S : Type} {K : ℕ}

abbrev Split (I A E : Type) := (I → ℂ) → A → E → ℂ
abbrev Recovery (K : ℕ) (A S : Type) := S → Fin K → A → ℂ

def encode (W : Fin K → I → ℂ) (x : Fin K → ℂ) (B : I) : ℂ :=
  ∑ k, x k * W k B

def Orth [Fintype I] (W : Fin K → I → ℂ) : Prop :=
  ∀ k l, (∑ B, W k B * conj (W l B)) = if k = l then 1 else 0

def marginal [Fintype A] (X Y : A → E → ℂ) (e f : E) : ℂ :=
  ∑ a, X a e * conj (Y a f)

def Common [Fintype A] (V : Split I A E) (W : Fin K → I → ℂ) (G : E → E → ℂ) : Prop :=
  ∀ k l e f, marginal (V (W k)) (V (W l)) e f = if k = l then G e f else 0

def decode [Fintype A] (R : Recovery K A S) (v : A → E → ℂ)
    (s : S) (j : Fin K) (e : E) : ℂ :=
  ∑ a, R s j a * v a e

def TP [Fintype S] [DecidableEq A] (R : Recovery K A S) : Prop :=
  ∀ a b, (∑ s, ∑ j, R s j a * conj (R s j b)) = if a = b then 1 else 0

/-- The operation on the survivors preserves trace, and after summing
both inaccessible registers it restores each logical matrix unit. -/
def Recovers [Fintype A] [Fintype E] [Fintype S] [DecidableEq A]
    (V : Split I A E) (W : Fin K → I → ℂ) (R : Recovery K A S) : Prop :=
  TP R ∧ ∀ k l x y, (∑ s, ∑ e, decode R (V (W k)) s x e *
    conj (decode R (V (W l)) s y e)) = if x = k ∧ y = l then 1 else 0

def Corrects [Fintype I] [Fintype A] [Fintype E] [DecidableEq A]
    (V : Split I A E) (W : Fin K → I → ℂ) : Prop :=
  Orth W ∧ ∃ (S : Type) (_ : Fintype S) (R : Recovery K A S), Recovers V W R

end ParticleLoss
