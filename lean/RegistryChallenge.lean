/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Exact equality for one loss in two bosonic modes

An orthonormal code is corrected by a finite trace-preserving recovery
acting on the survivors. The lost mode is summed out independently of
the recovery outcome. Equality is with the unrounded ratio N/2.
-/

@[expose] public section
noncomputable section

namespace ParticleLoss
open scoped ComplexConjugate

def scale (m : ℕ) : ℂ := (Real.sqrt (m : ℝ) : ℂ)⁻¹

variable {I A E S : Type} {K : ℕ}

abbrev Split (I A E : Type) := (I → ℂ) → A → E → ℂ
abbrev Recovery (K : ℕ) (A S : Type) := S → Fin K → A → ℂ

def Orth [Fintype I] (W : Fin K → I → ℂ) : Prop :=
  ∀ k l, (∑ B, W k B * conj (W l B)) = if k = l then 1 else 0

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

namespace Boson
open Finset Matrix
variable {q : ℕ}

/-- Bosonic occupation vectors as multisets of mode labels. -/
abbrev Occ (q n : ℕ) := Sym (Fin q) n

/-- The number of ways of selecting particles of the specified modes. -/
def ways (B Z : Multiset (Fin q)) : ℕ :=
  ∏ i, (B.count i).choose (Z.count i)

def coeff (n m : ℕ) (B T : Multiset (Fin q)) : ℂ :=
  (Real.sqrt (ways B T : ℝ) : ℂ) * scale (n.choose m)

/-- Remove Z from B, leaving T. The coefficient includes the factorial
for repeated occupation in every mode. -/
def cut (q n m r : ℕ) (Z : Occ q r) : Matrix (Occ q m) (Occ q n) ℂ :=
  Matrix.of fun T B => if Z.toMultiset + T.toMultiset = B.toMultiset then
    coeff n m B.toMultiset T.toMultiset else 0

/-- The two output indices represent the survivor and the environment.
This is independent of the chosen code. -/
def splitLoss (q N t : ℕ) : Split (Occ q N) (Occ q (N-t)) (Occ q t) :=
  fun v Y T => ∑ B, cut q N t (N-t) Y T B * v B

end Boson

namespace Binary

abbrev H (n : ℕ) := Boson.Occ 2 n → ℂ

end Binary

namespace SpinLink
open ParticleLoss.Binary
variable {N : ℕ}

/-- An exact two-mode code with logical dimension N/2 exists
precisely at two, four and six particles for N at least two. -/
theorem attainment (hN : 2 ≤ N) :
    (∃ K, 2*K = N ∧ ∃ W : Fin K → H N, Corrects (Boson.splitLoss 2 N 1) W) ↔
    N = 2 ∨ N = 4 ∨ N = 6 := by
  sorry

end SpinLink
end ParticleLoss
