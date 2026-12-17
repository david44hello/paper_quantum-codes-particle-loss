/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SectorAction.Places
public import ParticleLoss.TwoMode.Model

/-! # Binary words in the orthonormal occupation basis -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Binary
open Finset Matrix ParticleLoss.TwoMode ParticleLoss.Boson ParticleLoss.Raw
open ParticleLoss.Tensor ParticleLoss.SectorAction
open scoped ComplexConjugate
variable {n m t N K : ℕ}

abbrev H (n : ℕ) := Occ 2 n → ℂ
abbrev Op (n : ℕ) := Matrix (Occ 2 n) (Occ 2 n) ℂ

/-- Label 1 counts the first mode in the weighted coordinates. -/
def index (B : Occ 2 n) : ℕ := B.toMultiset.count 1

def countIndex (B : Occ 2 n) : Fin (n+1) :=
  ⟨index B, Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans_eq B.property)⟩

def root (n i : ℕ) : ℂ := (Real.sqrt (n.choose i : ℝ) : ℂ)

def physical (n : ℕ) (x : Word) : H n := fun B => fock n x (index B)

def bit (b : Bool) : Occ 2 1 := Sym.oneEquiv (if b then 1 else 0)

/-- Tensor regrouping when the input count is written as a sum. -/
def split (m t : ℕ) (v : H (m+t)) : Matrix (Occ 2 m) (Occ 2 t) ℂ :=
  Matrix.of fun Y Z => ∑ B, cut 2 (m+t) t m Y Z B * v B

end ParticleLoss.Binary
