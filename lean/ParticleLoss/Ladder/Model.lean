/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Okada.Model

/-! # One-mode annihilators and the contraction of both matrix indices -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Ladder
open Finset Matrix ParticleLoss.Boson ParticleLoss.Okada
open scoped ComplexConjugate
variable {q N n K j : ℕ}

abbrev Endo (q n : ℕ) := Matrix (Occ q n) (Occ q n) ℂ

def hs (X Y : Endo q n) : ℂ := trace (Xᴴ * Y)

def amp (i : Fin q) (Y : Occ q n) : ℂ :=
  (Real.sqrt ((Y.toMultiset.count i + 1 : ℕ) : ℝ) : ℂ)

def ann (n : ℕ) (i : Fin q) : Matrix (Occ q n) (Occ q (n+1)) ℂ :=
  Matrix.of fun Y B => if Sym.cons i Y = B then amp i Y else 0

def gen : (n : ℕ) → Fin q → Fin q → Endo q n
  | 0, _, _ => 0
  | n+1, i, j => (ann n i)ᴴ * ann n j

/-- Contract one index on each side, unnormalized. -/
def contract (q n : ℕ) : Endo q (n+1) →ₗ[ℂ] Endo q n where
  toFun X := ∑ i, ann n i * X * (ann n i)ᴴ
  map_add' _ _ := by simp only [Matrix.mul_add,Matrix.add_mul,sum_add_distrib]
  map_smul' _ _ := by
    simp only [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply,Finset.smul_sum]

def raiseBoth (q n : ℕ) : Endo q n →ₗ[ℂ] Endo q (n+1) where
  toFun X := ∑ i, (ann n i)ᴴ * X * ann n i
  map_add' _ _ := by simp only [Matrix.mul_add,Matrix.add_mul,sum_add_distrib]
  map_smul' _ _ := by
    simp only [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply,Finset.smul_sum]

/-- Contraction followed by its adjoint at the same degree. -/
def composite (q : ℕ) : (n : ℕ) → Endo q n →ₗ[ℂ] Endo q n
  | 0 => 0
  | n+1 => (raiseBoth q n).comp (contract q n)

end ParticleLoss.Ladder
