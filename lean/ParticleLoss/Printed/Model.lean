/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Symmetric.Model
public import ParticleLoss.TwoMode.Creation
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! # The printed creation and annihilation operators -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Printed
open Finset ParticleLoss.TwoMode ParticleLoss.Symmetric
open scoped ComplexConjugate
variable {M N K n r p j : ℕ}

/-- Annihilate r particles, of which a are in the first mode. -/
def annihilate (M r a : ℕ) (x : Word) : Word :=
  fun i => (Real.sqrt (M.descFactorial r : ℝ) : ℂ) * window x a i

def factorials (r a : ℕ) : ℕ := a.factorial * (r-a).factorial

/-- Occupation matrix entry in the orthonormal basis, from the raw kernel. -/
def rho (M r : ℕ) (x : Word) (a b : ℕ) : ℂ :=
  (Real.sqrt (r.choose a : ℝ) : ℂ) * (Real.sqrt (r.choose b : ℝ) : ℂ) *
    reduced M r x a b

/-- A raw creation is √(n+1) times a physical creation on degree n. -/
def create (n : ℕ) (b : Bool) (x : Word) : Word :=
  if b then createY x else createX n x

def build (n : ℕ) : List Bool → Word → Word
  | [] => id
  | b :: bs => fun x => create (n+bs.length) b (build n bs x)

abbrev Index (j : ℕ) := Fin j × Fin (j+1)

def letters (j p : ℕ) := List.replicate p true ++ List.replicate (j-1-p) false

/-- The input has 2N = 4j particles. The intermediate degree is 3j
and the output has 4j−1 particles. -/
def out (j : ℕ) := 4*j-1

def factor (j : ℕ) : ℂ :=
  (Real.sqrt ((4*j).descFactorial j : ℝ) : ℂ) *
    TwoMode.scale ((out j).descFactorial (j-1))

def act (j : ℕ) (s : Index j) (x : Word) : Word :=
  fun i => factor j * build (3*j) (letters j s.1) (window x s.2) i

def coherent (n : ℕ) (z w : ℂ) : Word := fun i => z^i * w^(n-i)

/-- A finite linear combination of marginal entries of order at most p. -/
inductive Normal (M p : ℕ) : (Word → ℂ) → Prop where
  | entry (r a b : ℕ) (hr : r ≤ p) (ha : a ≤ r) (hb : b ≤ r) :
      Normal M p (fun x => reduced M r x a b)
  | add {f g} (hf : Normal M p f) (hg : Normal M p g) : Normal M p (fun x => f x + g x)
  | mul (c : ℂ) {f} (hf : Normal M p f) : Normal M p (fun x => c * f x)

/-- The input basis vector at i is √choose(M,i) times delta M i.
For quadratic forms its squared scalar supplies the weight in this trace. -/
def average (M : ℕ) (f : Word → ℂ) : ℂ :=
  ((M:ℂ)+1)⁻¹ * ∑ i ∈ range (M+1), weight M i * f (delta M i)

def gram (j : ℕ) (s t : Index j) : ℂ :=
  average (4*j) (fun x => pair (out j) (act j s x) (act j t x))

def energy (j : ℕ) (c : Index j → ℂ) : ℂ :=
  ∑ s, ∑ t, c s * conj (c t) * gram j s t

/-- Matrices in the weighted coordinate bases on both sides. -/
def column (j : ℕ) (s : Index j) (i : Fin (4*j+1)) (k : Fin (out j+1)) : ℂ :=
  act j s (delta (4*j) i) k

def vector (j : ℕ) (x : Word) (s : Index j) (k : Fin (out j+1)) : ℂ := act j s x k

end ParticleLoss.Printed
