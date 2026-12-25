/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Field

/-!
# Two-mode particle loss in symmetric tensor coordinates

An entry x i is the common amplitude on each binary string with i first-mode
particles. Thus the coefficient in the orthonormal occupation basis is
√(N.choose i) times x i. Splitting off a single tensor factor amounts to
taking x i or x (i+1). The lost bit is summed out before recovery.
-/

@[expose] public section
noncomputable section

namespace ParticleLoss.TwoMode
open Finset
open scoped ComplexConjugate

abbrev Word := ℕ → ℂ
abbrev Encoder (K : ℕ) := Fin K → Word
abbrev Gram := Bool → Bool → ℂ

def weight (n i : ℕ) : ℂ := n.choose i

def pair (n : ℕ) (x y : Word) : ℂ :=
  ∑ i ∈ range (n+1), weight n i * x i * conj (y i)

def slice (b : Bool) (x : Word) : Word := fun i => x (i + b.toNat)

def fock (n : ℕ) (x : Word) (i : ℕ) : ℂ :=
  (Real.sqrt (n.choose i : ℝ) : ℂ) * x i

variable {K : ℕ}

def Orthonormal (N : ℕ) (C : Encoder K) : Prop :=
  (∀ k i, N < i → C k i = 0) ∧
  ∀ k l, pair N (C k) (C l) = if k = l then 1 else 0

/-- Both logical indices and both loss indices vary independently.
No rank assumption is made on the common lost-particle matrix. -/
def Flat (N : ℕ) (C : Encoder K) (G : Gram) : Prop :=
  ∀ k l b d, pair (N-1) (slice b (C k)) (slice d (C l)) =
    if k = l then G b d else 0

/-- A recovery Kraus matrix indexed by recovery outcome, logical output
and survivor occupation. Columns act on the raw symmetric coordinates. -/
abbrev Recovery (K r : ℕ) := Fin r → Fin K → ℕ → ℂ

def amplitude {r : ℕ} (N : ℕ) (C : Encoder K) (R : Recovery K r)
    (a : Fin r) (b : Bool) (x k : Fin K) : ℂ :=
  ∑ i ∈ range N, R a x i * slice b (C k) i

/-- Trace preservation in the weighted coordinates and recovery of every
logical matrix unit. The recovery matrices have no lost-mode argument. -/
def Recovers {r : ℕ} (N : ℕ) (C : Encoder K) (R : Recovery K r) : Prop :=
  (∀ i < N, ∀ j < N, (∑ a, ∑ x, R a x i * conj (R a x j)) =
    if i = j then weight (N-1) i else 0) ∧
  ∀ k l x y, (∑ a, ∑ b, amplitude N C R a b x k * conj (amplitude N C R a b y l)) =
    if x = k ∧ y = l then 1 else 0

def Corrects (N : ℕ) (C : Encoder K) : Prop :=
  Orthonormal N C ∧ ∃ r : ℕ, ∃ R : Recovery K r, Recovers N C R

def Perfect (N : ℕ) : Prop :=
  ∃ K : ℕ, 2*K = N ∧ ∃ C : Encoder K, Corrects N C

def projector (C : Encoder K) (i j : ℕ) : ℂ :=
  ∑ k, C k i * conj (C k j)

def centered (N : ℕ) (C : Encoder K) (i j : ℕ) : ℂ :=
  projector C i j - if i = j then (K : ℂ) / ((N+1 : ℂ) * weight N i) else 0

def scale (m : ℕ) : ℂ := (Real.sqrt (m : ℝ) : ℂ)⁻¹

def codeTwo : Encoder 1 := fun _ i => if i = 1 then scale 2 else 0

def codeFour : Encoder 2 := fun k i =>
  if k = 0 then (if i = 0 ∨ i = 4 then scale 2 else 0)
  else if i = 2 then scale 6 else 0

def codeSix : Encoder 3 := fun k i =>
  if k = 0 then (if i = 3 then scale 20 else 0)
  else if k = 1 then (if i = 5 then scale 10 else if i = 0 then 2 * scale 10 else 0)
  else if i = 1 then scale 10 else if i = 6 then -2 * scale 10 else 0

end ParticleLoss.TwoMode
