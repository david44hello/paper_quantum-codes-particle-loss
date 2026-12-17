/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Nested.Model
public import ParticleLoss.Boson.Model

/-! # Independent particle losses and independent qubit decays

A particle mask lives on the N tensor positions. A damping mask lives
on the q qubits. The two sample spaces are kept separate.
-/

@[expose] public section
noncomputable section

namespace ParticleLoss.Damping
open Finset Nested
open scoped ComplexConjugate
variable {q N t : ℕ} {I A E : Type} {γ : ℝ}

/-- Probability of one particular mask of lost particle positions. -/
def trial (γ : ℝ) (P : Finset (Fin N)) : ℝ :=
  (∏ _i ∈ P, γ) * (∏ _i ∈ Pᶜ, (1-γ))

def probability (γ : ℝ) (N t : ℕ) : ℝ :=
  (N.choose t : ℝ) * γ^t * (1-γ)^(N-t)

/-- Survivor matrix entry on an arbitrary input cross term. -/
def traceLost [Fintype E] (V : Split I A E) (v w : I → ℂ) (a b : A) : ℂ :=
  ∑ e, V v a e * conj (V w b e)

/-- A mask reorders the tensor factors before the fixed split. In a
symmetric sector the sign is positive. In an alternating sector the
permutation can introduce a common minus sign. -/
def permuted (V : Split I A E) (neg : Bool) : Split I A E :=
  fun v a e => if neg then -V v a e else V v a e

/-- One diagonal block of the direct sum with a classical count register.
The individual position mask and the lost occupation are both discarded. -/
def countBlock [Fintype E] (γ : ℝ) (neg : Sector N t → Bool) (V : Split I A E)
    (v w : I → ℂ) (a b : A) : ℂ :=
  ∑ P, (trial γ P.val : ℂ) * traceLost (permuted V (neg P)) v w a b

/-- One qubit. A jump takes 1 to 0. The no-jump matrix is diagonal
with entries 1 and √(1−γ). -/
def site (γ : ℝ) (jump outBit inBit : Bool) : ℂ :=
  if jump then
    if !outBit && inBit then (Real.sqrt γ : ℂ) else 0
  else if outBit = inBit then
    if inBit then (Real.sqrt (1-γ) : ℂ) else 1
  else 0

/-- The tensor product at a specified jump mask on q qubits. An arbitrary
binary string is identified with the set of its occupied sites. -/
def entry (γ : ℝ) (T Y B : Finset (Fin q)) : ℂ :=
  ∏ i : Fin q, site γ (decide (i ∈ T)) (decide (i ∈ Y)) (decide (i ∈ B))

def damp (γ : ℝ) (v : Sector q N → ℂ) (Y T : Finset (Fin q)) : ℂ :=
  ∑ B, entry γ T Y B.val * v B

/-- A count of t jumps, without the jump record. -/
def decayBlock (γ : ℝ) (t : ℕ) (v w : Sector q N → ℂ) (Y Z : Finset (Fin q)) : ℂ :=
  ∑ T : Sector q t, damp γ v Y T.val * conj (damp γ w Z T.val)

end ParticleLoss.Damping
