/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FourPositions.Model

/-! # Residual factors with odd diameter -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FourFactors
open Finset ParticleLoss.FourJoin ParticleLoss.FourPattern ParticleLoss.FourPositions
variable {n : ℕ}

def Matching (m : Position n → Position n) : Prop :=
  Function.Involutive m ∧ ∀ x, m x ≠ x

/-- A sign is specified from the even side of every vertical edge. -/
def partner (u x : Position n) := if parity x = 0 then x+u else x-u

def bottom (u x : Position n) := if parity x = 0 then x else x-u

def color (d : ℕ) (x : Position n) : Fin 3 :=
  if x.val+d < width n then ⟨(x.val / d) % 2,by omega⟩ else 2

def shade (d : ℕ) (u x : Position n) := color d (bottom u x)

/-- Each vertex takes the forward edge, backward edge, or its vertical edge
according to the prescribed color. -/
def move (d : ℕ) (u : Position n) (c : Fin 3) (x : Position n) :=
  if shade d u x = c then x+pos d
  else if shade d u (x-pos d) = c then x-pos d else partner u x

abbrev Label (n : ℕ) := Fin 3 ⊕ (Batch n × Fin 3) ⊕ Batch n

def mate (i : Fin 3) : Label n → Position n → Position n
  | .inl c => move (6*n+4) (pos (diameter n)) c
  | .inr (.inl (k,c)) => move (evenStep k) (pos (oddStep i k)) c
  | .inr (.inr k) => partner (-pos (oddStep i k))

def Listed (m : Position n → Position n) (e : Place n → Edge n) : Prop :=
  (∀ k, (e k).card ≤ 2) ∧ ∀ x, ∃ k, x ∈ e k ∧ m x ∈ e k

end ParticleLoss.FourFactors
