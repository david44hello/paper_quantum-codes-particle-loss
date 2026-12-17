/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.EvenPositions.Model

/-! # Resolving the high distances with a separate half-turn only at even diameter -/
@[expose] public section
noncomputable section

namespace ParticleLoss.EvenFactors
open Finset ParticleLoss.EvenJoin ParticleLoss.EvenPattern ParticleLoss.EvenPositions
variable {n : Shape}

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

abbrev High (n : Shape) := Fin ((n.h+1)/2)
abbrev Minus (n : Shape) := Fin (n.h/2)
abbrev Last (n : Shape) := Fin (1-n.h%2)

abbrev Label (n : Shape) :=
  (Batch n × Fin 3) ⊕ Batch n ⊕ (High n × Fin 3) ⊕ Minus n ⊕ Last n

def extra (n : Shape) (j : ℕ) := 6*n.k+4+2*j

def mate (i : Fin 3) : Label n → Position n → Position n
  | .inl (k,c) => move (evenStep k) (pos (oddStep i k)) c
  | .inr (.inl k) => partner (-pos (oddStep i k))
  | .inr (.inr (.inl (k,c))) => move (extra n k.val) (pos (extra n k.val+1)) c
  | .inr (.inr (.inr (.inl k))) => partner (-pos (extra n k.val+1))
  | .inr (.inr (.inr (.inr _))) => fun x => x + pos (diameter n)

def Listed (m : Position n → Position n) (e : Place n → Edge n) : Prop :=
  (∀ k, (e k).card ≤ 2) ∧ ∀ x, ∃ k, x ∈ e k ∧ m x ∈ e k

end ParticleLoss.EvenFactors
