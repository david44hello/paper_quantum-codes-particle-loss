/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Affine.Model
public import ParticleLoss.Bound.Model

/-! # The eight-mode code in fermionic Fock space

The mode labels are zero based. We use the occupation ordering of
Lévay and Holweck, J. Phys. A 51 (2018), 325301, equations (7)–(10)
and (76). The diagonal checks are the three binary digits and total
parity. The remaining product XYXYXYXY complements the string and
has the sign of the low-bit check, since it has four Y factors.
-/

@[expose] public section
noncomputable section

namespace ParticleLoss.Majorana
open Finset Nested
open scoped ComplexConjugate

abbrev Mode := Fin 8
abbrev Occupation := Finset Mode
abbrev State := Occupation → ℂ
abbrev Fault := Option (Mode × Bool)

/-- The four diagonal Pauli products, evaluated before converting to signs. -/
def checks (B : Occupation) : Prop :=
  B.card % 2 = 0 ∧ ∀ j : Fin 3, (B.filter fun i => i.val / 2^j.val % 2 = 1).card % 2 = 0

def productXY (v : State) (B : Occupation) : ℂ :=
  (-1 : ℂ) ^ (B.filter fun i => i.val % 2 = 1).card * v Bᶜ

def Stabilized (v : State) : Prop :=
  (∀ B, v B ≠ 0 → checks B) ∧ productXY v = v

def WeightFour (v : State) : Prop := ∀ B, v B ≠ 0 → B.card = 4

/-- Seven pairs of complementary affine planes, together with the
pair consisting of the vacuum and the filled state. -/
def seed : Fin 8 → Occupation :=
  Fin.cases ∅ (fun k => Affine.level Affine.binary k 0)

def basis (k : Fin 8) (B : Occupation) : ℂ :=
  if B = seed k ∨ B = (seed k)ᶜ then scale 2 else 0

def four (k : Fin 7) (B : Sector 8 4) : ℂ := basis k.succ B.val

def singleMode (i : Mode) : Sector 8 1 := ⟨{i},card_singleton i⟩

def embed (v : Sector 8 4 → ℂ) (B : Occupation) : ℂ :=
  if h : B.card = 4 then v ⟨B,h⟩ else 0

/-- Jordan–Wigner sign with smaller coordinates first. -/
def sign (i : Mode) (B : Occupation) : ℂ := (-1 : ℂ) ^ (B.filter fun j => j < i).card

def lower (i : Mode) (v : State) (B : Occupation) : ℂ :=
  if i ∈ B then 0 else sign i B * v (insert i B)

def raise (i : Mode) (v : State) (B : Occupation) : ℂ :=
  if i ∈ B then sign i B * v (B.erase i) else 0

def error : Fault → State → State
  | none, v => v
  | some (i,false), v => raise i v + lower i v
  | some (i,true), v => Complex.I • (raise i v - lower i v)

def noise {E : Type} (w : E → Fault → ℂ) : Split Occupation Occupation E :=
  fun v B e => ∑ f, w e f * error f v B

end ParticleLoss.Majorana
