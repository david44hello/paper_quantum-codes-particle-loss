/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Nested.Model
public import ParticleLoss.Boson.Model
public import Mathlib.Data.Fin.Embedding

@[expose] public section
noncomputable section

namespace ParticleLoss.Padding
open Finset Nested
open scoped ComplexConjugate

variable {q u m N t K : ℕ} {I I' A A' E E' : Type}

/-- Embed a coordinate vector by putting zero on unused labels. -/
def push (ι : I ↪ I') (x : I → ℂ) : I' → ℂ :=
  Function.extend ι x 0

def pushCode (ι : I ↪ I') (W : Fin K → I → ℂ) (k : Fin K) := push ι (W k)

/-- Both output registers acquire zero amplitudes outside their original
sets of labels. No condition on the larger split off the embedded input. -/
def Compatible (ι : I ↪ I') (α : A ↪ A') (ε : E ↪ E')
    (V : Split I A E) (V' : Split I' A' E') : Prop :=
  ∀ v a e, V' (push ι v) a e = push α (fun b => push ε (V v b) e) a

def vacant (h : u ≤ q) (m : ℕ) : Sector u m ↪ Sector q m where
  toFun B := ⟨B.val.map (Fin.castLEEmb h), by rw [card_map, B.property]⟩
  inj' := fun _ _ he => Subtype.ext (Finset.map_injective _ (congrArg Subtype.val he))

def uncapped (q m : ℕ) : Sector q m ↪ Boson.Occ q m where
  toFun B := Sym.mk B.val.val B.property
  inj' := fun _ _ he => Subtype.ext (Finset.val_injective (congrArg Sym.toMultiset he))

end ParticleLoss.Padding
