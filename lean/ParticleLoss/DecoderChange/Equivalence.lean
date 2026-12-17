/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.DecoderChange.Columns
import Mathlib.Tactic

/-! # Transport of every logical recovery equation -/
@[expose] public section
noncomputable section

namespace ParticleLoss.DecoderChange
open Finset Matrix ParticleLoss.Binary ParticleLoss.Boson
open scoped ComplexConjugate
variable {n K r : ℕ} {S : Type} [Fintype S]

/-- Recovery equations agree for every logical matrix unit. -/
theorem recovers (C : TwoMode.Encoder K) (R : TwoMode.Recovery K r) :
    ParticleLoss.Recovers (Boson.splitLoss 2 (n+1) 1) (encodeWord n C) (decoder n R) ↔
      TwoMode.Recovers (n+1) C R := by
  rw [ParticleLoss.Recovers, TwoMode.Recovers,tp]
  apply and_congr_right
  intro _
  have he (a : Fin r) (k l x y : Fin K) :
      ∑ e, decode (decoder n R) (Boson.splitLoss 2 (n+1) 1 (encodeWord n C k)) a x e *
        conj (decode (decoder n R) (Boson.splitLoss 2 (n+1) 1 (encodeWord n C l)) a y e) =
      ∑ b, TwoMode.amplitude (n+1) C R a b x k *
        conj (TwoMode.amplitude (n+1) C R a b y l) := by
    symm
    refine Fintype.sum_equiv bits _ _ fun b => ?_
    rw [show bits b = bit b from rfl, amplitude, amplitude]
  simp only [he]

/-- Every finite physical recovery can be transported to the raw model. -/
theorem transport (C : TwoMode.Encoder K) (R : Recovery K (Occ 2 n) S)
    (h : ParticleLoss.Recovers (Boson.splitLoss 2 (n+1) 1) (encodeWord n C) R) :
    TwoMode.Recovers (n+1) C (rawDecoder R) := by
  apply (recovers C _).mp
  constructor
  · intro Y Z
    rw [← h.1 Y Z]
    exact Fintype.sum_equiv (Fintype.equivFin S).symm _ _
      fun a => by simp only [columns]
  · intro k l x y
    rw [← h.2 k l x y]
    exact Fintype.sum_equiv (Fintype.equivFin S).symm _ _
      fun a => by simp only [decode, columns]

/-- Equivalence on supported encoders. -/
theorem corrects (C : TwoMode.Encoder K) (ht : ∀ k i, n+1 < i → C k i = 0) :
    ParticleLoss.Corrects (Boson.splitLoss 2 (n+1) 1) (encodeWord n C) ↔
      TwoMode.Corrects (n+1) C := by
  have ho : TwoMode.Orthonormal (n+1) C ↔ Orth (encodeWord n C) := orthogonal C ht
  constructor
  · rintro ⟨h,S,hs,R,hr⟩
    exact ⟨ho.mpr h,Fintype.card S,rawDecoder R,transport C R hr⟩
  · rintro ⟨h,r,R,hr⟩
    exact ⟨ho.mp h, Fin r, inferInstance,decoder n R,(recovers C R).mpr hr⟩

/-- Equivalence for all physical code bases without any coordinate premise. -/
theorem physical_corrects (W : Fin K → H (n+1)) :
    ParticleLoss.Corrects (Boson.splitLoss 2 (n+1) 1) W ↔
      TwoMode.Corrects (n+1) (fun k => rawWord (W k)) := by
  let C := fun k => rawWord (W k)
  have he : encodeWord n C = W := funext fun k => (word (W k)).2
  have hh := corrects C (n := n) (fun k => (word (W k)).1)
  rw [he] at hh
  exact hh

end ParticleLoss.DecoderChange
