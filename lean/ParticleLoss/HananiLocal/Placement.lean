/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiLocal.Embedding
import Mathlib.Tactic

/-! # Putting the common point outside the remaining class -/
@[expose] public section
noncomputable section

namespace ParticleLoss.HananiLocal
open Finset Families Hanani KirkmanGlue Starter
variable {V W I J X : Type} {q K : ℕ} {D : Blocks q K} {r : Fin K}
/-- Map a prescribed argument to a prescribed member of the range. -/
theorem place (S : Finset W) (x : Fin q) (y : W) (hy : y ∈ S) (hc : S.card = q) :
    ∃ e : Fin q ↪ W, e x = y ∧ (· ∈ Set.range e) = (· ∈ S) := by
  let a : Fin q ≃ ↥S := Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_fin,hc])
  let b := (Equiv.swap x (a.symm ⟨y,hy⟩)).trans a
  refine ⟨b.toEmbedding.trans (Function.Embedding.subtype (· ∈ S)),?_,?_⟩
  · change (b x).val = y
    simp [b]
  · funext z
    apply propext
    constructor
    · rintro ⟨i,rfl⟩
      exact (b i).property
    · intro hz
      exact ⟨b.symm ⟨z,hz⟩,congrArg Subtype.val (b.apply_symm_apply ⟨z,hz⟩)⟩

theorem align_proof (L : Finset X) (h : Present (2*L.card+1)) :
    ∃ A, Aligned L A := by
  obtain ⟨k,A,s,hA⟩ := h
  obtain ⟨x,hx⟩ := reserve_proof hA
  obtain ⟨hn,hc⟩ := (finite_iff_proof _ _).mp hA
  let S : Finset (Point X) := insertNone (univ ×ˢ L)
  have hs : (· ∈ S) = within L := by
    funext p
    rcases p with _ | ⟨b,i⟩ <;> simp [S,within]
  obtain ⟨e,he,re⟩ := place S x none none_mem_insertNone (by simp [S])
  obtain ⟨f,hf,rf⟩ := place (insertNone L) s none none_mem_insertNone
    (by rw [card_insertNone]; omega)
  have hp := move_proof e f hn
  rw [re,hs,rf,hf] at hp
  refine ⟨_,hp,?_⟩
  have miss := mt (hit_push e f A s x).mp hx
  rw [he,hf] at miss
  exact miss

end ParticleLoss.HananiLocal
