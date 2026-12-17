/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.KirkmanGlue.Partners
public import ParticleLoss.Families.Cubic
import Mathlib.Tactic

/-! # Centering local rows at a chosen point -/

@[expose] public section
noncomputable section

namespace ParticleLoss.KirkmanGlue
open Finset Families Kirkman Starter
variable {V W X I J : Type} {m k : ℕ}

def paired (f : I ↪ X) : Point I ↪ Point X :=
  ((Function.Embedding.refl Bool).prodMap f).optionMap

theorem paired_center (f : I ↪ X) (i : I) :
    (center i).map (paired f) = center (f i) := by
  refine eq_of_subset_of_card_le ?_ (by rw [card_map,center_size,center_size])
  intro x hx
  obtain ⟨_|⟨b,j⟩,hp,rfl⟩ := mem_map.mp hx
  · exact center_infty _
  · obtain rfl := (mem_center _ _ _).mp hp
    exact (mem_center _ _ _).mpr rfl

theorem paired_range (f : I ↪ X) (L : Finset X) (hf : ∀ i, i ∈ Set.range f ↔ i ∈ L) :
    (fun x => x ∈ Set.range (paired f)) = within L := by
  funext x
  apply propext
  rcases x with _ | ⟨b,j⟩
  · exact iff_true_intro ⟨none,rfl⟩
  · change _ ↔ j ∈ L
    rw [← hf]
    constructor
    · rintro ⟨_|⟨c,i⟩,he⟩
      · cases he
      · exact ⟨i,congrArg Prod.snd (Option.some.inj he)⟩
    · rintro ⟨i,rfl⟩
      exact ⟨some (b,i),rfl⟩

theorem on_subset {D : System V I} (h : On D (fun _ => True) (fun _ => True))
    (o : V) (L : Finset X) (f : I ↪ X) (hf : ∀ i, i ∈ Set.range f ↔ i ∈ L) :
    ∃ E, Centered L E := by
  obtain ⟨e,he⟩ := partners h o
  let g := e.symm.toEmbedding.trans (paired f)
  have rg : (fun x => x ∈ Set.range g) = within L := by
    rw [← paired_range f L hf]
    funext x
    apply propext
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨e.symm v,rfl⟩
    · rintro ⟨p,rfl⟩
      exact ⟨e p,congrArg (paired f) (e.symm_apply_apply p)⟩
  have rf : (fun i => i ∈ Set.range f) = (fun i => i ∈ L) :=
    funext (fun i => propext (hf i))
  have hp := embed_proof g f h
  rw [rg,rf] at hp
  refine ⟨_,hp,?_⟩
  intro j hj
  obtain ⟨i,rfl⟩ := (hf j).mpr hj
  refine ⟨i,_,he i,rfl,?_⟩
  rw [map_map, ← paired_center f i]
  have eq : e.toEmbedding.trans g = paired f := by
    apply Function.Embedding.ext
    intro p
    exact congrArg (paired f) (e.symm_apply_apply p)
  rw [eq]

theorem center_rows_proof (L : Finset X) (h : ExistsAt (2*L.card+1)) :
    ∃ D, Centered L D := by
  obtain ⟨k,D,d,hf⟩ := h
  have count := (empty_class (by omega) d hf).2.2
  let a : Fin k ≃ ↥L := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe]; omega)
  let f := a.toEmbedding.trans (Function.Embedding.subtype (· ∈ L))
  refine on_subset ((finite_iff_proof _).mpr ⟨d,hf⟩) (Fin.last _) L f ?_
  intro i
  constructor
  · rintro ⟨j,rfl⟩
    exact (a j).property
  · intro hi
    exact ⟨a.symm ⟨i,hi⟩,congrArg Subtype.val (a.apply_symm_apply ⟨i,hi⟩)⟩

end ParticleLoss.KirkmanGlue
