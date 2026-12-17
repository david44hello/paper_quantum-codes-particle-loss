/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.LocalTen.Model
public import ParticleLoss.Ten.Statements
public import ParticleLoss.Relabel.Statements
import Mathlib.Tactic

/-! # Embedding a centered resolution -/
@[expose] public section
noncomputable section

namespace ParticleLoss.LocalTen
open Finset ParticleLoss.Relabel
variable {V W I J : Type}

theorem push_once [Fintype V] (e : V ↪ W) (f : I ↪ J) {D : Table V I} {b t : ℕ}
    (h : Once D b t) : OnceIn (push e f D) (univ.map e) b t := by
  intro S hs hx
  obtain ⟨A,_,rfl⟩ := subset_map_iff.mp hx
  rw [card_map] at hs
  obtain ⟨⟨i,B⟩,⟨hi,hb,ha⟩,hu⟩ := h A hs
  refine ⟨(f i,B.map e),⟨⟨i,B,hi,rfl,rfl⟩,?_,map_subset_map.mpr ha⟩,?_⟩
  · exact (card_map _).trans hb
  · rintro ⟨j,C⟩ ⟨⟨k,E,hk,he,hc⟩,hn,hm⟩
    change f k = j at he
    change E.map e = C at hc
    subst j C
    rw [card_map] at hn
    have hh := hu (k,E) ⟨hk,hn,map_subset_map.mp hm⟩
    exact congrArg (fun a : I × Finset V => (f a.1,a.2.map e)) hh

/-- Restrict incidence to the image of point and label embeddings. -/
theorem restrict [Fintype V] (e : V ↪ W) (f : I ↪ J) (D : Table V I) (h : Resolves D) :
    Restricted (push e f D) (univ.map e) (fun j => j ∈ Set.range f) := by
  refine ⟨?_,?_,?_,push_once e f h.quads,push_once e f h.pairs⟩
  · rintro _ _ ⟨i,B,_,rfl,rfl⟩
    exact ⟨⟨i,rfl⟩,map_subset_map.mpr (subset_univ _)⟩
  · rintro _ _ ⟨i,B,hi,rfl,rfl⟩
    rw [card_map]
    exact h.size i B hi
  · rintro _ ⟨i,rfl⟩ y hy
    obtain ⟨x,_,rfl⟩ := mem_map.mp hy
    obtain ⟨B,⟨hi,hx⟩,hu⟩ := h.row i x
    refine ⟨B.map e,⟨⟨i,B,hi,rfl,rfl⟩,(mem_map' e).mpr hx⟩,?_⟩
    rintro _ ⟨⟨j,C,hj,he,rfl⟩,hc⟩
    have := f.injective he
    subst j
    exact congrArg (map e) (hu C ⟨hj,(mem_map' e).mp hc⟩)

/-- The first nine rows place each finite center in a pair with infinity. -/
theorem center_cell (i : Fin 9) :
    Ten.cell Ten.color (Fin.castAdd 12 i) (Fin.last 9) = {Fin.last 9, i.castSucc} := by
  revert i
  decide +kernel

open Function

/-- Each nine-set admits a copy with the center rows named by its points. -/
theorem sheet (L : Finset V) (hl : L.card = 9) :
    ∃ D, Sheet L D := by
  classical
  let a : Fin 9 ≃ ↥L := Fintype.equivOfCardEq (by simp [hl])
  let b : Fin 9 ↪ V := a.toEmbedding.trans (Embedding.subtype (· ∈ L))
  let e := b.optionMap
  let f := b.sumMap (Embedding.refl (Fin 12))
  let d := transport (finSuccEquivLast (n := 9))
    (finSumFinEquiv (m := 9) (n := 12)).symm (Ten.classes Ten.color)
  have hd : Resolves d := Relabel.rename _ _ _ ((Relabel.finite _).mpr Ten.resolution)
  have hr : Restricted (push e f d) (univ.map e) (fun j => j ∈ Set.range f) :=
    restrict e f d hd
  have rb (c : V) : (∃ i, b i = c) ↔ c ∈ L := by
    refine ⟨?_,fun hc => ⟨a.symm ⟨c,hc⟩,?_⟩⟩
    · rintro ⟨i,rfl⟩
      exact (a i).property
    · exact congrArg Subtype.val (a.apply_symm_apply ⟨c,hc⟩)
  have he : univ.map e = insertNone L := by
    ext x
    rw [mem_map]
    cases x with
    | none => exact iff_of_true ⟨none,mem_univ _,rfl⟩ none_mem_insertNone
    | some c =>
      rw [some_mem_insertNone,← rb]
      constructor
      · rintro ⟨_|i,_,hi⟩
        · cases hi
        · exact ⟨i,Option.some.inj hi⟩
      · rintro ⟨i,rfl⟩
        exact ⟨some i,mem_univ _,rfl⟩
  have hf : (fun j => j ∈ Set.range f) = present L := by
    funext j
    apply propext
    cases j with
    | inr r => exact iff_of_true ⟨.inr r,rfl⟩ trivial
    | inl c =>
      change (∃ i, f i = .inl c) ↔ c ∈ L
      rw [← rb]
      constructor
      · rintro ⟨i|r,hi⟩
        · exact ⟨i,Sum.inl.inj hi⟩
        · cases hi
      · rintro ⟨i,rfl⟩
        exact ⟨.inl i,rfl⟩
  rw [he,hf] at hr
  refine ⟨_,hr,?_⟩
  intro c hc
  obtain ⟨i,rfl⟩ := (rb c).mpr hc
  refine ⟨.inl i,{none,some i},?_,rfl,?_⟩
  · refine ⟨Fin.last 9,?_⟩
    simp [Equiv.finsetCongr_apply]
    exact (center_cell i).symm
  · rw [map_insert,map_singleton]
    change ({none,some (b i)} : Finset (Option V)) = _
    ext (_|x) <;> simp

/-- A pair using infinity fixes its center label even among all rows. -/
theorem infinity_pair {L : Finset V} {D : Table (Option V) (Label V)}
    (h : Sheet L D) (i : Label V) (c : V) (hp : D i (insertNone {c})) :
    i = .inl c := by
  have hs := (h.support i _ hp).2
  have hc := some_mem_insertNone.mp (hs (by simp : some c ∈ insertNone {c}))
  have hb : (insertNone {c}).card = 2 := by simp
  have eq := (h.pairs _ hb hs).unique
    (y₁ := (i,insertNone {c})) (y₂ := (.inl c,insertNone {c}))
    ⟨hp,hb,Subset.rfl⟩ ⟨h.center c hc,hb,Subset.rfl⟩
  exact congrArg Prod.fst eq

end ParticleLoss.LocalTen
