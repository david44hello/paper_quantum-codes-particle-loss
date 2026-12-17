/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.StemGlue.Model
public import ParticleLoss.LocalTen.Statements
import Mathlib.Tactic

/-! # Making and joining the centered copies -/
@[expose] public section
noncomputable section

namespace ParticleLoss.StemGlue
open Finset ParticleLoss.Relabel ParticleLoss.LocalTen ParticleLoss.FourDesigns
variable {V I R J : Type} {v : ℕ}

open Function

/-- Center any augmented resolution at a specified pair in any copy. -/
theorem copy_centered [Fintype R] (S X : Finset V) (hS : S.card = 2) (hi : S ⊆ X)
    (hx : X.card = v) (hr : 6*(Fintype.card R+2) = (v+1)*(v+2)) (ha : Aug v) :
    ∃ D : Table V (Option R), Centered S X D := by
  classical
  have hv : 2 ≤ v := by simpa [hS,hx] using card_le_card hi
  obtain ⟨k,D,hd⟩ := ha
  have hk := (Families.quartic_code hv hd).2
  let a : Fin v ≃ ↥X := Fintype.equivOfCardEq (by simp [hx])
  let e : Fin v ↪ V := a.toEmbedding.trans (Embedding.subtype (· ∈ X))
  have he : univ.map e = X := by
    ext x
    rw [mem_map]
    refine ⟨?_,fun h => ⟨a.symm ⟨x,h⟩,mem_univ _,?_⟩⟩
    · rintro ⟨i,_,rfl⟩
      exact (a i).property
    · exact congrArg Subtype.val (a.apply_symm_apply ⟨x,h⟩)
  obtain ⟨A,_,heA⟩ := subset_map_iff.mp (show S ⊆ univ.map e by rw [he]; exact hi)
  have hA : A.card = 2 := by rwa [heA,card_map] at hS
  obtain ⟨⟨i,B⟩,hb,hc,hsub⟩ := (hd.pairs A hA).exists
  have eq : A = B := eq_of_subset_of_card_le hsub (le_of_eq (hc.trans hA.symm))
  subst B
  let b : Fin k ≃ Option R := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_option]
    omega)
  let f := b.trans (Equiv.swap (b i) none)
  have hf : f i = none := Equiv.swap_apply_left _ _
  have hh := LocalTen.restrict e f.toEmbedding D ((Relabel.finite D).mpr hd)
  have hg : (fun j => j ∈ Set.range f.toEmbedding) = (fun _ => True) :=
    funext fun j => propext (iff_true_intro (f.surjective j))
  rw [he,hg] at hh
  exact ⟨_,hh,⟨i,A,hb,hf,heA.symm⟩⟩

/-- Center rows unite and partial rows fill their individual holes. -/
theorem partition [Nonempty I] {S : Finset V} {L : I → Finset V} {D : Pieces V I R} {H : Frame V I R J}
    (hs : Shared S L) (hd : ∀ i, Centered S (L i) (D i)) (hh : Complete L H)
    (a : Option (Rows I R J)) (x : V) : ∃! B, join D H a B ∧ x ∈ B := by
  rcases a with _ | (⟨i,r⟩ | j)
  · by_cases hx : x ∈ S
    · obtain ⟨i⟩ := ‹Nonempty I›
      refine ⟨S,⟨⟨i,(hd i).center⟩,hx⟩,?_⟩
      rintro B ⟨⟨j,hj⟩,hxB⟩
      exact ((hd j).row none trivial x (hs.common j hx)).unique ⟨hj,hxB⟩ ⟨(hd j).center,hx⟩
    · obtain ⟨i,hi,hu⟩ := hs.unique x hx
      obtain ⟨B,⟨hb,hxB⟩,uniq⟩ := (hd i).row none trivial x hi
      refine ⟨B,⟨⟨i,hb⟩,hxB⟩,?_⟩
      rintro C ⟨⟨j,hj⟩,hxC⟩
      have he := hu j (((hd j).support _ _ hj).2 hxC)
      subst j
      exact uniq C ⟨hj,hxC⟩
  · by_cases hx : x ∈ L i
    · obtain ⟨B,⟨hb,hxB⟩,hu⟩ := (hd i).row (some r) trivial x hx
      refine ⟨B,⟨.inl hb,hxB⟩,?_⟩
      rintro C ⟨hc|hc,hxC⟩
      · exact hu C ⟨hc,hxC⟩
      · exact (disjoint_left.mp (hh.support _ _ hc) hxC hx).elim
    · obtain ⟨B,⟨hb,hxB⟩,hu⟩ := hh.row (.inl (i,r)) x hx
      refine ⟨B,⟨.inr hb,hxB⟩,?_⟩
      rintro C ⟨hc|hc,hxC⟩
      · exact (hx (((hd i).support _ _ hc).2 hxC)).elim
      · exact hu C ⟨hc,hxC⟩
  · exact hh.row (.inr j) x (notMem_empty _)

end ParticleLoss.StemGlue
