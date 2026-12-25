/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.OneThirtyThree.Coordinates
public import ParticleLoss.SixGroups.Statements
import Mathlib.Tactic

/-! # Pair incidence and filling the five groups -/
@[expose] public section
noncomputable section

namespace ParticleLoss.OneThirtyThree
open Finset GroupDesign Hanani HananiGlue
theorem ordinary (l : Label) (i x : Fin 4) (y : Fin 3) :
    Sum.inl (i,x,y) ∈ cells l ↔
      i ≠ l.1.1 ∧ binary l.1 i = x ∧ ternary l.1.1 l.2 i = y := by
  simp [cells,entry]

theorem special (l : Label) (f : Special) :
    Sum.inr f ∈ cells l ↔ f = (l.1.2.1,l.2) := by
  simp [cells,entry]

theorem two_ordinary (i j x z : Fin 4) (y w : Fin 3) (hne : i ≠ j) :
    ∃! l : Label, Sum.inl (i,x,y) ∈ cells l ∧ Sum.inl (j,z,w) ∈ cells l := by
  obtain ⟨b,⟨hi,hj,hx,hz⟩,hb⟩ := binary_pair_proof i j x z hne
  obtain ⟨p,⟨hy,hw⟩,hp⟩ := ternary_pair_proof i j b.1 y w hne
  simp only [ordinary]
  refine ⟨(b,p),⟨⟨hi,hx,hy⟩,hj,hz,hw⟩,?_⟩
  rintro ⟨c,q⟩ ⟨⟨hi',hx',hy'⟩,hj',hz',hw'⟩
  have e := hb c ⟨hi',hj',hx',hz'⟩
  subst c
  exact Prod.ext rfl (hp q ⟨hy',hw'⟩)

theorem with_special (f : Special) (i x : Fin 4) (y : Fin 3) :
    ∃! l : Label, Sum.inl (i,x,y) ∈ cells l ∧ Sum.inr f ∈ cells l := by
  obtain ⟨⟨k,t⟩,ha,hu⟩ := mixed_proof f i x y
  simp only [ordinary,special]
  refine ⟨((k,f.1,t),f.2),⟨ha,rfl⟩,?_⟩
  rintro ⟨⟨j,h,u⟩,q⟩ ⟨hb,he⟩
  change f = (h,q) at he
  subst f
  have e : (j,u) = (k,t) := hu (j,u) hb
  cases e
  rfl

theorem separates (l : Label) (a b : Site)
    (ha : a ∈ cells l) (hb : b ∈ cells l) (e : index a = index b) : a = b := by
  rcases a with ⟨i,x,y⟩ | f <;> rcases b with ⟨j,z,w⟩ | g <;> simp [index] at e
  · subst j
    obtain ⟨_,rfl,rfl⟩ := (ordinary _ _ _ _).mp ha
    obtain ⟨_,rfl,rfl⟩ := (ordinary _ _ _ _).mp hb
    rfl
  · exact congrArg Sum.inr (((special _ _).mp ha).trans ((special _ _).mp hb).symm)

theorem incidence_proof : Design index cells ∧ ∀ l, (cells l).card = 4 := by
  refine ⟨⟨separates,?_⟩,?_⟩
  · rintro (⟨i,x,y⟩ | f) (⟨j,z,w⟩ | g) h <;> simp [index] at h
    · exact two_ordinary i j x z y w h
    · exact with_special g i x y
    · simp_rw [and_comm]
      exact with_special f j z w
  · intro l
    have hi : Function.Injective (entry l) := by
      intro i j e
      exact Option.some.inj (congrArg index e)
    have hn : Sum.inr (l.1.2.1,l.2) ∉ (univ.erase l.1.1).image (entry l) := by
      simp [entry]
    rw [cells,card_insert_of_notMem hn,card_image_of_injective _ hi,
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

theorem system_proof : H 22 := by
  obtain ⟨hc,hs,ho⟩ := counts_proof
  have hf : Four index := ⟨Label,cells,incidence_proof⟩
  have h := HananiGlue.fill hf (fun a => by
    cases a with
    | none => rw [hs]; exact HananiTables.systems 6 (by decide)
    | some i => rw [ho]; exact HananiTables.systems 4 (by decide))
  rw [hc] at h
  exact h

theorem reduction_proof : ExistenceInput ↔ H 8 := by
  rw [SixGroups.reduction]
  simp [SixGroups.remaining,system_proof]

end ParticleLoss.OneThirtyThree
