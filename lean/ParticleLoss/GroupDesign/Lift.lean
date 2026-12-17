/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.GroupDesign.Model
import Mathlib.Tactic

/-! # Tripling each point of a group-divisible design -/

@[expose] public section
noncomputable section

namespace ParticleLoss.GroupDesign
open Finset Kirkman KirkmanGlue
variable {X Y G I : Type}

theorem tile_congr_proof (e : X ≃ Y) (h : Tile X) : Tile Y := by
  obtain ⟨J,C,hc,sz⟩ := h
  let f := Equiv.prodCongr e (Equiv.refl (Fin 3))
  refine ⟨J,fun i => (C i).map f.toEmbedding,⟨?_,?_⟩,fun i => (card_map _).trans (sz i)⟩
  · intro i a b ha hb he
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
    exact congrArg f (hc.separate i x y hx hy (e.injective he))
  · intro a b ne
    obtain ⟨x,rfl⟩ := f.surjective a
    obtain ⟨y,rfl⟩ := f.surjective b
    have hxy : x.1 ≠ y.1 := fun eq => ne (congrArg e eq)
    obtain ⟨i,⟨hx,hy⟩,hu⟩ := hc.cross x y hxy
    refine ⟨i,⟨(mem_map' f.toEmbedding).mpr hx,(mem_map' f.toEmbedding).mpr hy⟩,?_⟩
    exact fun j hj => hu j ⟨(mem_map' f.toEmbedding).mp hj.1,(mem_map' f.toEmbedding).mp hj.2⟩

abbrev Triple (X : Type) := X × Fin 3

def project (S : Finset X) : Triple ↥S ↪ Triple X :=
  (Function.Embedding.subtype (· ∈ S)).prodMap (Function.Embedding.refl _)

theorem supported {S : Finset X} {A : Finset (Triple ↥S)}
    {x : Triple X} (hx : x ∈ A.map (project S)) : x.1 ∈ S := by
  obtain ⟨p,_,rfl⟩ := mem_map.mp hx
  exact p.1.property

def restrictPoint {S : Finset X} (p : Triple X) (h : p.1 ∈ S) : Triple ↥S :=
  (⟨p.1,h⟩,p.2)

theorem local_iff {S : Finset X} (p : Triple X) (h : p.1 ∈ S) (A : Finset (Triple ↥S)) :
    p ∈ A.map (project S) ↔ restrictPoint p h ∈ A :=
  mem_map' (project S) (a := restrictPoint p h) (s := A)

variable {g : X → G} {B : I → Finset X}
variable {J : I → Type} {C : ∀ i, J i → Finset (Triple ↥(B i))}

def enlarged (B : I → Finset X) (C : ∀ i, J i → Finset (Triple ↥(B i))) :
    (Σ i, J i) → Finset (Triple X) :=
  fun t => (C t.1 t.2).map (project (B t.1))

theorem lifted (h : Design g B) (hc : ∀ i, Design Prod.fst (C i)) :
    Design (fun p : Triple X => g p.1) (enlarged B C) := by
  constructor
  · rintro ⟨i,j⟩ x y hx hy he
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    have eq := h.separate i _ _ a.1.property b.1.property he
    exact congrArg (project _) ((hc i).separate j a b ha hb (Subtype.ext eq))
  · intro x y ne
    obtain ⟨i,⟨hx,hy⟩,ui⟩ := h.cross _ _ ne
    have diff : (restrictPoint x hx).1 ≠ (restrictPoint y hy).1 :=
      fun eq => ne (congrArg g (congrArg Subtype.val eq))
    obtain ⟨j,⟨ha,hb⟩,uj⟩ := (hc i).cross _ _ diff
    refine ⟨⟨i,j⟩,⟨(local_iff x hx _).mpr ha,(local_iff y hy _).mpr hb⟩,?_⟩
    rintro ⟨l,r⟩ ⟨hl,hr⟩
    have eq : l = i := ui l ⟨supported hl,supported hr⟩
    subst l
    have er : r = j := uj r ⟨(local_iff x hx _).mp hl,(local_iff y hy _).mp hr⟩
    rw [er]

theorem inflate_proof (h : Design g B)
    (small : ∀ i, Tile ↥(B i)) : Four (fun p : X × Fin 3 => g p.1) := by
  unfold Tile Four at small
  choose J C hc using small
  refine ⟨_,enlarged B C,lifted h (fun i => (hc i).1),?_⟩
  rintro ⟨i,j⟩
  exact (card_map _).trans ((hc i).2 j)

end ParticleLoss.GroupDesign
