/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Replacement.Model
public import ParticleLoss.Subsystem.Statements
public import ParticleLoss.LocalTen.Statements
import Mathlib.Tactic

/-! # Substitution on a common point set and label set -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Replacement
open Finset ParticleLoss.Relabel ParticleLoss.Families ParticleLoss.LocalTen
open ParticleLoss.Subsystem
variable {V W I J : Type}

/-- Injective point and row embeddings compose. -/
theorem compose {U V W H I J : Type} {A : Table U H} {B : Table V I} {C : Table W J}
    (hab : Within A B) (hbc : Within B C) : Within A C := by
  obtain ⟨a,b,hab⟩ := hab
  obtain ⟨e,f,hbc⟩ := hbc
  refine ⟨a.trans e,b.trans f,fun i S h => ?_⟩
  rw [← map_map]
  exact hbc _ _ (hab i S h)

/-- For one fixed target, remove the old occurrence if and only if
the new table supplies one. -/
theorem substitute {X : Type} (D C A P : X → Prop) (inner : Prop)
    (h : ∃! x, D x ∧ P x) (hi : ∀ x, C x → D x)
    (hc : inner → ∃! x, C x ∧ P x) (ha : inner → ∃! x, A x ∧ P x)
    (sc : ∀ x, C x → P x → inner) (sa : ∀ x, A x → P x → inner) :
    ∃! x, ((D x ∧ ¬ C x) ∨ A x) ∧ P x := by
  by_cases hx : inner
  · obtain ⟨x,⟨ax,px⟩,ux⟩ := ha hx
    obtain ⟨y,cy,py⟩ := (hc hx).exists
    refine ⟨x,⟨.inr ax,px⟩,?_⟩
    rintro z ⟨⟨dz,nz⟩|az,pz⟩
    · have he : y = z := h.unique ⟨hi _ cy,py⟩ ⟨dz,pz⟩
      exact (nz (he ▸ cy)).elim
    · exact ux _ ⟨az,pz⟩
  · obtain ⟨x,⟨dx,px⟩,ux⟩ := h
    refine ⟨x,⟨.inl ⟨dx,fun cx => hx (sc x cx px)⟩,px⟩,?_⟩
    rintro z ⟨⟨dz,_⟩ | az,pz⟩
    · exact ux _ ⟨dz,pz⟩
    · exact (hx (sa z az pz)).elim

/-- Replacement preserves the big resolution and embeds the new small one. -/
theorem replace {V W I J : Type} [Fintype V]
    (e : V ↪ W) (f : I ↪ J) (C A : Table V I) (D : Table W J)
    (hc : Resolves C) (ha : Resolves A) (hd : Resolves D)
    (hi : ∀ i B, C i B → D (f i) (B.map e)) :
    Resolves (swapIn e f C A D) ∧ Within A (swapIn e f C A D) := by
  let X := univ.map e
  let Y := fun j => j ∈ Set.range f
  have rC := LocalTen.restrict e f C hc
  have rA := LocalTen.restrict e f A ha
  have inc (j B) (h : push e f C j B) : D j B := by
    obtain ⟨i,E,he,rfl,rfl⟩ := h
    exact hi i E he
  have occ (b t : ℕ) (h : Once D b t) (old : OnceIn (push e f C) X b t)
      (new : OnceIn (push e f A) X b t) : Once (swapIn e f C A D) b t := by
    intro S hs
    exact substitute (fun p : J × Finset W => D p.1 p.2)
      (fun p => push e f C p.1 p.2) (fun p => push e f A p.1 p.2)
      (fun p => p.2.card = b ∧ S ⊆ p.2) (S ⊆ X) (h S hs)
      (fun p => inc _ _) (old S hs) (new S hs)
      (fun p h hp => hp.2.trans (rC.support _ _ h).2)
      (fun p h hp => hp.2.trans (rA.support _ _ h).2)
  refine ⟨⟨?_,?_,occ 4 3 hd.quads rC.quads rA.quads,
    occ 2 2 hd.pairs rC.pairs rA.pairs⟩,e,f,fun i B h => .inr ⟨i,B,h,rfl,rfl⟩⟩
  · rintro j B (⟨h,_⟩|h)
    · exact hd.size _ _ h
    · exact rA.size _ _ h
  · intro j x
    exact substitute (D j) (push e f C j) (push e f A j) (fun B => x ∈ B)
      (Y j ∧ x ∈ X) (hd.row j x) (inc j)
      (fun h => rC.row j h.1 x h.2) (fun h => rA.row j h.1 x h.2)
      (fun B h hx => ⟨(rC.support _ _ h).1,(rC.support _ _ h).2 hx⟩)
      (fun B h hx => ⟨(rA.support _ _ h).1,(rA.support _ _ h).2 hx⟩)

/-- If one resolution of order s embeds at v, then any specified resolution
of order s embeds in some resolution of order v. -/
theorem arbitrary_copy {s v k : ℕ} (hs : 2 ≤ s) (h : Extension s v)
    (A : Blocks s k) (ha : Augmented A) :
    ∃ m, ∃ D : Blocks v m, Augmented D ∧ Within A D := by
  obtain ⟨l,m,C,D,hc,hd,e,f,hi⟩ := h
  have eq : l = k := by
    have hl := (quartic_code hs hc).2
    have hk := (quartic_code hs ha).2
    omega
  subst l
  obtain ⟨hD,hA⟩ := Replacement.replace e f C A D ((Relabel.finite _).mpr hc)
    ((Relabel.finite _).mpr ha) ((Relabel.finite _).mpr hd) hi
  exact ⟨m,_,(Relabel.finite _).mp hD,hA⟩

/-- The two middle resolutions can be different witnesses. -/
theorem transitive {s v w : ℕ} (hv : 2 ≤ v)
    (hsv : Extension s v) (hvw : Extension v w) : Extension s w := by
  obtain ⟨k,l,C,A,hc,ha,hca⟩ := hsv
  obtain ⟨m,D,hd,had⟩ := arbitrary_copy hv hvw A ha
  exact ⟨k,m,C,D,hc,hd,compose hca had⟩

end ParticleLoss.Replacement
