/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.MixedLift.Labels
import Mathlib.Tactic

/-! # Incidence of mixed blocks in the ambient space -/
@[expose] public section
noncomputable section

namespace ParticleLoss.MixedLift
open Finset ParticleLoss.Starters
open ParticleLoss.NineGeometry ParticleLoss.LineGlue
open scoped ParticleLoss.Starters
variable {V : Type} [AddCommGroup V] [Module Nine V] [DecidableEq V]

/-- A mixed row consists of four-sets outside its line. -/
theorem valid (T : Atlas V) (i : Extra (Line V)) (B : Finset V) (h : patch T i B) :
    B.card = 4 ∧ Disjoint B i.1.val := by
  obtain ⟨U,P,A,he,ha,rfl⟩ := h
  rw [card_map,← he,disjoint_map]
  exact local_valid _ _ _ _ ha

/-- A point outside the line is covered once in the prescribed row. -/
theorem partition (T : Atlas V) (i : Extra (Line V)) (x : V) (h : x ∉ i.1.val) :
    ∃! B, patch T i B ∧ x ∈ B := by
  obtain ⟨U,⟨hi,hx⟩,hu⟩ := external i.1 x h
  obtain ⟨P,hp,huniq⟩ := preimage T U i.1 hi
  obtain ⟨a,rfl⟩ := coordinate T U hx
  have ha : a ∉ P.val := by rw [← hp,mem_map'] at h; exact h
  obtain ⟨A,⟨hA,hxa⟩,hlocal⟩ := local_partition T.names P i.2 a ha
  refine ⟨A.map (T.f U),⟨⟨U,P,A,hp,hA,rfl⟩,(mem_map' _).mpr hxa⟩,?_⟩
  rintro _ ⟨⟨W,Q,B,hq,hB,rfl⟩,hb⟩
  have hW := hu W ⟨by rw [← hq]; exact in_flat T W Q.val, in_flat T W B hb⟩
  subst W
  have hQ := huniq Q hq
  subst Q
  exact congrArg (map (T.f U)) (hlocal B ⟨hB,(mem_map' _).mp hb⟩)

/-- Every triple in an ambient mixed block is noncollinear. -/
theorem excludes (T : Atlas V) (i : Extra (Line V)) (B : Finset V) (h : patch T i B)
    (x y z : V) (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : z ∉ through x y := by
  obtain ⟨U,P,A,_,ha,rfl⟩ := h
  obtain ⟨a,hxa,rfl⟩ := mem_map.mp hx
  obtain ⟨b,hyb,rfl⟩ := mem_map.mp hy
  obtain ⟨c,hzc,rfl⟩ := mem_map.mp hz
  have ho := PlaneCover.excludes (x := a) (y := b) (z := c)
    (a := ((T.names P i.2).val,A)) ⟨ha,hxa,hyb,hzc⟩
    (mt (congrArg (T.f U)) hxy) (mt (congrArg (T.f U)) hxz) (mt (congrArg (T.f U)) hyz)
  rw [← (T.ok U).2,mem_map']
  exact ho.2

/-- The mixed incidence is unique in the entire vector space. -/
theorem incidence (T : Atlas V) (x y z : V) (hne : x ≠ y) (hz : z ∉ through x y) :
    ∃! a : Extra (Line V) × Finset V,
      patch T a.1 a.2 ∧ x ∈ a.2 ∧ y ∈ a.2 ∧ z ∈ a.2 := by
  obtain ⟨U,⟨hx,hy,hu⟩,uniq⟩ := plane x y z hne hz
  obtain ⟨a,rfl⟩ := coordinate T U hx
  obtain ⟨b,rfl⟩ := coordinate T U hy
  obtain ⟨c,rfl⟩ := coordinate T U hu
  rw [← (T.ok U).2,mem_map'] at hz
  have ho : PlaneCover.Off a b c := ⟨mt (congrArg (T.f U)) hne,hz⟩
  obtain ⟨⟨⟨P,r⟩,A⟩,⟨ha,haa,hba,hca⟩,hl⟩ := local_unique T.names a b c ho
  let i : Line V := ⟨P.val.map (T.f U),line_image T U P⟩
  refine ⟨((i,r),A.map (T.f U)),⟨⟨U,P,A,rfl,ha,rfl⟩,(mem_map' _).mpr haa,
    (mem_map' _).mpr hba,(mem_map' _).mpr hca⟩,?_⟩
  rintro ⟨⟨j,s⟩,B⟩ ⟨hp,hxB,hyB,hzB⟩
  change patch T (j,s) B at hp
  obtain ⟨W,Q,C,hq,hC,rfl⟩ := hp
  have inc := in_flat T W C
  have ew := uniq W ⟨inc hxB,inc hyB,inc hzB⟩
  subst W
  have eq := hl ((Q,s),C) ⟨hC,(mem_map' _).mp hxB,(mem_map' _).mp hyB,(mem_map' _).mp hzB⟩
  obtain ⟨hp',hC'⟩ := Prod.mk.inj eq
  obtain ⟨hQ,hs⟩ := Prod.mk.inj hp'
  subst Q s C
  have ej : j = i := Subtype.ext hq.symm
  subst j
  rfl

end ParticleLoss.MixedLift
