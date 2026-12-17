/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.MixedLift.Model
public import ParticleLoss.LineIndex.Statements
public import ParticleLoss.NineGeometry.Statements
public import ParticleLoss.PlaneCover.Statements
import Mathlib.Tactic

/-! # Transporting point and row labels -/
@[expose] public section
noncomputable section

namespace ParticleLoss.MixedLift
open Finset ParticleLoss.Starters
open ParticleLoss.NineGeometry ParticleLoss.LineGlue
open scoped ParticleLoss.Starters
variable {V : Type} [AddCommGroup V] [Module Nine V] [DecidableEq V]

/-- The choices of charts and twelve labels always exist. -/
theorem atlas (V : Type) [AddCommGroup V] [Module Nine V] [DecidableEq V] :
    Nonempty (Atlas V) := by
  choose f hf using (chart (V := V))
  exact ⟨f,hf,fun P => Classical.choice (LineIndex.twelve P.property)⟩

theorem name_inj (n : Names) (P Q : Parent) (r s : Fin 12)
    (he : (n P r).val = (n Q s).val) : (P,r) = (Q,s) := by
  have hP := (n P r).property
  rw [he] at hP
  have eq : P = Q := Subtype.ext (LineIndex.parent hP (n Q s).property)
  subst Q
  rw [(n P).injective (Subtype.ext he)]

theorem name_of (n : Names) {l A : Finset Plane} (h : PlaneRows.Mixed l A) :
    ∃ P : Parent, ∃ r, (n P r).val = l := by
  obtain ⟨t,s,hs,_,rfl,_⟩ := h
  let P : Parent := ⟨PlaneRows.line t s,t,s,hs,rfl⟩
  let a : LineIndex.Rows P.val := ⟨PlaneRows.small t s,t,s,hs,rfl,rfl⟩
  exact ⟨P,(n P).symm a,congrArg Subtype.val ((n P).apply_symm_apply a)⟩

/-- Reindexing does not change uniqueness of the mixed occurrence. -/
theorem local_unique (n : Names) (x y z : Plane) (h : PlaneCover.Off x y z) :
    ∃! a : (Parent × Fin 12) × Finset Plane,
      indexed n a.1.1 a.1.2 a.2 ∧ x ∈ a.2 ∧ y ∈ a.2 ∧ z ∈ a.2 := by
  obtain ⟨⟨l,A⟩,⟨hl,hx,hy,hz⟩,hu⟩ := PlaneCover.incidence h
  obtain ⟨P,r,he⟩ := name_of n hl
  refine ⟨((P,r),A),⟨?_,hx,hy,hz⟩,?_⟩
  · change PlaneRows.Mixed (n P r).val A
    rw [he]
    exact hl
  · rintro ⟨⟨Q,s⟩,B⟩ ⟨hb,ha,hb',hc⟩
    have eq := hu ((n Q s).val,B) ⟨hb,ha,hb',hc⟩
    obtain ⟨he',hB⟩ := Prod.mk.inj eq
    exact Prod.ext (name_inj n Q P s r (he'.trans he.symm)) hB

theorem local_valid (n : Names) (P : Parent) (r : Fin 12) (A : Finset Plane)
    (h : indexed n P r A) : A.card = 4 ∧ Disjoint A P.val := by
  obtain ⟨t,s,hs,he,hl⟩ := (n P r).property
  unfold indexed at h
  rw [hl] at h
  rw [he]
  exact PlaneRows.valid hs h

theorem local_partition (n : Names) (P : Parent) (r : Fin 12) (x : Plane)
    (hx : x ∉ P.val) : ∃! A, indexed n P r A ∧ x ∈ A := by
  obtain ⟨t,s,hs,he,hl⟩ := (n P r).property
  unfold indexed
  rw [hl]
  rw [he] at hx
  exact PlaneRows.covers hs hx

theorem in_flat (T : Atlas V) (U : Flat V) (A : Finset Plane) :
    A.map (T.f U) ⊆ U.val := by
  rw [← (T.ok U).1]
  exact map_subset_map.mpr (subset_univ _)

theorem coordinate (T : Atlas V) (U : Flat V) {x : V} (h : x ∈ U.val) :
    ∃ a, T.f U a = x := by
  rw [← (T.ok U).1] at h
  obtain ⟨a,_,ha⟩ := mem_map.mp h
  exact ⟨a,ha⟩

theorem line_image (T : Atlas V) (U : Flat V) (P : Parent) :
    IsLine (P.val.map (T.f U)) := by
  obtain ⟨t,s,hs,he⟩ := P.property
  refine ⟨T.f U t,T.f U (t+s),(T.f U).injective.ne ?_,?_⟩
  · intro h
    exact hs (add_left_cancel ((add_zero t).trans h)).symm
  · rw [← (T.ok U).2,add_sub_cancel_left,he]

/-- Every incident line has a unique parent in the fixed chart. -/
theorem preimage (T : Atlas V) (U : Flat V) (i : Line V) (h : i.val ⊆ U.val) :
    ∃! P : Parent, P.val.map (T.f U) = i.val := by
  obtain ⟨x,y,hn,he⟩ := i.property
  have hx : x ∈ i.val := he.symm ▸ left x y
  have hy : y ∈ i.val := he.symm ▸ right x y
  obtain ⟨a,ha⟩ := coordinate T U (h hx)
  obtain ⟨b,hb⟩ := coordinate T U (h hy)
  have ne : b ≠ a := by rintro rfl; exact hn (ha.symm.trans hb)
  let P : Parent := ⟨PlaneRows.line a (b-a),a,b-a,sub_ne_zero.mpr ne,rfl⟩
  have hp : P.val.map (T.f U) = i.val := by
    change (PlaneRows.line a (b-a)).map (T.f U) = _
    rw [(T.ok U).2,ha,hb,he]
  exact ⟨P,hp,fun Q hQ => Subtype.ext (map_injective _ (hQ.trans hp.symm))⟩

end ParticleLoss.MixedLift
