/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Directions.Spaces
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Directions
open Finset Families
variable {q b g : ℕ} {G : Type} [AddCommGroup G]

open scoped Classical in
def through (e : Fin q ≃ G) (H : Direction G b) (a : Fin q) : Finset (Fin q) :=
  univ.filter fun i => e i - e a ∈ H.val

theorem through_iff (e : Fin q ≃ G) (H : Direction G b) (a i : Fin q) :
    i ∈ through e H a ↔ e i - e a ∈ H.val := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ _))

theorem parallel_card {e : Fin q ≃ G} {H : Direction G b} {B : Finset (Fin q)}
    (hb : Parallel e H B) : B.card = b := by
  obtain ⟨x,hx⟩ := hb
  refine Eq.trans ?_ H.property.1
  exact card_equiv (e.trans (Equiv.subRight x)) hx

theorem centered {e : Fin q ≃ G} {H : Direction G b} {B : Finset (Fin q)}
    (hb : Parallel e H B) {a : Fin q} (ha : a ∈ B) : B = through e H a := by
  obtain ⟨x,hx⟩ := hb
  have ha' := (hx a).mp ha
  ext i
  rw [hx, through_iff]
  constructor
  · intro hi
    have h := H.property.2.2 _ hi _ ha'
    rwa [sub_sub_sub_cancel_right] at h
  · intro hi
    have hn := H.property.2.2 0 H.property.2.1 _ ha'
    have h := H.property.2.2 _ hi _ hn
    rwa [show e i - e a - (0 - (e a - x)) = e i - x by abel] at h

/-- A fixed set has one parent direction after moving an anchor to zero. -/
theorem unique_at (e : Fin q ≃ G) (h : UniqueDirection G b) (A : Finset (Fin q))
    (hc : A.card = b-1) (a : Fin q) (ha : a ∈ A) :
    ∃! H : Direction G b, A ⊆ through e H a := by
  classical
  let f := (e.trans (Equiv.subRight (e a))).toEmbedding
  let R := (A.erase a).map f
  have size : R.card = b-2 := by
    unfold R
    rw [card_map, card_erase_of_mem ha,hc]
    omega
  have avoid : 0 ∉ R := by
    intro hzero
    obtain ⟨i,hi,he⟩ := mem_map.mp hzero
    have eq : e i - e a = 0 := he
    exact (mem_erase.mp hi).1 (e.injective (sub_eq_zero.mp eq))
  have test (H : Direction G b) : R ⊆ H.val ↔ A ⊆ through e H a := by
    constructor
    · intro hu i hi
      rw [through_iff]
      by_cases he : i = a
      · rw [he, sub_self]
        exact H.property.2.1
      · exact hu (mem_map.mpr ⟨i,mem_erase.mpr ⟨he,hi⟩,rfl⟩)
    · intro hu y hy
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hy
      exact (through_iff e H a i).mp (hu (mem_erase.mp hi).2)
  obtain ⟨H,hH,un⟩ := h R size avoid
  exact ⟨H,(test H).mp hH,fun L hL => un L ((test L).mpr hL)⟩

theorem translate_proof (e : Fin q ≃ G) (hb : 2 ≤ b) (h : UniqueDirection G b) :
    Resolution e b := by
  classical
  let _ : Fintype G := Fintype.ofEquiv _ e
  let m := Fintype.card (Direction G b)
  let labels : Fin m ≃ Direction G b := (Fintype.equivFin _).symm
  let D : Blocks q m := fun k => Parallel e (labels k)
  have point (k : Fin m) (a : Fin q) : D k (through e (labels k) a) :=
    ⟨e a, through_iff e (labels k) a⟩
  refine ⟨m,D,⟨fun _ _ hx => parallel_card hx,?_,?_⟩,?_,labels,fun _ _ => Iff.rfl⟩
  · intro k B C hB hC i hi hj
    exact (centered hB hi).trans (centered hC hj).symm
  · intro A hc
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < A.card)
    obtain ⟨H,hH,un⟩ := unique_at e h A hc a ha
    obtain ⟨k,rfl⟩ := labels.surjective H
    refine ⟨(k,through e (labels k) a),⟨point k a,parallel_card (point k a),hH⟩,?_⟩
    rintro ⟨l,B⟩ ⟨hB,_,sub⟩
    have he : B = through e (labels l) a := centered hB (sub ha)
    have hl : l = k := labels.injective (un (labels l) (sub.trans he.subset))
    subst l
    exact Prod.ext rfl he
  · intro k i
    refine ⟨_,point k i,?_⟩
    rw [through_iff, sub_self]
    exact (labels k).property.2.1

end ParticleLoss.Directions
