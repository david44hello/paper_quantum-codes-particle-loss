/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FourJoin.Model
public import ParticleLoss.Alignment.Statements
public import ParticleLoss.FrameTests.Statements
import Mathlib.Tactic

/-! # The four common classes and the other rows -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FourJoin
open Finset ParticleLoss.Relabel ParticleLoss.Alignment ParticleLoss.SlotCount
open ParticleLoss.StemGlue
variable {n : ℕ}

theorem belongs (i j : Fin 3) (x : Position n) :
    Sum.inr (j,x) ∈ piece (Position n) i ↔ i = j := by
  rw [piece,inr_mem_disjSum,mem_map]
  refine ⟨?_,?_⟩
  · rintro ⟨y,_,hy⟩
    exact (Prod.mk.inj (show (i,y) = (j,x) from hy)).1
  · rintro rfl
    exact ⟨x,mem_univ _,rfl⟩

theorem placed (i : Fin 3) : univ.map (place (n := n) i) = piece (Position n) i := by
  ext x
  rcases x with x | ⟨j,x⟩
  · exact iff_of_true (mem_map.mpr ⟨.inl x,mem_univ _,rfl⟩)
      (inl_mem_disjSum.mpr (mem_univ _))
  · rw [belongs,mem_map]
    refine ⟨?_,?_⟩
    · rintro ⟨z | y,_,he⟩
      · exact nomatch (show Sum.inl z = (Sum.inr (j,x) : Ground n) from he)
      · exact (Prod.mk.inj (Sum.inr.inj (show (Sum.inr (i,y) : Ground n) = _ from he))).1
    · rintro rfl
      exact ⟨.inr x,mem_univ _,rfl⟩

theorem same (i j : Fin 3) {C : Finset (Fin 4 ⊕ Position n)} (hc : C ⊆ firstFour _) :
    C.map (place i) = C.map (place j) := by
  have he (x) (hx : x ∈ C) : place i x = place j x := by
    obtain ⟨a,_,h⟩ := mem_map.mp (hc hx)
    rw [← h]
    rfl
  ext x
  simp only [mem_map]
  exact ⟨fun ⟨y,hy,h⟩ => ⟨y,hy,(he y hy).symm.trans h⟩,
    fun ⟨y,hy,h⟩ => ⟨y,hy,(he y hy).trans h⟩⟩

theorem common (D : Copy n) (H : Pattern n) (h : Prepared D) (a : Fin 4) (x : Ground n) :
    ∃! B, combine D H (.inl a) B ∧ x ∈ B := by
  have desc (B) : combine D H (.inl a) B ↔
      ∃ i C, D (.inl a) C ∧ C.map (place i) = B := by
    simp [combine,Sum.exists,row]
  simp_rw [desc]
  rcases x with x | ⟨i,x⟩
  · obtain ⟨B,hb,hx,hs⟩ := h.2 (.inl a) (mem_map.mpr ⟨a,mem_univ _,rfl⟩)
      (.inl x) (mem_map.mpr ⟨x,mem_univ _,rfl⟩)
    refine ⟨B.map (place 0),⟨⟨0,B,hb,rfl⟩,(mem_map' (place 0)).mpr hx⟩,?_⟩
    rintro _ ⟨⟨j,C,hc,rfl⟩,hy⟩
    have hh : Sum.inl x ∈ C := (mem_map' (place j)).mp hy
    have he := (h.1.row _ _).unique ⟨hc,hh⟩ ⟨hb,hx⟩
    subst C
    exact same _ _ hs
  · obtain ⟨B,⟨hb,hx⟩,hu⟩ := h.1.row (.inl a) (.inr x)
    refine ⟨B.map (place i),⟨⟨i,B,hb,rfl⟩,(mem_map' (place i)).mpr hx⟩,?_⟩
    rintro _ ⟨⟨j,C,hc,rfl⟩,hy⟩
    have hs : C.map (place j) ⊆ piece (Position n) j := by
      rw [← placed]
      exact map_subset_map.mpr (subset_univ _)
    obtain rfl := (belongs _ _ _).mp (hs hy)
    exact congrArg (map (place _)) (hu C ⟨hc,(mem_map' (place _)).mp hy⟩)

theorem overlap (D : Copy n) (H : Pattern n) (h : Prepared D)
    (hh : CoversAll H active external) (i : Fin 3) (k : Partial n) (x : Ground n) :
    ∃! B, combine D H (.inr (.inl (i,k))) B ∧ x ∈ B := by
  have desc (B) : combine D H (.inr (.inl (i,k))) B ↔
      (∃ C, D (.inr k) C ∧ C.map (place i) = B) ∨ H (.inl (i,k)) B := by
    constructor
    · rintro (⟨j,a | r,C,hc,he,hb⟩ | ⟨a,ha,he⟩)
      · contradiction
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj he))
        exact .inl ⟨_,hc,hb⟩
      · obtain rfl := Sum.inr.inj he
        exact .inr ha
    · rintro (⟨C,hc,hb⟩ | hb)
      · exact .inl ⟨i,.inr k,C,hc,rfl,hb⟩
      · exact .inr ⟨_,hb,rfl⟩
  simp_rw [desc]
  have act : active (.inl (i,k)) = (piece (Position n) i)ᶜ := rfl
  have avoid (B) (hb : H (.inl (i,k)) B) (hx : x ∈ B) : x ∉ piece (Position n) i := by
    exact mem_compl.mp (show x ∈ (piece (Position n) i)ᶜ from hh.support _ _ hb hx)
  by_cases hx : x ∈ piece (Position n) i
  · rw [← placed] at hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    obtain ⟨B,⟨hb,hy⟩,hu⟩ := h.1.row (.inr k) y
    refine ⟨B.map (place i),⟨.inl ⟨B,hb,rfl⟩,(mem_map' _).mpr hy⟩,?_⟩
    rintro _ ⟨⟨C,hc,rfl⟩ | hc,hx⟩
    · exact congrArg (map (place i)) (hu C ⟨hc,(mem_map' _).mp hx⟩)
    · exact (avoid _ hc hx (by rw [← placed]; exact mem_map.mpr ⟨y,mem_univ _,rfl⟩)).elim
  · obtain ⟨B,⟨hb,hy⟩,hu⟩ := hh.row (.inl (i,k)) x (by rw [act]; exact mem_compl.mpr hx)
    refine ⟨B,⟨.inr hb,hy⟩,?_⟩
    rintro C ⟨⟨E,_,rfl⟩ | hc,hy⟩
    · rw [← placed] at hx
      exact (hx ((map_subset_map.mpr (subset_univ E)) hy)).elim
    · exact hu _ ⟨hc,hy⟩

/-- Gluing each shared row once keeps the partition property. -/
theorem partition {n : ℕ} (D : Copy n) (H : Pattern n)
    (h : Prepared D) (hh : CoversAll H active external)
    (a : Fin 4 ⊕ Index n) (x : Ground n) :
    ∃! B, combine D H a B ∧ x ∈ B := by
  rcases a with k | (⟨i,k⟩ | t)
  · exact common D H h k x
  · exact overlap D H h hh i k x
  · have hx : x ∈ active (.inr t) := mem_compl.mpr (notMem_empty _)
    simpa [combine,Sum.exists,row] using hh.row (.inr t) x hx

end ParticleLoss.FourJoin
