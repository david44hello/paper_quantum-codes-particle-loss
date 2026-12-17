/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FrameTests.Model
public import ParticleLoss.FrameCount.Statements
import Mathlib.Tactic

/-! # Counting row positions and classifying crossing triples -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FrameTests
open Finset ParticleLoss.Tripling ParticleLoss.FrameCount ParticleLoss.SlotCount
variable {V I : Type} {n : ℕ}

/-- Coverage and the intended row capacity force all cells to reach their sizes. -/
theorem arrange [Fintype I] (X : Finset V) (A : I → Finset V) (b : I → ℕ)
    (hs : ∀ i, b i = 4 ∨ b i = 2) (hb : ∀ i, (A i).card ≤ b i)
    (hc : (∑ i, b i) = X.card) (hx : ∀ x ∈ X, ∃ i, x ∈ A i) :
    Partitions X (listed A) := by
  classical
  choose j hj using fun x : ↥X => hx x.val x.property
  let f : ↥X → Slot A := fun x => ⟨j x,x.val,hj x⟩
  let val : Slot A → V := fun p => p.2.val
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (congrArg val e)
  have le := Fintype.card_le_of_injective f inj
  have lim : Fintype.card (Slot A) = ∑ i, (A i).card := by
    rw [Fintype.card_sigma]; simp
  have ub : Fintype.card (Slot A) ≤ Fintype.card ↥X := by
    rw [lim,Fintype.card_coe,← hc]
    exact sum_le_sum (fun i _ => hb i)
  have surj := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,le_antisymm le ub⟩).surjective
  have hits (i : I) (x : V) (hi : x ∈ A i) : ∃ y : ↥X, y.val = x ∧ j y = i := by
    obtain ⟨y,hy⟩ := surj ⟨i,x,hi⟩
    exact ⟨y,congrArg val hy,congrArg Sigma.fst hy⟩
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    have eq : (A i).card = b i := by
      by_contra hn
      have small := sum_lt_sum (s := univ) (f := fun i => (A i).card) (g := b)
        (fun k _ => hb k) ⟨i,mem_univ _,lt_of_le_of_ne (hb i) hn⟩
      rw [lim,Fintype.card_coe,← hc] at le
      exact (not_lt_of_ge le small).elim
    rw [eq]
    exact hs i
  · rintro _ ⟨i,rfl⟩ x hi
    obtain ⟨y,rfl,_⟩ := hits i x hi
    exact y.property
  · intro x hx
    let y : ↥X := ⟨x,hx⟩
    refine ⟨A (j y),⟨⟨_,rfl⟩,hj y⟩,?_⟩
    rintro _ ⟨⟨i,rfl⟩,hi⟩
    obtain ⟨z,hz,he⟩ := hits i x hi
    have heq : z = y := Subtype.ext hz
    rw [← he,heq]

/-- A set not confined to a single piece meets two distinct groups. -/
theorem two_groups {n : ℕ} (A : Finset (Ground n)) (he : external A) :
    ∃ i j : Fin 3, i ≠ j ∧ ∃ x y, pt i x ∈ A ∧ pt j y ∈ A := by
  have other (i : Fin 3) : ∃ j : Fin 3, j ≠ i ∧ ∃ x, pt j x ∈ A := by
    have ht : ¬ A ⊆ piece (Position n) i := fun h => he ⟨i,h⟩
    obtain ⟨a,ha,hout⟩ := not_subset.mp ht
    rcases a with a | ⟨j,x⟩
    · exact (hout (inl_mem_disjSum.mpr (mem_univ _))).elim
    · exact ⟨j,fun e => hout ((belongs _ _ _).mpr e.symm),x,ha⟩
  obtain ⟨i,_,x,hx⟩ := other 0
  obtain ⟨j,hj,y,hy⟩ := other i
  exact ⟨i,j,hj.symm,x,y,hx,hy⟩

theorem distinct {i j : Fin 3} (hne : i ≠ j) (x y : Position n) :
    pt i x ≠ pt j y := fun e => hne (Prod.mk.inj (Sum.inr.inj e)).1

/-- A crossing pair must be one of the prescribed cross pairs. -/
theorem pairs {n : ℕ} (H : Pattern n) (h : Tests H) : Covers H external 2 2 := by
  intro A ha he
  obtain ⟨i,j,hne,x,y,hx,hy⟩ := two_groups A he
  obtain ⟨k,hk⟩ := h.pairs _ _ hne x y
  have hc := card_pair_eq_two_iff.mpr (distinct hne x y)
  have eq : {pt i x,pt j y} = A := eq_of_subset_of_card_le
    (insert_subset hx (singleton_subset_iff.mpr hy)) (le_of_eq (ha.trans hc.symm))
  exact ⟨k,_,hk,hc,eq.symm.subset⟩

theorem third (H : Pattern n) (h : Tests H) {i j : Fin 3} (hne : i ≠ j)
    (x y : Position n) (z : Ground n) (hz : z ∉ ({pt i x,pt j y} : Finset (Ground n))) :
    meets H (pt i x) (pt j y) z := by
  rcases z with a | ⟨l,w⟩
  · exact h.stems _ _ hne _ _ _
  by_cases hi : l = i
  · subst l
    have nx : x ≠ w := by rintro rfl; exact hz (mem_insert_self _ _)
    obtain ⟨k,B,hb,hx,hw,hy⟩ := h.double i j hne x w y nx
    exact ⟨k,B,hb,hx,hy,hw⟩
  by_cases hj : l = j
  · subst l
    have ny : y ≠ w := by rintro rfl; exact hz (mem_insert_of_mem (mem_singleton_self _))
    obtain ⟨k,B,hb,hy,hw,hx⟩ := h.double j i hne.symm y w x ny
    exact ⟨k,B,hb,hx,hy,hw⟩
  let f : Fin 3 → Position n := fun u => if u = i then x else if u = j then y else w
  obtain ⟨k,B,hb,inc⟩ := h.across f
  exact ⟨k,B,hb,by simpa [f] using inc i,by simpa [f,hne.symm] using inc j,
    by simpa [f,hi,hj,pt] using inc l⟩

/-- The third point is a shared point, repeats a group, or is in the third group. -/
theorem triples {n : ℕ} (H : Pattern n) (h : Tests H) : Covers H external 4 3 := by
  intro A ha he
  obtain ⟨i,j,hne,x,y,hx,hy⟩ := two_groups A he
  have hc := card_pair_eq_two_iff.mpr (distinct hne x y)
  obtain ⟨z,hz,rfl⟩ := exists_eq_insert_iff.mpr
    ⟨insert_subset hx (singleton_subset_iff.mpr hy),by rw [hc,ha]⟩
  obtain ⟨k,B,hb,hxB,hyB,hzB⟩ := third H h hne x y z hz
  have sub := insert_subset hzB (insert_subset hxB (singleton_subset_iff.mpr hyB))
  have hl := card_le_card sub
  exact ⟨k,B,hb,((h.rows k).size _ hb).resolve_right (by omega),sub⟩

/-- No separate uniqueness or exclusion test is needed. -/
theorem complete {n : ℕ} (H : Pattern n) (h : Tests H) :
    StemGlue.Complete (piece (Position n)) H := by
  exact sufficient H ⟨fun k => (h.rows k).size,fun k => (h.rows k).support,
    fun k => (h.rows k).row,triples H h,pairs H h⟩

end ParticleLoss.FrameTests
