/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.KirkmanGlue.Center
import Mathlib.Tactic

/-! # Combining all rows of a given center -/

@[expose] public section
noncomputable section

namespace ParticleLoss.KirkmanGlue
open Finset Families Kirkman Starter
variable {V W X I J : Type} {m k : ℕ}

variable {L : I → Finset X} {D : I → System (Point X) X}

theorem row_unique (h : Balanced L) (hs : ∀ i, Centered (L i) (D i))
    (i : X) (x : Point X) : ∃! B, unionRows D i B ∧ x ∈ B := by
  by_cases hx : x ∈ center i
  · refine ⟨center i,⟨.inl rfl,hx⟩,?_⟩
    rintro B ⟨rfl | ⟨j,hb⟩,hy⟩
    · rfl
    obtain ⟨hi,inc⟩ := (hs j).support i B hb
    exact ((hs j).row i hi x (inc x hy)).unique ⟨hb,hy⟩ ⟨(hs j).fixed i hi,hx⟩
  rcases x with _ | ⟨b,y⟩
  · exact (hx (center_infty i)).elim
  have ne : i ≠ y := fun e => hx ((mem_center i y b).mpr e.symm)
  obtain ⟨j,⟨hi,hy⟩,uniq⟩ := h i y ne
  obtain ⟨B,⟨hb,hxB⟩,only⟩ := (hs j).row i hi (some (b,y)) hy
  refine ⟨B,⟨.inr ⟨j,hb⟩,hxB⟩,?_⟩
  rintro C ⟨rfl | ⟨l,hc⟩,hxC⟩
  · exact (hx hxC).elim
  obtain ⟨hi',inc⟩ := (hs l).support i C hc
  have he := uniq l ⟨hi',inc _ hxC⟩
  subst l
  exact only C ⟨hc,hxC⟩

theorem center_finite {x y : Point X} (hne : x ≠ y) {i : X}
    (hx : x ∈ center i) (hy : y ∈ center i) :
    ∃ b, x = some (b,i) ∨ y = some (b,i) := by
  rcases x with _ | ⟨b,u⟩
  · rcases y with _ | ⟨c,v⟩
    · exact (hne rfl).elim
    · obtain rfl := (mem_center _ _ _).mp hy
      exact ⟨c,.inr rfl⟩
  · obtain rfl := (mem_center _ _ _).mp hx
    exact ⟨b,.inl rfl⟩

theorem pair_center (hs : ∀ j, Centered (L j) (D j)) {x y : Point X}
    (hne : x ≠ y) {i : X} (hx : x ∈ center i) (hy : y ∈ center i) :
    ∃! p : X × Finset (Point X), unionRows D p.1 p.2 ∧ x ∈ p.2 ∧ y ∈ p.2 := by
  refine ⟨(i,center i),⟨.inl rfl,hx,hy⟩,?_⟩
  rintro ⟨k,B⟩ ⟨hb,hxB,hyB⟩
  change unionRows D k B at hb
  change x ∈ B at hxB
  change y ∈ B at hyB
  obtain ⟨b,e⟩ := center_finite hne hx hy
  have hi : some (b,i) ∈ B := e.elim (fun a => a ▸ hxB) (fun a => a ▸ hyB)
  rcases hb with rfl | ⟨j,hj⟩
  · have eq := (mem_center _ _ _).mp hi
    rw [eq]
  · have inc := ((hs j).support _ _ hj).2
    exact ((hs j).pair x y (inc x hxB) (inc y hyB) hne).unique
      ⟨hj,hxB,hyB⟩ ⟨(hs j).fixed i (inc _ hi),hx,hy⟩

theorem pair_other (h : Balanced L) (hs : ∀ i, Centered (L i) (D i))
    (b c : Bool) {x y : X} (hne : x ≠ y) :
    ∃! p : X × Finset (Point X), unionRows D p.1 p.2 ∧
      some (b,x) ∈ p.2 ∧ some (c,y) ∈ p.2 := by
  obtain ⟨j,⟨hx,hy⟩,only⟩ := h x y hne
  obtain ⟨p,⟨hp,h₁,h₂⟩,hu⟩ :=
    (hs j).pair (some (b,x)) (some (c,y)) hx hy (by simp [hne])
  refine ⟨p,⟨.inr ⟨j,hp⟩,h₁,h₂⟩,?_⟩
  rintro q ⟨he,hx',hy'⟩
  rcases he with eq | ⟨l,hl⟩
  · rw [eq,mem_center] at hx' hy'
    exact (hne (hx'.trans hy'.symm)).elim
  · have inc := ((hs l).support _ _ hl).2
    have eq := only l ⟨inc _ hx',inc _ hy'⟩
    subst l
    exact hu q ⟨hl,hx',hy'⟩

theorem paste_proof {L : I → Finset X} (h : Balanced L) {D : I → System (Point X) X}
    (hs : ∀ i, Centered (L i) (D i)) :
    On (unionRows D) (fun _ => True) (fun _ => True) := by
  refine ⟨fun _ _ _ => ⟨trivial,fun _ _ => trivial⟩,?_,fun i _ x _ => row_unique h hs i x,?_⟩
  · rintro i B (rfl | ⟨j,hb⟩)
    · exact center_size _
    · exact (hs j).size i B hb
  · rintro (_|⟨b,x⟩) (_|⟨c,y⟩) _ _ hne
    · exact (hne rfl).elim
    · exact pair_center hs hne (center_infty y) ((mem_center _ _ _).mpr rfl)
    · exact pair_center hs hne ((mem_center _ _ _).mpr rfl) (center_infty x)
    · by_cases eq : x = y
      · exact pair_center hs hne ((mem_center _ _ _).mpr eq) ((mem_center _ _ _).mpr rfl)
      · exact pair_other h hs b c eq

end ParticleLoss.KirkmanGlue
