/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiFrame.Model
public import ParticleLoss.KirkmanGlue.Statements
import Mathlib.Tactic

/-! # Removing the center triples and joining partial rows -/

@[expose] public section
noncomputable section

namespace ParticleLoss.HananiFrame
open Finset Kirkman KirkmanGlue Starter GroupDesign
variable {X G I : Type} {g : X → G} {L : I → Finset X}

variable {A : I → Rows X}

theorem support_proof (h : Design g L) (ha : ∀ j, Centered (L j) (A j))
    (i : X) (B : Finset (Point X)) (hb : trim A i B) :
    ∀ x ∈ B, outside g i x := by
  obtain ⟨hn,j,hj⟩ := hb
  obtain ⟨hi,inc⟩ := (ha j).support _ _ hj
  have avoid (x : Point X) (hx : x ∈ B) (hc : x ∈ center i) : False :=
    hn (((ha j).row i hi x (inc _ hx)).unique ⟨hj,hx⟩ ⟨(ha j).fixed i hi,hc⟩)
  rintro (_|⟨b,x⟩) hx
  · exact avoid _ hx (center_infty _)
  · exact fun he => avoid _ hx ((mem_center _ _ _).mpr (h.separate j x i (inc _ hx) hi he))

theorem partition_proof (h : Design g L) (ha : ∀ j, Centered (L j) (A j))
    (i : X) (x : Point X) (hx : outside g i x) : ∃! B, trim A i B ∧ x ∈ B := by
  rcases x with _ | ⟨b,y⟩
  · exact False.elim hx
  change g y ≠ g i at hx
  obtain ⟨j,⟨hy,hi⟩,only⟩ := h.cross y i hx
  obtain ⟨B,⟨hb,hxB⟩,uniq⟩ := (ha j).row i hi (some (b,y)) hy
  have hn : B ≠ center i := by
    rintro rfl
    exact hx (congrArg g ((mem_center _ _ _).mp hxB))
  refine ⟨B,⟨⟨hn,j,hb⟩,hxB⟩,?_⟩
  rintro C ⟨⟨_,l,hc⟩,hxC⟩
  obtain ⟨hli,inc⟩ := (ha l).support _ _ hc
  have eq := only l ⟨inc _ hxC,hli⟩
  subst l
  exact uniq C ⟨hc,hxC⟩

theorem crossing_proof (h : Design g L) (ha : ∀ j, Centered (L j) (A j))
    (b c : Bool) (x y : X) (hne : g x ≠ g y) :
    ∃! p : X × Finset (Point X), trim A p.1 p.2 ∧ some (b,x) ∈ p.2 ∧ some (c,y) ∈ p.2 := by
  obtain ⟨j,⟨hx,hy⟩,only⟩ := h.cross x y hne
  have diff : x ≠ y := fun e => hne (congrArg g e)
  obtain ⟨p,⟨hp,h₁,h₂⟩,uniq⟩ :=
    (ha j).pair (some (b,x)) (some (c,y)) hx hy (by simp [diff])
  have hn : p.2 ≠ center p.1 := by
    intro he
    rw [he,mem_center] at h₁ h₂
    exact diff (h₁.trans h₂.symm)
  refine ⟨p,⟨⟨hn,j,hp⟩,h₁,h₂⟩,?_⟩
  rintro q ⟨⟨_,l,hl⟩,hx',hy'⟩
  have inc := ((ha l).support _ _ hl).2
  have eq := only l ⟨inc _ hx',inc _ hy'⟩
  subst l
  exact uniq q ⟨hl,hx',hy'⟩

end ParticleLoss.HananiFrame
