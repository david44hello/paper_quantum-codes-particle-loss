/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FramePieces.Model
import Mathlib.Tactic

/-! # Transporting a partial row to a block -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FramePieces
open Finset Starter KirkmanGlue GroupDesign HananiFrame
variable {X Y G K I : Type}
theorem lift_mem (e : X ↪ Y) (B : Finset (Point X)) (b : Bool) (x : X) :
    some (b,e x) ∈ B.map (paired e) ↔ some (b,x) ∈ B :=
  show paired e (some (b,x)) ∈ B.map (paired e) ↔ some (b,x) ∈ B from
    mem_map' (paired e)

theorem lift_back (e : X ↪ Y) (B : Finset (Point X)) {b : Bool} {y : Y}
    (h : some (b,y) ∈ B.map (paired e)) : ∃ x, y = e x ∧ some (b,x) ∈ B := by
  obtain ⟨_|⟨c,x⟩,hx,he⟩ := mem_map.mp h
  · cases he
  · change some (c,e x) = some (b,y) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
    exact ⟨x,rfl,hx⟩

theorem place_proof {g : X → G} {s : Y → K} {P : Y → Prop} {D : Rows X}
    (e : X ↪ Y) (he : ∀ y, P y ↔ y ∈ Set.range e)
    (hs : ∀ x y, s (e x) = s (e y) ↔ g x = g y) (h : Frame g D) :
    Piece s P (push (paired e) e D) := by
  have inc (x : X) : P (e x) := (he _).mpr ⟨x,rfl⟩
  constructor
  · rintro _ _ ⟨i,B,hB,rfl,rfl⟩
    rw [card_map,h.size _ _ hB]
  · rintro _ _ ⟨i,B,hB,rfl,rfl⟩
    refine ⟨inc i,?_⟩
    intro x hx
    obtain ⟨_|⟨b,j⟩,hm,rfl⟩ := mem_map.mp hx
    · exact (show False from h.support _ _ hB _ hm).elim
    · exact ⟨inc j,mt (hs j i).mp (h.support _ _ hB _ hm)⟩
  · rintro i (_ | ⟨b,y⟩) hi hy ho
    · exact (show False from hy).elim
    obtain ⟨k,rfl⟩ := (he i).mp hi
    obtain ⟨x,rfl⟩ := (he y).mp hy
    obtain ⟨B,⟨hb,hx⟩,hu⟩ := h.row k (some (b,x)) (mt (hs x k).mpr ho)
    refine ⟨B.map (paired e),⟨⟨k,B,hb,rfl,rfl⟩,(lift_mem e B b x).mpr hx⟩,?_⟩
    rintro _ ⟨⟨l,C,hc,hl,rfl⟩,hm⟩
    obtain rfl := e.injective hl
    exact congrArg (map (paired e)) (hu C ⟨hc,(lift_mem e C b x).mp hm⟩)
  · rintro _ _ ⟨i,B,hB,rfl,rfl⟩ b c x y hx hy eq
    obtain ⟨j,rfl,hj⟩ := lift_back e B hx
    obtain ⟨k,rfl,hk⟩ := lift_back e B hy
    exact congrArg (fun p : Bool × X => (p.1,e p.2))
      (h.distinct i B hB b c j k hj hk ((hs j k).mp eq))
  · intro b c x y hx hy ne
    obtain ⟨j,rfl⟩ := (he x).mp hx
    obtain ⟨k,rfl⟩ := (he y).mp hy
    obtain ⟨⟨i,B⟩,⟨hb,hj,hk⟩,hu⟩ := h.cross b c j k (mt (hs j k).mpr ne)
    refine ⟨(e i,B.map (paired e)),⟨⟨i,B,hb,rfl,rfl⟩,
      (lift_mem e B b j).mpr hj,(lift_mem e B c k).mpr hk⟩,?_⟩
    rintro ⟨l,C⟩ ⟨⟨m,F,hf,hl,hc⟩,h₁,h₂⟩
    change e m = l at hl
    change F.map (paired e) = C at hc
    subst l C
    exact congrArg (fun p : X × Finset (Point X) => (e p.1,p.2.map (paired e)))
      (hu (m,F) ⟨hf,(lift_mem e F b j).mp h₁,(lift_mem e F c k).mp h₂⟩)

end ParticleLoss.FramePieces
