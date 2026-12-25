/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.PlaneCover.Model
public import ParticleLoss.PlaneRows.Statements
import Mathlib.Tactic

/-! # The ratio invariant and the choice of sign -/
@[expose] public section
noncomputable section

namespace ParticleLoss.PlaneCover
open Finset ParticleLoss.Starters
open ParticleLoss.PlaneRows
open scoped ParticleLoss.Starters
variable {t s x y z : Plane} {k : Fin 6}

theorem sample {a b c : Plane} :
    (k,a,b,c) ∈ samples ↔ (a ∈ mark k ∧ b ∈ shape k ∧ c ∈ shape k) ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  simp [samples]

theorem marked {a : Plane} (h : a ∈ mark k) : a ∈ shape k := by
  simp only [mark,shape,mem_insert,mem_singleton] at *
  tauto

theorem ratio_action (hs : s ≠ 0) (t a b c : Plane) :
    (act t s c - act t s a) / (act t s b - act t s a) = (c-a)/(b-a) := by
  simp only [act,add_sub_add_left_eq_sub,← mul_sub,mul_div_mul_left _ _ hs]

theorem off_iff (hxy : x ≠ y) : Off x y z ↔ (z-x)/(y-x) ∈ outside := by
  rw [Off,and_iff_right hxy,outside_iff (sub_ne_zero.mpr (Ne.symm hxy))]

theorem in_image {p : Sample} (h : p ∈ samples) : ratio p ∈ outside :=
  normalized.2.mapsTo h

theorem formula (k : Fin 6) (a b c : Plane) :
    ratio (k,a,b,c) = (c-a)/(b-a) := rfl

/-- The affine image of each normalized sample is an off-line triple. -/
theorem outside_sample (hs : s ≠ 0) {a b c : Plane} (h : (k,a,b,c) ∈ samples) :
    Off (act t s a) (act t s b) (act t s c) := by
  have he := (PlaneRows.injective hs t).ne (sample.mp h).2.1
  rw [off_iff he,ratio_action hs,← formula k]
  exact in_image h

abbrev Place := Finset Plane × Finset Plane

/-- An occurrence with a normalized first sample point. -/
def Image (x y z : Plane) (p : Place) : Prop :=
  ∃ (k : Fin 6) (a b c t s : Plane), (k,a,b,c) ∈ samples ∧ s ≠ 0 ∧
    x = act t s a ∧ y = act t s b ∧ z = act t s c ∧
    p = (small t s,block t s k)

theorem orient {p : Place} (h : Contains x y z p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : Image x y z p := by
  obtain ⟨⟨t,s,hs,k,hl,hb⟩,hx,hy,hz⟩ := h
  rw [hb] at hx hy hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,ha',rfl⟩ := mem_image.mp hy
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
  have hab : a ≠ b := fun he => hxy (congrArg (act t s) he)
  have hac : a ≠ c := fun he => hxz (congrArg (act t s) he)
  have hbc : b ≠ c := fun he => hyz (congrArg (act t s) he)
  rcases ((shapes k).2 a ha).2 with hm | hm
  · exact ⟨k,a,b,c,t,s,sample.mpr ⟨⟨hm,ha',hc⟩,hab,hac,hbc⟩,hs,rfl,rfl,rfl,
      Prod.ext hl hb⟩
  · have hn : (k,-a,-b,-c) ∈ samples := by
      apply sample.mpr
      exact ⟨⟨hm,((shapes k).2 b ha').1,((shapes k).2 c hc).1⟩,neg_injective.ne hab,
        neg_injective.ne hac,neg_injective.ne hbc⟩
    refine ⟨k,-a,-b,-c,t,-s,hn,neg_ne_zero.mpr hs,?_,?_,?_,?_⟩
    · simp [act]
    · simp [act]
    · simp [act]
    · rw [reversed,PlaneRows.flip]
      exact Prod.ext hl hb

theorem occurs {p : Place} (h : Image x y z p) : Contains x y z p := by
  obtain ⟨k,a,b,c,t,s,hk,hs,rfl,rfl,rfl,rfl⟩ := h
  obtain ⟨⟨ha,hb,hc⟩,_⟩ := sample.mp hk
  exact ⟨⟨t,s,hs,k,rfl,rfl⟩,mem_image_of_mem _ (marked ha),mem_image_of_mem _ hb,
    mem_image_of_mem _ hc⟩

/-- A mixed triple is never collinear over the nine-element field. -/
theorem excludes {a : Finset Plane × Finset Plane} (h : Contains x y z a)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : Off x y z := by
  obtain ⟨k,a,b,c,t,s,hk,hs,rfl,rfl,rfl,_⟩ := orient h hxy hxz hyz
  exact outside_sample hs hk

end ParticleLoss.PlaneCover
