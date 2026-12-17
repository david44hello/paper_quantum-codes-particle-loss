/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.PlaneRows.Change
import Mathlib.Tactic

/-! # Transporting the partition by similarities -/
@[expose] public section
noncomputable section

namespace ParticleLoss.PlaneRows
open Finset ParticleLoss.Starters
open scoped ParticleLoss.Starters
variable {t s x y z : Plane} {k : Fin 6}

theorem flip (t s : Plane) (k : Fin 6) : block t (-s) k = block t s k := by
  ext x
  rw [block,block,mem_image,mem_image]
  constructor <;> rintro ⟨a,ha,rfl⟩ <;>
    exact ⟨-a,((shapes k).2 a ha).1,by simp [act]⟩

theorem normal (hs : s ≠ 0) {B : Finset Plane} :
    Mixed (small t s) B ↔ ∃ h k, B = block (act t s (embed h)) s k := by
  constructor
  · rintro ⟨u,v,hv,k,he,rfl⟩
    obtain ⟨⟨h,rfl⟩,hvs⟩ := (row_change hs hv).mp he.symm
    refine ⟨h,k,?_⟩
    rcases hvs with rfl | rfl
    · rfl
    · exact flip _ _ _
  · rintro ⟨h,k,rfl⟩
    exact ⟨_,s,hs,k,(shifted t s h).symm,rfl⟩

theorem hit {h : Three} {a : Plane} :
    (k,h,a) ∈ points ↔ a ∈ shape k := by simp [points]

theorem hits (hs : s ≠ 0) (x : Plane) (h : Three) (k : Fin 6) :
    x ∈ block (act t s (embed h)) s k ↔
      ∃ a, (k,h,a) ∈ points ∧ point (k,h,a) = (x-t)/s := by
  have he (a : Plane) : act (act t s (embed h)) s a = act t s (point (k,h,a)) := by
    simp only [point,act,mul_add,add_assoc]
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact ⟨a,hit.mpr ha,by rw [he,unact hs]⟩
  · rintro ⟨a,ha,he'⟩
    exact mem_image.mpr ⟨a,hit.mp ha,by rw [he,he',undo hs]⟩

/-- Each block is a four-set and lies outside the containing line. -/
theorem valid (hs : s ≠ 0) {B : Finset Plane} (h : Mixed (small t s) B) :
    B.card = 4 ∧ Disjoint B (line t s) := by
  obtain ⟨r,k,rfl⟩ := (normal hs).mp h
  refine ⟨(card_image_of_injective _ (injective hs _)).trans (shapes k).1,?_⟩
  apply disjoint_left.mpr
  intro a ha
  obtain ⟨x,hx,he⟩ := (hits hs a r k).mp ha
  exact (outside_iff hs a).mpr (he ▸ translated.2.2.mapsTo hx)

theorem preimage_exists (z : Plane) (hz : z ∈ outside) :
    ∃ p : Hit, p ∈ points ∧ point p = z :=
  translated.2.2.surjOn hz

theorem preimage_eq {a b : Hit} (ha : a ∈ points) (hb : b ∈ points)
    (he : point a = point b) : a = b :=
  translated.2.2.injOn ha hb he

theorem unique_image {α β : Type} (P : β → Prop) (Q : α → Prop) (f : α → β)
    (w : ∃! a, Q a) (forward : ∀ a, Q a → P (f a))
    (back : ∀ b, P b → ∃ a, Q a ∧ b = f a) : ∃! b, P b := by
  obtain ⟨a,ha,hu⟩ := w
  refine ⟨f a,forward a ha,?_⟩
  intro b hb
  obtain ⟨c,hc,he⟩ := back b hb
  exact he.trans (congrArg f (hu c hc))

def lookup (z : Plane) (p : Hit) : Prop := p ∈ points ∧ point p = z

theorem unique_lookup (z : Plane) (hz : z ∈ outside) : ∃! p, lookup z p := by
  obtain ⟨p,hp,he⟩ := preimage_exists z hz
  exact ⟨p,⟨hp,he⟩,fun q hq => preimage_eq hq.1 hp (hq.2.trans he.symm)⟩

def recover (t s : Plane) (p : Hit) := block (act t s (embed p.2.1)) s p.1

theorem forward (hs : s ≠ 0) (p : Hit) (hp : lookup ((x-t)/s) p) :
    Mixed (small t s) (recover t s p) ∧ x ∈ recover t s p :=
  ⟨(normal hs).mpr ⟨p.2.1,p.1,rfl⟩,(hits hs x p.2.1 p.1).mpr ⟨p.2.2,hp.1,hp.2⟩⟩

theorem backward (hs : s ≠ 0) (B : Finset Plane) (h : Mixed (small t s) B ∧ x ∈ B) :
    ∃ p, lookup ((x-t)/s) p ∧ B = recover t s p := by
  obtain ⟨r,k,he⟩ := (normal hs).mp h.1
  have hx := h.2
  rw [he] at hx
  obtain ⟨b,hb,he'⟩ := (hits hs x r k).mp hx
  exact ⟨(k,r,b),⟨hb,he'⟩,he⟩

/-- The mixed row partitions the complement, including uniqueness of
the block despite the multiple choices of origin and sign. -/
theorem covers (hs : s ≠ 0) (hx : x ∉ line t s) :
    ∃! B, Mixed (small t s) B ∧ x ∈ B := by
  exact unique_image (fun B => Mixed (small t s) B ∧ x ∈ B) (lookup ((x-t)/s)) (recover t s)
    (unique_lookup _ ((outside_iff hs x).mp hx)) (forward hs) (backward hs)

end ParticleLoss.PlaneRows
