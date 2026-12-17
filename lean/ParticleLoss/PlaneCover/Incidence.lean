/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.PlaneCover.Normalize
import Mathlib.Tactic

/-! # Existence and uniqueness from the normalized ratio -/
@[expose] public section
noncomputable section

namespace ParticleLoss.PlaneCover
open Finset ParticleLoss.Starters
open ParticleLoss.PlaneRows
open scoped ParticleLoss.Starters
variable {t s x y z : Plane} {k : Fin 6}

theorem ratio_exists (z : Plane) (hz : z ∈ outside) :
    ∃ p : Sample, p ∈ samples ∧ ratio p = z := normalized.2.surjOn hz

theorem ratio_eq {p r : Sample} (hp : p ∈ samples) (hr : r ∈ samples)
    (he : ratio p = ratio r) : p = r := normalized.2.injOn hp hr he

theorem realize (h : Off x y z) : ∃ p, Image x y z p := by
  obtain ⟨⟨k,a,b,c⟩,hk,he⟩ := ratio_exists _ ((off_iff h.1).mp h)
  rw [formula] at he
  have hab := sub_ne_zero.mpr (Ne.symm (sample.mp hk).2.1)
  have hxy := sub_ne_zero.mpr (Ne.symm h.1)
  let s := (y-x)/(b-a)
  let t := x-s*a
  have hs : s ≠ 0 := div_ne_zero hxy hab
  have ha : x = act t s a := (sub_add_cancel x (s*a)).symm
  have hb : y = act t s b := by
    have hh : s * (b-a) = y-x := div_mul_cancel₀ _ hab
    unfold act t
    linear_combination -hh
  have hc : z = act t s c := by
    have hr := ratio_action hs t a b c
    rw [← ha,← hb] at hr
    exact sub_left_inj.mp ((div_left_inj' hxy).mp (hr.trans he)).symm
  exact ⟨_,k,a,b,c,t,s,hk,hs,ha,hb,hc,rfl⟩

theorem different {p : Place} (h : Image x y z p) : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨k,a,b,c,t,s,hk,hs,rfl,rfl,rfl,_⟩ := h
  obtain ⟨_,hab,hac,hbc⟩ := sample.mp hk
  have hi := PlaneRows.injective hs t
  exact ⟨hi.ne hab,hi.ne hac,hi.ne hbc⟩

theorem determines {a b t s u v : Plane} (hab : a ≠ b)
    (hx : act t s a = act u v a) (hy : act t s b = act u v b) :
    t = u ∧ s = v := by
  unfold act at hx hy
  have he : s = v := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hab)
    linear_combination hx - hy
  rw [he] at hx
  exact ⟨add_right_cancel hx,he⟩

theorem unique_place {p r : Place} (h : Image x y z p) (g : Image x y z r) : p = r := by
  obtain ⟨i,a,b,c,t,s,hi,hs,hx,hy,hz,rfl⟩ := h
  obtain ⟨j,d,e,f,u,v,hj,hv,hx',hy',hz',rfl⟩ := g
  have he : ratio (i,a,b,c) = ratio (j,d,e,f) := by
    change (c-a)/(b-a) = (f-d)/(e-d)
    rw [← ratio_action hs t,← ratio_action hv u d e f,← hx,← hy,← hz,← hx',← hy',← hz']
  have eq : (i,a,b,c) = (j,d,e,f) := ratio_eq hi hj he
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  obtain ⟨rfl,rfl⟩ := determines (sample.mp hi).2.1 (hx.symm.trans hx') (hy.symm.trans hy')
  rfl

/-- The row and quadruple of each off-line triple are both unique. -/
theorem incidence (h : Off x y z) : ∃! a, Contains x y z a := by
  obtain ⟨p,hp⟩ := realize h
  obtain ⟨hxy,hxz,hyz⟩ := different hp
  exact ⟨p,occurs hp,fun _ hr => unique_place (orient hr hxy hxz hyz) hp⟩

end ParticleLoss.PlaneCover
