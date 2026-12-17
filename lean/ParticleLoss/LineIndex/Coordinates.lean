/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.LineIndex.Model
public import ParticleLoss.PlaneRows.Statements
import Mathlib.Tactic

/-! # Changing the coordinates of a nine-point line -/
@[expose] public section
noncomputable section

namespace ParticleLoss.LineIndex
open Finset ParticleLoss.Starters ParticleLoss.PlaneRows
open scoped ParticleLoss.Starters
variable {t s x y : Plane} {L l : Finset Plane}

def coord (t s : Plane) (a : Nine) := act t s (algebraMap Nine Plane a)

theorem parametrized : x ∈ line t s ↔ ∃ a : Nine, x = coord t s a := by
  simp [line,coord,eq_comm]

theorem inject (hs : s ≠ 0) : Function.Injective (coord t s) :=
  (PlaneRows.injective hs t).comp (algebraMap Nine Plane).injective

theorem start : t ∈ line t s := parametrized.mpr ⟨0, by simp [coord,act]⟩
theorem finish : t+s ∈ line t s := parametrized.mpr ⟨1, by simp [coord,act]⟩

theorem affine (t s : Plane) (a b c : Nine) :
    coord (coord t s a) (s*algebraMap Nine Plane b) c = coord t s (a+b*c) := by
  simp only [coord,act,map_add,map_mul]
  ring

theorem reparam (t s : Plane) (a b : Nine) (hb : b ≠ 0) :
    line (coord t s a) (s*algebraMap Nine Plane b) = line t s := by
  ext w
  rw [parametrized,parametrized]
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨_,affine _ _ _ _ _⟩
  · rintro ⟨c,rfl⟩
    exact ⟨(c-a)/b,by rw [affine,mul_div_cancel₀ _ hb,add_sub_cancel]⟩

theorem step {u v : Plane} (hx : u ∈ line t s) (hy : u+v ∈ line t s) (hv : v ≠ 0) :
    ∃ a b : Nine, b ≠ 0 ∧ u = coord t s a ∧ v = s*algebraMap Nine Plane b := by
  obtain ⟨a,ha⟩ := parametrized.mp hx
  obtain ⟨c,hc⟩ := parametrized.mp hy
  have he : v = s*algebraMap Nine Plane (c-a) := by
    rw [map_sub]
    unfold coord act at ha hc
    linear_combination hc - ha
  refine ⟨a,c-a,?_,ha,he⟩
  intro eq
  rw [eq,map_zero,mul_zero] at he
  exact hv he

/-- Two distinct points on a nine-point line determine it. -/
theorem through (h : IsLine L) (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) :
    L = line x (y-x) := by
  obtain ⟨t,s,_,rfl⟩ := h
  obtain ⟨a,b,hb,ha,he⟩ := step (v := y-x) hx (by rwa [add_sub_cancel]) (sub_ne_zero.mpr hne.symm)
  rw [he,ha,reparam _ _ _ _ hb]

theorem included : small t s ⊆ line t s := by
  intro a ha
  obtain ⟨h,rfl⟩ := mem_small.mp ha
  exact parametrized.mpr ⟨algebraMap Three Nine h,rfl⟩

theorem details (h : Belongs L l) : IsLine L ∧ l ⊆ L := by
  obtain ⟨t,s,hs,rfl,rfl⟩ := h
  exact ⟨⟨t,s,hs,rfl⟩,included⟩

/-- A three-point row has just one containing nine-point line. -/
theorem parent {M : Finset Plane} (h : Belongs L l) (g : Belongs M l) :
    L = M := by
  obtain ⟨t,s,hs,rfl,rfl⟩ := h
  have ne : t ≠ t+s := fun he => hs (add_left_cancel ((add_zero t).trans he)).symm
  obtain ⟨hm,inc⟩ := details g
  exact (through ⟨t,s,hs,rfl⟩ start finish ne).trans
    (through hm (inc PlaneRows.base) (inc PlaneRows.endpoint) ne).symm

end ParticleLoss.LineIndex
