/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.PlaneRows.Model
public import ParticleLoss.Starters.Statements
import Mathlib.Tactic

/-! # Changing affine coordinates within the same row -/
@[expose] public section
noncomputable section

namespace ParticleLoss.PlaneRows
open Finset ParticleLoss.Starters
open scoped ParticleLoss.Starters
variable {t s x y z : Plane} {k : Fin 6}

theorem mem_small : x ∈ small t s ↔ ∃ h, x = act t s (embed h) := by
  simp [small, eq_comm]

theorem base : t ∈ small t s :=
  mem_small.mpr ⟨0,by rw [show embed 0 = 0 from rfl,act,mul_zero,add_zero]⟩

theorem endpoint : t+s ∈ small t s :=
  mem_small.mpr ⟨1,by rw [show embed 1 = 1 from rfl,act,mul_one]⟩

def inclusion : Three →+* Plane := (algebraMap Nine Plane).comp (algebraMap Three Nine)

theorem embed_sub (a b : Three) : embed (a-b) = embed a - embed b :=
  map_sub inclusion a b

theorem embed_neg (a : Three) : embed (-a) = -embed a := map_neg inclusion a

theorem shifted (t s : Plane) (h : Three) :
    small (act t s (embed h)) s = small t s := by
  ext x
  rw [mem_small,mem_small]
  constructor
  · rintro ⟨j,rfl⟩
    refine ⟨h+j,?_⟩
    rw [show embed (h+j) = embed h + embed j from rfl]
    unfold act
    ring
  · rintro ⟨j,rfl⟩
    refine ⟨j-h,?_⟩
    rw [embed_sub]
    unfold act
    ring

theorem reversed (t s : Plane) : small t (-s) = small t s := by
  ext x
  rw [mem_small,mem_small]
  constructor <;> rintro ⟨j,rfl⟩ <;> refine ⟨-j,?_⟩ <;>
    rw [embed_neg] <;> simp [act]

/-- A nonzero direction and a change of row coordinates only introduce
a translation along the row and an optional reversal. -/
theorem row_change (hs : s ≠ 0) {u v : Plane} (hv : v ≠ 0) :
    small u v = small t s ↔ (∃ h : Three, u = act t s (embed h)) ∧ (v = s ∨ v = -s) := by
  constructor
  · intro he
    have hu : u ∈ small t s := he ▸ base (s := v)
    have hu' : u+v ∈ small t s := he ▸ endpoint
    obtain ⟨i,hi⟩ := mem_small.mp hu
    obtain ⟨j,hj⟩ := mem_small.mp hu'
    refine ⟨⟨i,hi⟩,?_⟩
    have e : v = s * embed (j-i) := by
      rw [embed_sub]
      unfold act at hi hj
      linear_combination hj - hi
    have cases3 : ∀ h : Three, embed h = 0 ∨ embed h = 1 ∨ embed h = -1 := by decide +kernel
    rcases cases3 (j-i) with hz|hp|hm
    · rw [hz,mul_zero] at e
      exact (hv e).elim
    · exact Or.inl (by rwa [hp,mul_one] at e)
    · exact Or.inr (by rwa [hm,mul_neg_one] at e)
  · rintro ⟨⟨h,rfl⟩,rfl|rfl⟩
    · exact shifted _ _ _
    · rw [reversed,shifted]

theorem unact (hs : s ≠ 0) (t a : Plane) : (act t s a - t) / s = a := by
  rw [act,add_sub_cancel_left,mul_div_cancel_left₀ _ hs]

theorem undo (hs : s ≠ 0) (t x : Plane) : act t s ((x-t)/s) = x := by
  rw [act,mul_div_cancel₀ _ hs,add_sub_cancel]

theorem injective (hs : s ≠ 0) (t : Plane) : Function.Injective (act t s) :=
  fun _ _ h => mul_left_cancel₀ hs (add_left_cancel h)

theorem mem_line (hs : s ≠ 0) (x : Plane) : x ∈ line t s ↔ ((x-t)/s).im = 0 := by
  constructor
  · intro hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hx
    rw [unact hs]
    rfl
  · intro he
    refine mem_image.mpr ⟨((x-t)/s).re,mem_univ _,?_⟩
    have ha : algebraMap Nine Plane ((x-t)/s).re = (x-t)/s := by
      change QuadraticAlgebra.mk ((x-t)/s).re 0 = _
      exact congrArg (fun b => (⟨((x-t)/s).re,b⟩ : Plane)) he.symm
    rw [ha,undo hs]

/-- The image of the normalized outside set is precisely the complement. -/
theorem outside_iff (hs : s ≠ 0) (x : Plane) :
    x ∉ line t s ↔ (x-t)/s ∈ outside := by
  rw [mem_line hs,outside,mem_filter,and_iff_right (mem_univ _)]

end ParticleLoss.PlaneRows
