/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiFrame.Partial
public import ParticleLoss.SmallGroups.Statements
import Mathlib.Tactic

/-! # Frames from group-divisible designs -/

@[expose] public section
noncomputable section

namespace ParticleLoss.HananiFrame
open Finset Kirkman KirkmanGlue Starter GroupDesign
variable {X G I : Type} {g : X → G} {L : I → Finset X}

theorem assemble_proof (h : Design g L) {A : I → Rows X} (ha : ∀ j, Centered (L j) (A j)) :
    Frame g (trim A) := by
  refine ⟨?_,support_proof h ha,partition_proof h ha,?_,crossing_proof h ha⟩
  · rintro i B ⟨_,j,hj⟩
    exact (ha j).size i B hj
  · rintro i B ⟨hn,j,hj⟩ b c x y hx hy he
    have inc := ((ha j).support i B hj).2
    have hxl : x ∈ L j := inc _ hx
    have xy := h.separate j x y hxl (inc _ hy) he
    subst y
    by_contra diff
    have ne : (some (b,x) : Point X) ≠ some (c,x) := fun e => diff (Option.some.inj e)
    have eq : (i,B) = (x,center x) :=
      ((ha j).pair _ _ (inc _ hx) (inc _ hy) ne).unique
        ⟨hj,hx,hy⟩ ⟨(ha j).fixed x hxl,(mem_center _ _ _).mpr rfl,(mem_center _ _ _).mpr rfl⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact hn rfl

theorem make_proof (h : Four g) : ∃ D, Frame g D := by
  obtain ⟨I,L,hd,hc⟩ := h
  have small (i : I) : ExistsAt (2*(L i).card+1) := by
    rw [hc i]
    exact SmallGroups.base.2.1
  choose A ha using fun i => center_rows (L i) (small i)
  exact ⟨_,assemble_proof hd ha⟩

end ParticleLoss.HananiFrame
