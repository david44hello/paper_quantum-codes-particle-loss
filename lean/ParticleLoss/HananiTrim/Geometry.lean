/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiTrim.Model
public import ParticleLoss.Transversal.Statements
import Mathlib.Tactic

/-! # Deleting the all-zero block -/
@[expose] public section
noncomputable section

namespace ParticleLoss.HananiTrim
open Finset Hanani HananiGlue GroupDesign
variable {R : Type} [CommRing R] [Fintype R] [DecidableEq R]
theorem at_site (keep : Bool) (a : Fin 4 → R) (p : Base R) (x : Site R keep) :
    x ∈ block keep a p ↔ Transversal.entry a p.val (group keep x) = x.val.2 := by
  simp [block,group]

theorem zero_only (keep : Bool) (x : Site R keep) (hx : x.val.2 = 0) :
    group keep x = none := by
  by_contra ne
  have h := x.property
  change x.val.1 ≠ none at ne
  simp [allowed,ne,hx] at h

omit [Fintype R] [DecidableEq R] in
theorem at_zero (a : Fin 4 → R) (i : Transversal.Group) :
    Transversal.entry a (0,0) i = 0 := by cases i <;> simp [Transversal.entry]

theorem separates (keep : Bool) (a : Fin 4 → R) (p : Base R)
    {x y : Site R keep} (hx : x ∈ block keep a p) (hy : y ∈ block keep a p)
    (he : group keep x = group keep y) : x = y := by
  have eq := (at_site _ _ _ _).mp hx
  rw [he] at eq
  exact Subtype.ext (Prod.ext he (eq.symm.trans ((at_site _ _ _ _).mp hy)))

theorem incidence_proof (keep : Bool) {a : Fin 4 → R} (ha : Transversal.slopes a) :
    Design (group keep) (block keep a) := by
  refine ⟨fun p _ _ hx hy he => separates keep a p hx hy he,?_⟩
  intro x y ne
  let embed (z : Site R keep) : Transversal.Points (univ : Finset R) :=
    ⟨z.val,fun _ => mem_univ _⟩
  obtain ⟨p,⟨hx,hy⟩,hu⟩ := (Transversal.incidence univ ha).cross (embed x) (embed y) ne
  have nz : p ≠ (0,0) := by
    rintro rfl
    have zx : x.val.2 = 0 := ((Transversal.member _ _ _ _).mp hx).symm.trans (at_zero a _)
    have zy : y.val.2 = 0 := ((Transversal.member _ _ _ _).mp hy).symm.trans (at_zero a _)
    exact ne ((zero_only keep x zx).trans (zero_only keep y zy).symm)
  refine ⟨⟨p,nz⟩,⟨(at_site _ _ _ _).mpr ((Transversal.member _ _ _ _).mp hx),
    (at_site _ _ _ _).mpr ((Transversal.member _ _ _ _).mp hy)⟩,?_⟩
  intro q hq
  exact Subtype.ext (hu q.val ⟨(Transversal.member _ _ _ _).mpr ((at_site _ _ _ _).mp hq.1),
    (Transversal.member _ _ _ _).mpr ((at_site _ _ _ _).mp hq.2)⟩)

theorem sizes_proof (keep : Bool) {a : Fin 4 → R} (ha : Transversal.slopes a) (p : Base R) :
    (block keep a p).card = 4 ∨ (block keep a p).card = 5 := by
  let labels := (block keep a p).image (group keep)
  have eq : labels.card = (block keep a p).card :=
    card_image_iff.mpr (fun _ hx _ hy he => separates keep a p hx hy he)
  have absent (i) (hi : i ∉ labels) : Transversal.entry a p.val i = 0 := by
    by_contra nz
    have mem : Transversal.entry a p.val i ∈ allowed R keep i := by
      unfold allowed
      split <;> simp [nz]
    exact hi (mem_image.mpr ⟨⟨(i,_),mem⟩,(at_site _ _ _ _).mpr rfl,rfl⟩)
  have le : (univ \ labels).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra ne
    exact p.property (Transversal.recover ha ne
      ((absent i (mem_sdiff.mp hi).2).trans (at_zero a i).symm)
      ((absent j (mem_sdiff.mp hj).2).trans (at_zero a j).symm))
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at le
  have hi := card_le_univ labels
  have hc : Fintype.card Transversal.Group = 5 := by simp [Transversal.Group]
  omega

end ParticleLoss.HananiTrim
