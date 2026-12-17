/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.NineGeometry.Lines
import Mathlib.Tactic

/-! # The plane spanned by three noncollinear points -/
@[expose] public section
noncomputable section

namespace ParticleLoss.NineGeometry
open Finset ParticleLoss.Starters
open scoped ParticleLoss.Starters
variable {V : Type} [AddCommGroup V] [Module Nine V] [DecidableEq V]

theorem coords_inj {x y z : V} (hne : x ≠ y) (hz : z ∉ through x y) :
    Function.Injective (coords x y z) := by
  intro a b h
  have eq : (a.im-b.im) • (z-x) = (b.re-a.re) • (y-x) := by
    calc
      _ = (coords x y z a - coords x y z b) + (b.re-a.re) • (y-x) := by
        unfold coords ray
        module
      _ = _ := by rw [h,sub_self,zero_add]
  have hi : a.im = b.im := by
    by_contra hn
    apply hz
    refine mem_span.mpr ⟨(a.im-b.im)⁻¹*(b.re-a.re),?_⟩
    rw [ray,mul_smul,← eq,inv_smul_smul₀ (sub_ne_zero.mpr hn),add_sub_cancel]
  unfold coords at h
  rw [hi] at h
  exact QuadraticAlgebra.ext (ray_inj hne (add_right_cancel h)) hi

omit [DecidableEq V] in
theorem linear (x y z : V) (a b : Plane) (s : Nine) :
    coords x y z (a + s • (b-a)) = ray (coords x y z a) (coords x y z b) s := by
  simp only [coords,ray,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_smul,QuadraticAlgebra.im_smul,QuadraticAlgebra.re_sub,
    QuadraticAlgebra.im_sub,smul_eq_mul]
  module

/-- Choose one affine chart per plane, taking each local line to its span. -/
theorem chart (U : Flat V) : ∃ f, Chart U f := by
  obtain ⟨x,y,z,hinj,he⟩ := U.property
  let f : Plane ↪ V := ⟨coords x y z,hinj⟩
  refine ⟨f,?_,?_⟩
  · rw [map_eq_image,he]; rfl
  intro a b
  rw [PlaneRows.line,map_eq_image,image_image,through]
  refine image_congr (fun s _ => ?_)
  change coords x y z (a + (b-a)*algebraMap Nine Plane s) = _
  rw [mul_comm,← Algebra.smul_def,linear]
  rfl

/-- A flat containing both endpoints also contains the whole line. -/
theorem span_line (U : Flat V) (x y : V) (hx : x ∈ U.val) (hy : y ∈ U.val) :
    through x y ⊆ U.val := by
  obtain ⟨f,hf,hl⟩ := chart U
  rw [← hf] at hx hy ⊢
  obtain ⟨a,_,rfl⟩ := mem_map.mp hx
  obtain ⟨b,_,rfl⟩ := mem_map.mp hy
  rw [← hl]
  exact map_subset_map.mpr (subset_univ _)

theorem span_points (U : Flat V) {x y z : V} (hx : x ∈ U.val) (hy : y ∈ U.val)
    (hz : z ∈ U.val) : univ.image (coords x y z) ⊆ U.val := by
  obtain ⟨u,v,w,_,he⟩ := U.property
  rw [he] at hx hy hz ⊢
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hy
  obtain ⟨c,_,rfl⟩ := mem_image.mp hz
  intro p hp
  obtain ⟨s,_,rfl⟩ := mem_image.mp hp
  refine mem_image.mpr ⟨a + s.re • (b-a) + s.im • (c-a),mem_univ _,?_⟩
  simp only [coords,ray,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_smul,QuadraticAlgebra.im_smul,QuadraticAlgebra.re_sub,
    QuadraticAlgebra.im_sub,smul_eq_mul]
  module

theorem flat_card (U : Flat V) : U.val.card = Fintype.card Plane := by
  obtain ⟨f,hf,_⟩ := chart U
  rw [← hf,card_map,card_univ]

/-- A noncollinear triple determines a unique affine plane. -/
theorem plane (x y z : V) (hne : x ≠ y) (hz : z ∉ through x y) :
    ∃! U : Flat V, x ∈ U.val ∧ y ∈ U.val ∧ z ∈ U.val := by
  let U : Flat V := ⟨univ.image (coords x y z),x,y,z,coords_inj hne hz,rfl⟩
  refine ⟨U,⟨?_,?_,?_⟩,?_⟩
  · exact mem_image.mpr ⟨⟨0,0⟩,mem_univ _,by simp [coords,ray]⟩
  · exact mem_image.mpr ⟨⟨1,0⟩,mem_univ _,by simp [coords,ray]⟩
  · exact mem_image.mpr ⟨⟨0,1⟩,mem_univ _,by simp [coords,ray]⟩
  · rintro W ⟨hx,hy,hz⟩
    apply Subtype.ext
    symm
    exact eq_of_subset_of_card_le (span_points W hx hy hz)
      (le_of_eq ((flat_card W).trans (flat_card U).symm))

/-- An external point selects the plane needed to complete a row. -/
theorem external (i : Line V) (z : V) (hz : z ∉ i.val) :
    ∃! U : Flat V, i.val ⊆ U.val ∧ z ∈ U.val := by
  obtain ⟨x,y,hne,he⟩ := i.property
  rw [he] at hz ⊢
  obtain ⟨U,⟨hx,hy,hu⟩,uniq⟩ := plane x y z hne hz
  refine ⟨U,⟨span_line U x y hx hy,hu⟩,?_⟩
  rintro W ⟨hw,hwz⟩
  exact uniq W ⟨hw (left x y),hw (right x y),hwz⟩

end ParticleLoss.NineGeometry
