/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.MixedLift.Ambient
import Mathlib.Tactic

/-! # Mixed rows on the point set with infinity -/
@[expose] public section
noncomputable section

namespace ParticleLoss.MixedLift
open Finset ParticleLoss.Starters
open ParticleLoss.NineGeometry ParticleLoss.LineGlue
open scoped ParticleLoss.Starters
variable {V : Type} [AddCommGroup V] [Module Nine V] [DecidableEq V]

open Function

theorem off_set (S : Finset (Option V)) (hs : S.card = 3)
    (hn : ¬ OnLine (fun i : Line V => i.val) S) :
    ∃ x y z : V, x ≠ y ∧ z ∉ through x y ∧
      S = ({x,y,z} : Finset V).map Embedding.some := by
  have h : none ∉ S := by
    intro hm
    have he : (eraseNone S).card = 2 := by rw [card_eraseNone_of_mem hm,hs]
    obtain ⟨x,y,hxy,hp⟩ := card_eq_two.mp he
    apply hn
    refine ⟨⟨through x y,x,y,hxy,rfl⟩,?_⟩
    have he' : S = insertNone {x,y} := by rw [← hp,insertNone_eraseNone,insert_eq_of_mem hm]
    rw [he']
    exact insertNone.monotone (insert_subset (left x y) (singleton_subset_iff.mpr (right x y)))
  have he : (eraseNone S).card = 3 := by rw [card_eraseNone_of_notMem h,hs]
  obtain ⟨x,y,z,hxy,_,_,hp⟩ := card_eq_three.mp he
  have he' : S = ({x,y,z} : Finset V).map Embedding.some := by
    rw [← hp,map_some_eraseNone,erase_eq_of_notMem h]
  refine ⟨x,y,z,hxy,?_,he'⟩
  intro hz
  apply hn
  refine ⟨⟨through x y,x,y,hxy,rfl⟩,?_⟩
  rw [he']
  intro a ha
  obtain ⟨u,hu,rfl⟩ := mem_map.mp ha
  apply some_mem_insertNone.mpr
  exact (insert_subset (left x y) (insert_subset (right x y)
    (singleton_subset_iff.mpr hz))) hu

theorem lifted_unique (T : Atlas V) (S : Finset (Option V)) (hs : S.card = 3)
    (hn : ¬ OnLine (fun i : Line V => i.val) S) :
    ∃! p : Extra (Line V) × Finset (Option V), lift T p.1 p.2 ∧ S ⊆ p.2 := by
  obtain ⟨x,y,z,hxy,hz,rfl⟩ := off_set S hs hn
  obtain ⟨⟨i,A⟩,⟨hi,hx,hy,hz'⟩,hu⟩ := incidence T x y z hxy hz
  refine ⟨(i,A.map Embedding.some),⟨⟨A,hi,rfl⟩,
    map_subset_map.mpr (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz')))⟩,?_⟩
  rintro ⟨j,B⟩ ⟨hb,hinc⟩
  change lift T j B at hb
  obtain ⟨C,hc,rfl⟩ := hb
  have ht : ({x,y,z} : Finset V) ⊆ C := map_subset_map.mp hinc
  simp only [insert_subset_iff,singleton_subset_iff] at ht
  exact congrArg (fun a : Extra (Line V) × Finset V => (a.1,a.2.map Embedding.some))
    (hu (j,C) ⟨hc,ht⟩)

/-- Adjoining infinity gives exactly the missing part of the gluing theorem. -/
theorem fills (T : Atlas V) : Fills (fun i : Line V => i.val) (lift T) := by
  refine ⟨?_,?_,?_,?_,lifted_unique T⟩
  · rintro i _ ⟨B,hb,rfl⟩
    rw [card_map]
    exact (valid T i B hb).1
  · rintro i _ ⟨B,hb,rfl⟩
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    exact disjoint_left.mp (valid T i B hb).2 ha (some_mem_insertNone.mp hy)
  · rintro i (_|x) hx
    · exact (hx none_mem_insertNone).elim
    obtain ⟨B,⟨hb,hxB⟩,hu⟩ := partition T i x (mt some_mem_insertNone.mpr hx)
    refine ⟨B.map Embedding.some,⟨⟨B,hb,rfl⟩,(mem_map' Embedding.some).mpr hxB⟩,?_⟩
    rintro _ ⟨⟨C,hc,rfl⟩,hxC⟩
    exact congrArg (map Embedding.some) (hu C ⟨hc,(mem_map' Embedding.some).mp hxC⟩)
  · rintro i _ ⟨B,hb,rfl⟩ S hs hi ⟨j,hj⟩
    obtain ⟨A,ha,rfl⟩ := subset_map_iff.mp hi
    rw [card_map] at hs
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hs
    have hin {u : V} (hu : u ∈ ({x,y,z} : Finset V)) : u ∈ j.val :=
      some_mem_insertNone.mp (hj ((mem_map' Embedding.some).mpr hu))
    apply excludes T i B hb x y z (ha (by simp)) (ha (by simp)) (ha (by simp)) hxy hxz hyz
    rw [span_eq j hxy (hin (by simp)) (hin (by simp))]
    exact hin (by simp)

end ParticleLoss.MixedLift
