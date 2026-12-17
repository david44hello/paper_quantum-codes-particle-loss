/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiLocal.Model
public import ParticleLoss.Hanani.Statements
import Mathlib.Tactic

/-! # Correspondence with finite Hanani resolutions -/
@[expose] public section
noncomputable section

namespace ParticleLoss.HananiLocal
open Finset Families Hanani KirkmanGlue Starter
variable {V W I J X : Type} {q K : ℕ} {D : Blocks q K} {r : Fin K}
theorem hit_iff (h : Uniform D 3 2) (i : Fin K) (x : Fin q) :
    hit D i x ↔ Through D 3 x i := by
  constructor
  · rintro ⟨B,hb,hx⟩
    exact ⟨B,hb,h.size i B hb,hx⟩
  · rintro ⟨B,hb,_,hx⟩
    exact ⟨B,hb,hx⟩

theorem finite_iff_proof (D : Blocks q K) (r : Fin K) :
    Resolution D r ↔ Near D (fun _ => True) (fun _ => True) r ∧ 2*K = q+1 := by
  constructor
  · intro h
    refine ⟨⟨fun _ _ _ => ⟨trivial,fun _ _ => trivial⟩,h.sts.size,h.sts.packing,?_,?_⟩,h.count⟩
    · intro x y _ _ hne
      obtain ⟨p,⟨hp,_,hs⟩,hu⟩ := h.sts.steiner {x,y} (by simp [hne])
      refine ⟨p,⟨hp,hs (by simp),hs (by simp)⟩,?_⟩
      exact fun a ha => hu a ⟨ha.1,h.sts.size _ _ ha.1,insert_subset ha.2.1
        (singleton_subset_iff.mpr ha.2.2)⟩
    · intro i _ hi
      simpa only [true_and,hit_iff h.sts] using h.almost i hi
  · rintro ⟨h,hc⟩
    have d : Uniform D 3 2 := by
      refine ⟨h.size,h.packing,?_⟩
      intro S hs
      obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp hs
      obtain ⟨p,⟨hp,hx,hy⟩,hu⟩ := h.pair x y trivial trivial hne
      refine ⟨p,⟨hp,h.size _ _ hp,insert_subset hx (singleton_subset_iff.mpr hy)⟩,?_⟩
      exact fun a ha => hu a ⟨ha.1,ha.2.2 (by simp),ha.2.2 (by simp)⟩
    refine ⟨d,hc,?_⟩
    intro i hi
    simpa only [true_and,hit_iff d] using h.almost i trivial hi

theorem reserve_proof (h : Resolution D r) : ∃ x, ¬ hit D r x := by
  classical
  obtain ⟨f,_,_,span⟩ := Hanani.holes h
  by_contra! ha
  have sub : (univ : Finset (Fin q)) ⊆ (univ.erase r).image f := by
    intro x _
    obtain ⟨i,hi,rfl⟩ := (span x).mp ((hit_iff h.sts r x).mp (ha x))
    exact mem_image.mpr ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩,rfl⟩
  have hle := (card_le_card sub).trans card_image_le
  rw [card_erase_of_mem (mem_univ r),card_univ,card_univ,Fintype.card_fin,Fintype.card_fin] at hle
  have := h.count
  omega

theorem singleton_proof : Present 1 := by
  refine ⟨1,fun _ _ => False,0,⟨⟨?_,?_,?_⟩,rfl,?_⟩⟩
  · intro _ _ hb
    contradiction
  · intro _ _ _ hb
    contradiction
  · intro S hs
    have hc := card_le_univ S
    simp at hc
    omega
  · intro i hi
    exact (hi (Subsingleton.elim _ _)).elim

end ParticleLoss.HananiLocal
