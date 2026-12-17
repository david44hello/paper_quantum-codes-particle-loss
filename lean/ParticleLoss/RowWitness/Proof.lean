/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.RowWitness.Model
public import ParticleLoss.SlotCount.Statements
public import ParticleLoss.Relabel.Statements
public import ParticleLoss.Ten.Statements
import Mathlib.Tactic

/-! # From ordered coverage to exact labelled incidence -/
@[expose] public section
noncomputable section

namespace ParticleLoss.RowWitness
open Finset ParticleLoss.Families ParticleLoss.SlotCount ParticleLoss.Relabel
variable {q m : ℕ}

/-- A resolution supplies witnesses for the ordered tests. -/
theorem necessary {q m : ℕ} (u : Colors q m) (h : Augmented (Ten.classes u)) :
    Tested u := by
  refine ⟨fun i x => h.size i _ ⟨x,rfl⟩,?_,?_⟩
  · intro x y hxy
    have hc : ({x,y} : Finset (Fin q)).card = 2 := by simp [hxy.ne]
    obtain ⟨⟨i,B⟩,hb,hs,hi⟩ := (h.pairs _ hc).exists
    have he : B = Ten.cell u i x := Ten.containing hb (hi (by simp))
    have hy : y ∈ B := hi (by simp)
    rw [he] at hy hs
    exact ⟨i,(Ten.mem _ _ _ _).mp hy,hs⟩
  · intro x y z hxy hyz
    have hc : ({x,y,z} : Finset (Fin q)).card = 3 := by
      simp [hxy.ne,hyz.ne,(hxy.trans hyz).ne]
    obtain ⟨⟨i,B⟩,hb,_,hi⟩ := (h.quads _ hc).exists
    have he : B = Ten.cell u i x := Ten.containing hb (hi (by simp))
    have hy : y ∈ B := hi (by simp)
    have hz : z ∈ B := hi (by simp)
    rw [he] at hy hz
    exact ⟨i,(Ten.mem _ _ _ _).mp hy,(Ten.mem _ _ _ _).mp hz⟩

theorem ordered {u : Colors q m} (h : Tested u) {x y z : Fin q} (hxy : x < y)
    (hxz : x ≠ z) (hyz : y ≠ z) : ∃ i, TripleAt u x y z i := by
  rcases lt_or_gt_of_ne hyz with a|a
  · exact h.triples x y z hxy a
  rcases lt_or_gt_of_ne hxz with b|b
  · obtain ⟨i,hz,hy⟩ := h.triples x z y b a
    exact ⟨i,hy,hz⟩
  · obtain ⟨i,hx,hy⟩ := h.triples z x y b hxy
    exact ⟨i,hy.trans hx.symm,hx.symm⟩

theorem all_three {u : Colors q m} (h : Tested u) {x y z : Fin q} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) : ∃ i, TripleAt u x y z i := by
  rcases lt_or_gt_of_ne hxy with a|a
  · exact ordered h a hxz hyz
  · obtain ⟨i,hx,hz⟩ := ordered h a hyz hxz
    exact ⟨i,hx.symm,hz.trans hx.symm⟩

theorem all_two {u : Colors q m} (h : Tested u) {x y : Fin q} (hxy : x ≠ y) :
    ∃ i, PairAt u x y i := by
  rcases lt_or_gt_of_ne hxy with a|a
  · exact h.pairs x y a
  · obtain ⟨i,hx,hc⟩ := h.pairs y x a
    have he : Ten.cell u i y = Ten.cell u i x := by
      ext z
      rw [Ten.mem,Ten.mem,hx]
    exact ⟨i,hx.symm,he ▸ hc⟩

/-- Increasing witnesses suffice for coverage of arbitrary targets. -/
theorem coverage {q m : ℕ} (u : Colors q m) (h : Tested u) :
    CoversAll (Ten.classes u) (fun _ => univ) (fun _ => True) := by
  refine ⟨?_,fun _ _ _ => subset_univ _,?_,?_,?_⟩
  · rintro i _ ⟨x,rfl⟩
    exact h.sizes i x
  · intro i x _
    exact ⟨_,⟨⟨x,rfl⟩,(Ten.mem _ _ _ _).mpr rfl⟩,fun _ hb => Ten.containing hb.1 hb.2⟩
  · intro A ha _
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp ha
    obtain ⟨i,hy,hz⟩ := all_three h hxy hxz hyz
    have hi : {x,y,z} ⊆ Ten.cell u i x := by simp [insert_subset_iff,Ten.mem,hy,hz]
    have hl := card_le_card hi
    exact ⟨i,_,⟨x,rfl⟩,(h.sizes i x).resolve_right (by omega),hi⟩
  · intro A ha _
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp ha
    obtain ⟨i,hy,hc⟩ := all_two h hxy
    exact ⟨i,_,⟨x,rfl⟩,hc,by simp [insert_subset_iff,Ten.mem,hy]⟩

/-- The class count ensures all witnesses are unique. -/
theorem certify {q m : ℕ} (u : Colors q m) (hc : m*q = q.choose 3 + 2*q.choose 2)
    (h : Tested u) : Augmented (Ten.classes u) := by
  classical
  have bound : Fintype.card (Slot (fun _ : Fin m => (univ : Finset (Fin q)))) ≤
      Nat.card {a : Target (Fin q) // True} := by
    rw [Nat.card_eq_fintype_card,Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial)),
      SlotCount.count,Fintype.card_sigma]
    simp only [Fintype.card_coe,card_univ,sum_const,smul_eq_mul,Fintype.card_fin]
    exact le_of_eq hc
  have hd := coverage u h
  obtain ⟨hq,hp⟩ := SlotCount.incidence _ _ _ hd bound
  apply (Relabel.finite _).mp
  exact ⟨hd.size,fun i x => hd.row i x (mem_univ _),
    fun A ha => (hq A ha).2 trivial,fun A ha => (hp A ha).2 trivial⟩

/-- At the prescribed row count the cheaper tests are equivalent to a resolution. -/
theorem characterization {q m : ℕ} (u : Colors q m)
    (hc : m*q = q.choose 3 + 2*q.choose 2) : Tested u ↔ Augmented (Ten.classes u) := by
  exact ⟨certify u hc, necessary u⟩

end ParticleLoss.RowWitness
