/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Directions.Model
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Directions
open Finset Families
variable {q b g : ℕ} {G : Type} [AddCommGroup G]

theorem triple_add (x : Space 3 g) : x+x = -x := by
  funext i
  exact (by decide : ∀ a : ZMod 3, a+a = -a) (x i)

theorem binary_neg (x : Space 2 g) : -x = x := by
  funext i
  exact (by decide : ∀ a : ZMod 2, -a = a) (x i)

theorem binary_add (x : Space 2 g) : x+x = 0 := by
  exact (congrArg (x + ·) (binary_neg x).symm).trans (add_neg_cancel x)

theorem ternary_proof (g : ℕ) : UniqueDirection (Space 3 g) 3 := by
  classical
  intro R hc hz
  obtain ⟨x,rfl⟩ := card_eq_one.mp hc
  have hx : x ≠ 0 := by simpa [eq_comm] using hz
  have hn : x ≠ -x := by
    intro he
    apply hx
    apply add_left_cancel (a := x)
    rw [triple_add, add_zero, ← he]
  let H : Finset (Space 3 g) := {0,x,-x}
  have size : H.card = 3 := by
    simp [H,hx.symm,hx,hn]
  have sub : ∀ u ∈ H, ∀ v ∈ H, u-v ∈ H := by
    intro u hu v hv
    simp only [H, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      simp [H,sub_eq_add_neg,triple_add,← neg_add]
  refine ⟨⟨H,size,by simp [H],sub⟩, ?_, ?_⟩
  · exact singleton_subset_iff.mpr (by simp [H])
  · intro L hL
    have xl := singleton_subset_iff.mp hL
    have mx : -x ∈ L.val := by simpa using L.property.2.2 0 L.property.2.1 x xl
    apply Subtype.ext
    symm
    exact eq_of_subset_of_card_le (by
      change H ⊆ L.val
      simp [H,insert_subset_iff,L.property.2.1,xl,mx]) (by change L.val.card ≤ H.card; rw [size,L.property.1])

theorem binary_proof (g : ℕ) : UniqueDirection (Space 2 g) 4 := by
  classical
  intro R hc hz
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
  have hx : x ≠ 0 := fun e => hz (e ▸ mem_insert_self _ _)
  have hy : y ≠ 0 := fun e => hz (e ▸ mem_insert_of_mem (mem_singleton_self _))
  have hsum : x+y ≠ 0 := by
    intro he
    exact hxy ((eq_neg_of_add_eq_zero_left he).trans (binary_neg y))
  let H : Finset (Space 2 g) := {0,x,y,x+y}
  have size : H.card = 4 := by
    have xne : x ≠ x+y := by simpa using hy
    have yne : y ≠ x+y := by simpa using hx
    simp [H,hx.symm,hy.symm,hsum.symm,hxy,xne,yne]
  have sub : ∀ u ∈ H, ∀ v ∈ H, u-v ∈ H := by
    have ax : x+(x+y) = y := by rw [← add_assoc, binary_add, zero_add]
    have ay : y+(x+y) = x := by rw [add_left_comm, binary_add, add_zero]
    have bx : (x+y)+x = y := by rw [add_comm,ax]
    have by' : (x+y)+y = x := by rw [add_comm,ay]
    intro u hu v hv
    simp only [H, mem_insert, mem_singleton] at hu hv
    rcases hu with hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv <;>
      rw [hu,hv,sub_eq_add_neg,binary_neg] <;>
      simp only [H,mem_insert,mem_singleton,add_zero,zero_add,binary_add,ax,ay,bx,by',
        eq_self, or_true, true_or]
    exact Or.inr (Or.inr (Or.inr (add_comm _ _)))
  refine ⟨⟨H,size,by simp [H],sub⟩, ?_, ?_⟩
  · change {x,y} ⊆ H
    simp [H,insert_subset_iff]
  · intro L hL
    have xl : x ∈ L.val := hL (by simp)
    have yl : y ∈ L.val := hL (by simp)
    have sum : x+y ∈ L.val := by
      simpa only [sub_eq_add_neg,binary_neg] using L.property.2.2 x xl y yl
    apply Subtype.ext
    symm
    exact eq_of_subset_of_card_le (by
      change H ⊆ L.val
      simp [H,insert_subset_iff,L.property.2.1,xl,yl,sum]) (by change L.val.card ≤ H.card; rw [size,L.property.1])

end ParticleLoss.Directions
