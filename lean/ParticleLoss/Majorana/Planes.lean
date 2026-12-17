/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Majorana.Support
public import ParticleLoss.Affine.Statements
import Mathlib.Tactic

/-! # Intersecting the full code with the four-particle sector -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Majorana
open Finset Nested
open scoped ComplexConjugate

theorem off_four (k : Fin 7) (B : Occupation) (h : B.card ≠ 4) : basis k.succ B = 0 := by
  have hn : B ≠ seed k.succ := by rintro rfl; exact h (side_size k false)
  have hc : B ≠ (seed k.succ)ᶜ := by rintro rfl; exact h (side_size k true)
  simp [basis,hn,hc]

theorem restrict_four (x : Fin 8 → ℂ) (hx : x 0 = 0) :
    encode basis x = embed (encode four fun k => x k.succ) := by
  funext B
  rw [encode,Fin.sum_univ_succ,hx,zero_mul,zero_add,embed]
  split
  · rfl
  · rename_i h
    simp only [off_four _ _ h, mul_zero,sum_const_zero]

theorem intersection_proof (v : State) :
    Stabilized v ∧ WeightFour v ↔ ∃ x, v = embed (encode four x) := by
  rw [full_space_proof]
  constructor
  · rintro ⟨⟨x,rfl⟩,wt⟩
    have ht : encode basis x (side 0 false) = 0 := by
      by_contra hn
      have h := wt _ hn
      exact (by decide : (side 0 false).card ≠ 4) h
    rw [encoded_side] at ht
    exact ⟨_,restrict_four x ((mul_eq_zero.mp ht).resolve_right (by simp [scale]))⟩
  · rintro ⟨x,rfl⟩
    refine ⟨⟨Fin.cases 0 x,?_⟩,?_⟩
    · simpa using (restrict_four (Fin.cases 0 x) rfl).symm
    · intro B h
      by_contra hn
      exact h (by simp [embed,hn])

theorem plane_eq (k : Fin 7) (B : Occupation) :
    Affine.planes k B ↔ B = seed k.succ ∨ B = (seed k.succ)ᶜ := by
  have hc := Affine.binary_planes.2.2.1 k
  change (∃ a, B = Affine.level Affine.binary k a) ↔ _
  have hs : seed k.succ = Affine.level Affine.binary k 0 := rfl
  rw [hs]
  constructor
  · rintro ⟨a,rfl⟩
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr hc
  · rintro (e | e)
    · exact ⟨0,e⟩
    · exact ⟨1,e.trans hc.symm⟩

theorem plane_words_proof : Orth four ∧ Corrects (Nested.splitLoss 8 4 1 true) four ∧
    ∃ D : Design 8 4 1 7, Affine.Linked Affine.planes D ∧ four = word D (fun _ => 1) := by
  obtain ⟨D,link,h⟩ := Affine.eight_modes.1
  have eq : four = word D (fun _ => 1) := by
    funext k B
    have cnt := class_count D k
    norm_num [Nat.choose] at cnt
    have size : (classBlocks D k).card = 2 := by omega
    simp only [four,basis,word,link k B,plane_eq,size,one_mul]
  have loss := (h true).1
  rw [← eq] at loss
  exact ⟨loss.1,loss,D,link,eq⟩

end ParticleLoss.Majorana
