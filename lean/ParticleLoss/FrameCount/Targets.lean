/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FrameCount.Model
public import ParticleLoss.SlotCount.Statements
public import ParticleLoss.Tripling.Statements
import Mathlib.Tactic

/-! # Counting marked targets inside the groups -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FrameCount
open Finset ParticleLoss.StemGlue ParticleLoss.Tripling ParticleLoss.SlotCount
variable {V : Type} {n : ℕ}

open scoped Classical

def bit (p : Prop) : ℕ := if p then 1 else 0

theorem as_sum [Fintype V] (p : V → Prop) :
    Nat.card {v : V // p v} = ∑ v, bit (p v) := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [bit]

theorem subsets [Fintype V] (X : Finset V) (k : ℕ) :
    (∑ A : Subsets V k, bit (A.val ⊆ X)) = X.card.choose k := by
  rw [← as_sum]
  let e : {A : Subsets V k // A.val ⊆ X} ≃ ↥(X.powersetCard k) :=
    { toFun := fun A => ⟨A.val.val,mem_powersetCard.mpr ⟨A.property,A.val.property⟩⟩
      invFun := fun B => ⟨⟨B.val,(mem_powersetCard.mp B.property).2⟩,
        (mem_powersetCard.mp B.property).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,card_powersetCard]

/-- Count all triples and marked pairs confined to a specified subset. -/
theorem confined [Fintype V] (X : Finset V) :
    Nat.card {p : Target V // points p ⊆ X} = weight X.card := by
  rw [as_sum,Fintype.sum_sum_type,Fintype.sum_sigma]
  have ht (A : Subsets V 2) : (∑ x : ↥A.val,
      bit (points (V := V) (.inr ⟨A,x⟩) ⊆ X)) = 2 * bit (A.val ⊆ X) := by
    simp only [points,sum_const,card_univ,Fintype.card_coe,A.property,smul_eq_mul]
  simp_rw [ht]
  rw [← mul_sum,subsets]
  change (∑ A : Subsets V 3, bit (A.val ⊆ X)) + _ = _
  rw [subsets,weight]

theorem piece_card (i : Tripling.Group) :
    (piece (Position n) i).card = width n + 2 := by
  rw [piece,card_disjSum,card_map,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin,add_comm]

theorem ground_card (n : ℕ) : Fintype.card (Ground n) = 3*width n+2 := by
  change Fintype.card (Fin 2 ⊕ (Fin 3 × Fin (width n))) = _
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,add_comm]

theorem correction (A : Finset (Ground n)) :
    bit (external A) + (∑ i : Tripling.Group, bit (A ⊆ piece (Position n) i)) =
      1 + 2*bit (A ⊆ stem (Position n)) := by
  have hs := shared (Position n)
  by_cases h : A ⊆ stem (Position n)
  · have hi (i) := h.trans (hs.common i)
    have hne : ¬ external A := fun he => he ⟨0,hi 0⟩
    simp [bit,h,hne,hi,Tripling.Group]
  obtain ⟨x,hx,hne⟩ := not_subset.mp h
  by_cases ha : Inside (piece (Position n)) A
  · have he : ¬ external A := fun hn => hn ha
    obtain ⟨i,hi⟩ := ha
    rw [sum_eq_single i]
    · simp [bit,he,h,hi]
    · intro j _ hji
      have hj : ¬ A ⊆ piece (Position n) j :=
        fun sub => hji ((hs.unique _ hne).unique (sub hx) (hi hx))
      simp [bit,hj]
    · simp
  · have he : external A := ha
    have hi (i) : ¬ A ⊆ piece (Position n) i := fun sub => ha ⟨i,sub⟩
    simp [bit,h,he,hi]

/-- The common stem contributes two marked targets in each piece. -/
theorem required (n : ℕ) :
    Nat.card {p : Target (Ground n) // external (points p)} + 3*weight (width n+2) =
      weight (3*width n+2) + 4 := by
  have h : (∑ p : Target (Ground n), (bit (external (points p)) +
    ∑ i : Tripling.Group, bit (points p ⊆ piece (Position n) i))) =
    (∑ p : Target (Ground n), (1 + 2*bit (points p ⊆ stem (Position n)))) :=
    sum_congr rfl (fun p _ => correction (points p))
  rw [sum_add_distrib,sum_add_distrib,sum_comm,
    ← mul_sum,sum_const,card_univ,smul_eq_mul,mul_one,SlotCount.count,ground_card] at h
  have hp (i : Tripling.Group) :
      (∑ p : Target (Ground n), bit (points p ⊆ piece (Position n) i)) = weight (width n+2) := by
    rw [← as_sum,confined,piece_card]
  simp_rw [hp] at h
  rw [sum_const,card_univ,smul_eq_mul,← as_sum,← as_sum,confined,(shared _).two] at h
  exact h

end ParticleLoss.FrameCount
