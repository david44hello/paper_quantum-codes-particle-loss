/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.EvenPattern.Coverage
import Mathlib.Tactic

/-! # Partitions of all points and of the complement of a piece -/
@[expose] public section
noncomputable section

namespace ParticleLoss.EvenPattern
open Finset ParticleLoss.EvenJoin ParticleLoss.SlotCount
open ParticleLoss.FrameTests (Partitions listed)
open ParticleLoss.ShiftParity (shift total)
variable {n : Shape}

open ParticleLoss.FrameTests (arrange)

theorem neighbors : ∀ i j : Fin 3, i ≠ j → j = i+1 ∨ j = i+2 := by decide

theorem orient : ∀ i j : Fin 3, i ≠ j → j = i+1 ∨ i = j+1 := by decide

theorem odd_listed (D : Data n) (t : FullRow n) {i j : Fin 3} (hne : i ≠ j) (k : Fin n.k) :
    pattern D (.inr t) (oddBlock D t i j k) := by
  rcases orient _ _ hne with rfl | rfl
  · exact ⟨.inr (.inr (.inl (i,k))),rfl⟩
  · exact ⟨.inr (.inr (.inl (j,k))),union_comm _ _⟩

theorem pair_listed (D : Data n) (t : FullRow n) {i j : Fin 3} (hne : i ≠ j) :
    pattern D (.inr t) (pairBlock D t i j) := by
  rcases orient _ _ hne with rfl | rfl
  · exact ⟨.inr (.inr (.inr i)),rfl⟩
  · exact ⟨.inr (.inr (.inr j)),pair_comm _ _⟩

theorem companion_mem (D : Data n) (t : FullRow n) {i j : Fin 3} (hne : i ≠ j)
    (k : Double n) : put t j (D.companion i k j) ∈ doubleBlock D t i k := by
  apply mem_union_right
  rcases neighbors _ _ hne with rfl | rfl <;> simp

def capacity : Tag n → ℕ
  | .inr (.inr (.inr _)) => 2
  | _ => 4

theorem capacity_sum (n : Shape) : ∑ k : Tag n, capacity k = 3*width n+stem n := by
  change (∑ k : Fin (stem n) ⊕ (Fin 3 × Fin (2*n.k+1)) ⊕
    (Fin 3 × Fin n.k) ⊕ Fin 3, capacity (n := n) k) = _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [capacity,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul]
  unfold width stem
  omega

theorem full_size (D : Data n) (h : Good D) (t : FullRow n) (k : Tag n) :
    (fullCell D t k).card ≤ capacity k := by
  rcases k with a | ⟨i,k⟩ | ⟨i,k⟩ | i
  · refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact card_image_le.trans (by simp)
  · exact (card_union_le _ _).trans
      (Nat.add_le_add (card_image_le.trans (h.doubles i k)) card_le_two)
  · exact (card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans (h.odds _ _ _)) (card_image_le.trans (h.odds _ _ _)))
  · exact card_le_two

theorem select_side (t : FullRow n) (i : Fin 3) (u : Fin 2) :
    ∃ j, i ≠ j ∧ side t i j = u := by
  have all : ∀ a b c : Fin 2, a ≠ b → a = c ∨ b = c := by decide
  rcases all _ _ u (split_lists t i) with he | he
  · exact ⟨i+1,(show ∀ a : Fin 3, a ≠ a+1 by decide) i,he⟩
  · exact ⟨i+2,(show ∀ a : Fin 3, a ≠ a+2 by decide) i,he⟩

theorem used (D : Data n) (h : Good D) (t : FullRow n) (i : Fin 3) (x : Position n) :
    ∃ k, put t i x ∈ fullCell D t k := by
  rcases h.full i x with ⟨a,rfl⟩ | ⟨k,hk⟩ | ⟨j,hne,k,rfl⟩ | ⟨u,k,hk⟩ | ⟨j,hne,rfl⟩
  · exact ⟨.inl a,mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))⟩
  · exact ⟨.inr (.inl (i,k)),mem_union_left _ (mem_image_of_mem _ hk)⟩
  · exact ⟨.inr (.inl (j,k)),companion_mem D t hne k⟩
  · obtain ⟨j,hne,rfl⟩ := select_side t i u
    obtain ⟨a,ha⟩ := odd_listed D t hne k
    exact ⟨a,by rw [ha]; exact mem_union_left _ (mem_image_of_mem _ hk)⟩
  · obtain ⟨a,ha⟩ := pair_listed D t hne.symm
    exact ⟨a,by rw [ha]; exact mem_insert_self _ _⟩

/-- The translates cover the full point set once per row. -/
theorem full_rows {n : Shape} (D : Data n) (h : Good D) (t : FullRow n) :
    Partitions (active (.inr t)) (pattern D (.inr t)) := by
  apply arrange _ _ capacity _ (full_size D h t)
  · rw [capacity_sum,active,card_compl,ground_card]
    simp [StemGlue.hole]
  · rintro (a|⟨i,x⟩) _
    · exact ⟨.inl a,mem_insert_self _ _⟩
    · simpa only [put,sub_add_cancel,pt] using used D h t i (x-shift t i)
  · rintro (a|a|a|a) <;> simp [capacity]

/-- For a partial row the residual factors cover exactly two groups. -/
theorem partial_rows {n : Shape} (D : Data n) (h : Good D) (i : Fin 3) (p : Partial n) :
    Partitions (active (.inl (i,p))) (pattern D (.inl (i,p))) := by
  obtain ⟨f,s⟩ := p
  apply arrange _ _ (fun _ => 4) (fun _ => .inl rfl)
  · intro k
    exact (card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans (h.factors _ _ _)) (card_image_le.trans (h.factors _ _ _)))
  · rw [sum_const,card_univ,smul_eq_mul,active,card_compl,ground_card,StemGlue.hole,piece_card]
    change Fintype.card (Fin (6*n.k+n.h+4)) * 4 = _
    rw [Fintype.card_fin,width,stem]
    omega
  · intro x hx
    have hn : x ∉ piece n i := mem_compl.mp hx
    rcases x with a|⟨j,x⟩
    · exact (hn (inl_mem_disjSum.mpr (mem_univ _))).elim
    have ne := mt (belongs i j x).mpr hn
    obtain ⟨k,hk⟩ := h.partials j f x
    rcases neighbors i j ne with rfl | rfl
    · exact ⟨k,mem_union_left _ (mem_image_of_mem _ hk)⟩
    · refine ⟨k-s,?_⟩
      rw [partialCell,sub_add_cancel]
      exact mem_union_right _ (mem_image_of_mem _ hk)

end ParticleLoss.EvenPattern
