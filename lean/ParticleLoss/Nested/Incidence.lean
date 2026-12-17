/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Nested.Model
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Nested
open Finset
open scoped ComplexConjugate

variable {q N t K : ℕ}

theorem sector_card (q m : ℕ) : Fintype.card (Sector q m) = q.choose m := by
  simp [Sector]

theorem parent_spec (D : Design q N t K) (k : Fin K) (T : Sector q t) :
    D.color (parent D k T) = some k ∧ T.val ⊆ (parent D k T).val :=
  (D.local_unique k T).choose_spec.1

theorem owner_spec (D : Design q N t K) (Y : Sector q (N-t)) :
    D.color (owner D Y).2 = some (owner D Y).1 ∧ Y.val ⊆ (owner D Y).2.val :=
  (D.global_unique Y).choose_spec.1

theorem parent_mem (D : Design q N t K) (k : Fin K) (T : Sector q t) :
    parent D k T ∈ blocks D := by
  simp [blocks, (parent_spec D k T).1]

theorem survivor_union (D : Design q N t K) (k : Fin K) (T : Sector q t) :
    (survivor D k T).val ∪ T.val = (parent D k T).val :=
  sdiff_union_of_subset (parent_spec D k T).2

theorem lookup_survivor (D : Design q N t K) (k : Fin K) (T : Sector q t) :
    lookup D (survivor D k T) = (k, T) := by
  have ho : owner D (survivor D k T) = (k, parent D k T) :=
    ((D.global_unique (survivor D k T)).choose_spec.2 (k, parent D k T)
      ⟨(parent_spec D k T).1, sdiff_subset⟩).symm
  apply Prod.ext
  · change (owner D (survivor D k T)).1 = k
    rw [ho]
  · apply Subtype.ext
    change (owner D (survivor D k T)).2.val \ (survivor D k T).val = T.val
    rw [ho]
    exact Finset.sdiff_sdiff_eq_self (parent_spec D k T).2

theorem survivor_lookup (D : Design q N t K) (Y : Sector q (N-t)) :
    survivor D (lookup D Y).1 (lookup D Y).2 = Y := by
  have hp : parent D (lookup D Y).1 (lookup D Y).2 = (owner D Y).2 :=
    ((D.local_unique (lookup D Y).1 (lookup D Y).2).choose_spec.2 (owner D Y).2
      ⟨(owner_spec D Y).1, sdiff_subset⟩).symm
  apply Subtype.ext
  change (parent D (lookup D Y).1 (lookup D Y).2).val \ (lookup D Y).2.val = Y.val
  rw [hp]
  exact Finset.sdiff_sdiff_eq_self (owner_spec D Y).2

def survivorEquiv (D : Design q N t K) : (Fin K × Sector q t) ≃ Sector q (N-t) where
  toFun p := survivor D p.1 p.2
  invFun := lookup D
  left_inv p := lookup_survivor D p.1 p.2
  right_inv := survivor_lookup D

theorem survivor_eq_iff (D : Design q N t K) (k l : Fin K) (T S : Sector q t) :
    survivor D k T = survivor D l S ↔ k = l ∧ T = S := by
  change survivorEquiv D (k,T) = survivorEquiv D (l,S) ↔ _
  rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]

/-- Count incidences by disjoint union of the r-subsets of the blocks. -/
theorem flag_count {r : ℕ} (F : Finset (Sector q N))
    (hF : ∀ T : Sector q r, ∃! B, B ∈ F ∧ T.val ⊆ B.val) :
    F.card * N.choose r = q.choose r := by
  let pieces := fun B : Sector q N => B.val.powersetCard r
  have hdisj : (F : Set (Sector q N)).PairwiseDisjoint pieces := by
    intro B hB C hC hne
    refine disjoint_left.mpr fun T hT hU => hne ?_
    obtain ⟨hTB, hc⟩ := mem_powersetCard.mp hT
    exact (hF ⟨T,hc⟩).unique ⟨hB,hTB⟩ ⟨hC,(mem_powersetCard.mp hU).1⟩
  have hcover : F.biUnion pieces = (univ : Finset (Fin q)).powersetCard r := by
    ext T
    rw [mem_biUnion, mem_powersetCard_univ]
    constructor
    · rintro ⟨B, _, h⟩
      exact (mem_powersetCard.mp h).2
    · intro h
      obtain ⟨B, hB, hTB⟩ := (hF ⟨T,h⟩).exists
      exact ⟨B, hB, mem_powersetCard.mpr ⟨hTB,h⟩⟩
  have hc := congrArg Finset.card hcover
  rw [card_biUnion hdisj, card_powersetCard, card_univ, Fintype.card_fin] at hc
  rw [← hc, sum_const_nat (m := N.choose r) (by
    intro B _
    exact (card_powersetCard r B.val).trans (by rw [B.property]))]

theorem outer_unique (D : Design q N t K) (Y : Sector q (N-t)) :
    ∃! B, B ∈ blocks D ∧ Y.val ⊆ B.val := by
  have h := owner_spec D Y
  refine ⟨(owner D Y).2, ⟨by simp [blocks,h.1], h.2⟩, ?_⟩
  rintro B ⟨hB, hY⟩
  cases hc : D.color B with
  | none => simp [blocks, hc] at hB
  | some k =>
    exact congrArg Prod.snd ((D.global_unique Y).choose_spec.2 (k,B) ⟨hc,hY⟩)

theorem full_block_proof (ht : 1 ≤ t) (hh : 2*t ≤ N) : Nonempty (Design N N t 1) := by
  let B : Sector N N := ⟨univ, by simp⟩
  have onlyB (C : Sector N N) : C = B := by
    apply Subtype.ext
    exact eq_univ_of_card C.val (by simp [C.property])
  refine ⟨⟨le_rfl, ht, hh, fun _ => some 0, ?_, ?_⟩⟩
  · intro k T
    exact ⟨B, ⟨congrArg some (Subsingleton.elim _ _), subset_univ _⟩, fun C _ => onlyB C⟩
  · intro Y
    exact ⟨(0,B), ⟨rfl, subset_univ _⟩, fun p _ => Prod.ext (Subsingleton.elim _ _) (onlyB _)⟩

theorem class_count_proof (D : Design q N t K) (k : Fin K) :
    (classBlocks D k).card * N.choose t = q.choose t := by
  apply flag_count
  intro T
  simpa only [classBlocks, mem_filter, mem_univ, true_and] using D.local_unique k T

theorem total_count_proof (D : Design q N t K) :
    (blocks D).card * N.choose t = q.choose (N-t) := by
  have h := flag_count (blocks D) (outer_unique D)
  rwa [Nat.choose_symm (show t ≤ N by have := D.half; omega)] at h

theorem inverse_lookup_proof (D : Design q N t K) :
    (∀ k T, lookup D (survivor D k T) = (k,T)) ∧
    ∀ Y, survivor D (lookup D Y).1 (lookup D Y).2 = Y := by
  exact ⟨lookup_survivor D, survivor_lookup D⟩

theorem dimension_proof (D : Design q N t K) :
    0 < K ∧ 0 < q.choose t ∧ K * q.choose t = q.choose (N-t) := by
  have h : K * q.choose t = q.choose (N-t) := by
    simpa only [Fintype.card_prod, Fintype.card_fin, sector_card] using
      Fintype.card_congr (survivorEquiv D)
  have hp := Nat.choose_pos (show N-t ≤ q by have := D.modes; omega)
  rw [← h] at hp
  exact ⟨Nat.pos_of_mul_pos_right hp, Nat.pos_of_mul_pos_left hp, h⟩

theorem separation_proof (D : Design q N t K) {B C : Sector q N}
    (hB : B ∈ blocks D) (hC : C ∈ blocks D) (h : B ≠ C) :
    (B.val ∩ C.val).card < N-t ∧ t+1 ≤ (B.val \ C.val).card := by
  have hi : (B.val ∩ C.val).card < N-t := by
    by_contra! hle
    obtain ⟨Y, hY, hc⟩ := exists_subset_card_eq hle
    exact h ((outer_unique D ⟨Y,hc⟩).unique ⟨hB, hY.trans inter_subset_left⟩
      ⟨hC, hY.trans inter_subset_right⟩)
  refine ⟨hi, ?_⟩
  rw [card_sdiff, inter_comm, B.property]
  omega

end ParticleLoss.Nested
