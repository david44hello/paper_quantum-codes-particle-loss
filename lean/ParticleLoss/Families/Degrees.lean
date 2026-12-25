/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Families.Model
import Mathlib.Tactic

/-! # Point degrees from the derived designs -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Families
open Finset ParticleLoss.Boson ParticleLoss.Equality
open scoped ComplexConjugate
variable {q N K L : ℕ}

variable {D : Blocks q K} {b t : ℕ}

/-- Delete a specified point from each block through it. The remaining
t-subsets partition all t-subsets of the other q−1 modes. -/
theorem degree_count (pack : Packing D) (s : Steiner D b (t+1)) (i : Fin q) :
    degree D b i * (b-1).choose t = (q-1).choose t := by
  classical
  let F := univ.filter (Through D b i)
  let block := fun k => if h : Through D b i k then h.choose else ∅
  let pieces := fun k => ((block k).erase i).powersetCard t
  have spec (k) (hk : k ∈ F) : D k (block k) ∧ (block k).card = b ∧ i ∈ block k := by
    have hb : Through D b i k := (mem_filter.mp hk).2
    simp only [block, dite_eq_left hb]
    exact hb.choose_spec
  have inc {k} (hk : k ∈ F) {A} (ha : A ∈ pieces k) :
      D k (block k) ∧ (block k).card = b ∧ insert i A ⊆ block k := by
    obtain ⟨hd,hs,hi⟩ := spec k hk
    exact ⟨hd,hs,insert_subset hi ((mem_powersetCard.mp ha).1.trans (erase_subset _ _))⟩
  have size {k A} (ha : A ∈ pieces k) : i ∉ A ∧ A.card = t := by
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
    exact ⟨fun hi => notMem_erase _ _ (hs hi),hc⟩
  have disj : (F : Set (Fin K)).PairwiseDisjoint pieces := by
    intro k hk l hl ne
    apply disjoint_left.mpr
    intro A ha hu
    have hs : (insert i A).card = t+1 := by
      rw [card_insert_of_notMem (size ha).1, (size ha).2]
    have eq : (k,block k) = (l,block l) :=
      (s _ hs).unique (inc hk ha) (inc hl hu)
    exact ne (congrArg Prod.fst eq)
  have cover : F.biUnion pieces = (univ.erase i).powersetCard t := by
    ext A
    rw [mem_biUnion,mem_powersetCard]
    constructor
    · rintro ⟨k,_,ha⟩
      exact ⟨fun a h => mem_erase.mpr ⟨(mem_erase.mp ((mem_powersetCard.mp ha).1 h)).1,
        mem_univ a⟩,(size ha).2⟩
    · rintro ⟨ha,hc⟩
      have ni : i ∉ A := fun hi => notMem_erase _ _ (ha hi)
      obtain ⟨⟨k,B⟩,hd,hb,hsub⟩ := (s (insert i A) (by rw [card_insert_of_notMem ni,hc])).exists
      have hi : i ∈ B := hsub (mem_insert_self i A)
      have hk : k ∈ F := mem_filter.mpr ⟨mem_univ _,B,hd,hb,hi⟩
      have hEq := pack k (block k) B (spec k hk).1 hd i (spec k hk).2.2 hi
      refine ⟨k,hk,mem_powersetCard.mpr ⟨?_,hc⟩⟩
      intro x hx
      rw [hEq]
      exact mem_erase.mpr ⟨(mem_erase.mp (ha hx)).1,hsub (mem_insert_of_mem hx)⟩
  have count := congrArg Finset.card cover
  rw [card_biUnion disj, card_powersetCard, card_erase_of_mem (mem_univ i),
    card_univ, Fintype.card_fin] at count
  rw [← count]
  exact (sum_const_nat (m := (b-1).choose t) (s := F) (f := fun k => (pieces k).card)
    (by
      intro k hk
      unfold pieces
      rw [card_powersetCard, card_erase_of_mem (spec k hk).2.2, (spec k hk).2.1])).symm

theorem triple_degree (d : Uniform D 3 2) (i : Fin q) : 2 * degree D 3 i = q-1 := by
  simpa [mul_comm] using degree_count (t := 1) d.packing d.steiner i

theorem missed_once (d : Uniform D 3 2) (classes : 2*K = q+1) (i : Fin q) :
    ∃! k, ¬ Through D 3 i k := by
  classical
  rw [Fintype.existsUnique_iff_card_one]
  have split := card_filter_add_card_filter_not (s := univ) (Through D 3 i)
  rw [card_univ, Fintype.card_fin] at split
  have deg := triple_degree d i
  unfold degree at deg
  omega

theorem augmented_degrees (d : Augmented D) (i : Fin q) :
    3 * degree D 4 i = (q-1).choose 2 ∧ degree D 2 i = q-1 ∧
      K = degree D 4 i + degree D 2 i := by
  classical
  refine ⟨?_,?_,?_⟩
  · have num : (4-1 : ℕ).choose 2 = 3 := by decide
    rw [mul_comm, ← num]
    exact degree_count d.packing d.quads i
  · simpa using degree_count (t := 1) d.packing d.pairs i
  · have compl (k) : (¬ Through D 4 i k) ↔ Through D 2 i k := by
      constructor
      · intro no
        obtain ⟨B,hb,hi⟩ := d.full k i
        exact ⟨B,hb,(d.size k B hb).resolve_left (fun hc => no ⟨B,hb,hc,hi⟩),hi⟩
      · rintro ⟨B,hb,h2,hi⟩ ⟨C,hc,h4,hj⟩
        have eq := d.packing k B C hb hc i hi hj
        rw [eq,h4] at h2
        contradiction
    have e := card_filter_add_card_filter_not (s := univ) (Through D 4 i)
    simp only [compl, card_univ, Fintype.card_fin] at e
    exact e.symm

end ParticleLoss.Families
