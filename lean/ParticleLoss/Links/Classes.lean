/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Links.Boundary
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Links
open Finset Nested Progression Families Comparison
open scoped ComplexConjugate ComplexOrder
variable {q N t K : ℕ} {I A E S : Type}

open scoped Classical in
theorem through_count {D : Blocks q K} (pack : Packing D) (k : Fin K) (b : ℕ) :
    b * classSize D k b = (univ.filter fun i => Through D b i k).card := by
  classical
  let F := univ.filter fun B : Finset (Fin q) => D k B ∧ B.card = b
  have disj : (F : Set (Finset (Fin q))).PairwiseDisjoint id := by
    intro B hb C hc ne
    exact disjoint_left.mpr fun i hi hj => ne
      (pack k B C (mem_filter.mp hb).2.1 (mem_filter.mp hc).2.1 i hi hj)
  have he : F.biUnion id = univ.filter (fun i => Through D b i k) := by
    ext i
    rw [mem_biUnion, mem_filter]
    simp only [F, mem_filter, mem_univ, true_and, id_eq, and_assoc, Through]
  rw [← he, card_biUnion disj]
  have sizes : (∑ B ∈ F, (id B).card) = F.card * b :=
    sum_const_nat (m := b) fun _ hb => (mem_filter.mp hb).2.2
  rw [sizes, mul_comm]
  rfl

theorem triple_size_proof {D : Blocks q K} (d : Uniform D 3 2) (k : Fin K) :
    3 * classSize D k 3 + missed D k = q := by
  classical
  rw [through_count d.packing, missed, card_filter_add_card_filter_not, card_univ,
    Fintype.card_fin]

theorem mixed_size_proof {D : Blocks q K} (d : Augmented D) (k : Fin K) :
    4 * classSize D k 4 + 2 * classSize D k 2 = q := by
  classical
  have split (i : Fin q) : ¬ Through D 4 i k ↔ Through D 2 i k := by
    constructor
    · intro no
      obtain ⟨B,hb,hi⟩ := d.full k i
      exact ⟨B,hb,(d.size k B hb).resolve_left (fun he => no ⟨B,hb,he,hi⟩),hi⟩
    · rintro ⟨B,hb,h₂,hi⟩ ⟨C,hc,h₄,hj⟩
      have he := d.packing k B C hb hc i hi hj
      rw [he,h₄] at h₂
      contradiction
  rw [through_count d.packing, through_count d.packing]
  have h := card_filter_add_card_filter_not (s := univ) (fun i => Through D 4 i k)
  simpa only [split, card_univ, Fintype.card_fin] using h

end ParticleLoss.Links
