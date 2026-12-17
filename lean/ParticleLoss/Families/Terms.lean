/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Families.Degrees
public import ParticleLoss.Families.Labelling
import Mathlib.Tactic

/-! # Occupations on a single block -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Families
open Finset ParticleLoss.Boson ParticleLoss.Equality
open scoped ComplexConjugate
variable {q N K L : ℕ}

variable {D : Blocks q K} {b : ℕ}

def Regular (N : ℕ) (X : Multiset (Fin q)) : Prop :=
  X.card = N ∧ ∀ i ∈ X, X.toFinset.card * X.count i = N

theorem square_regular (B : Finset (Fin q)) (hc : B.card = b) : Regular b B.val := by
  refine ⟨hc,?_⟩
  intro i hi
  rw [val_toFinset, Multiset.count_eq_one_of_mem B.nodup hi, mul_one, hc]

theorem pure_regular (i : Fin q) (hb : 0 < b) : Regular b (Multiset.replicate b i) := by
  refine ⟨Multiset.card_replicate _ _,?_⟩
  intro j hj
  obtain rfl := (Multiset.mem_replicate.mp hj).2
  rw [Multiset.count_replicate_self, Multiset.toFinset_replicate]
  simp [hb.ne']

theorem doubled_regular (B : Finset (Fin q)) (hc : B.card = 2) :
    Regular 4 (B.val + B.val) := by
  constructor
  · rw [Multiset.card_add, show B.val.card = 2 from hc]
  intro i hi
  have mem : i ∈ B.val := by simpa using hi
  rw [Multiset.toFinset_add, val_toFinset, union_idempotent, Multiset.count_add,
    Multiset.count_eq_one_of_mem B.nodup mem, hc]

/-- A square-free survivor completes to its parent by adding one mode. -/
theorem square_parent {t : ℕ} (d : Steiner D (t+1) t) (Y : Multiset (Fin q))
    (hc : Y.card = t) (hn : Y.Nodup) :
    ∃ (k : Fin K) (i : Fin q) (B : Finset (Fin q)), D k B ∧ B.card = t+1 ∧ Y + {i} = B.val := by
  let A : Finset (Fin q) := ⟨Y,hn⟩
  obtain ⟨⟨k,B⟩,hd,hb,hs⟩ := (d A hc).exists
  change B.card = t+1 at hb
  change A ⊆ B at hs
  have diff : (B \ A).card = 1 := by
    rw [card_sdiff_of_subset hs,hb,show A.card = t from hc]
    omega
  obtain ⟨i,hi⟩ := card_eq_one.mp diff
  have ni : i ∉ A := (mem_sdiff.mp (show i ∈ B \ A by simp [hi])).2
  have eq : insert i A = B := by
    rw [← singleton_union, ← hi, sdiff_union_of_subset hs]
  refine ⟨k,i,B,hd,hb,?_⟩
  rw [← eq,insert_val_of_notMem ni,add_comm,Multiset.singleton_add]

end ParticleLoss.Families
