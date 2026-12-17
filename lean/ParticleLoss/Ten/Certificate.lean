/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Ten.Model
public import ParticleLoss.Families.Consequences
import Mathlib.Tactic

/-! # The incidence tests for an augmented resolution -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Ten
open Finset ParticleLoss.Families
variable {q K : ℕ}

theorem mem (u : Fin K → Fin q → ℕ) (k : Fin K) (x y : Fin q) :
    y ∈ cell u k x ↔ u k y = u k x := by simp [cell]

theorem containing {u : Fin K → Fin q → ℕ} {k B x}
    (h : classes u k B) (hx : x ∈ B) : B = cell u k x := by
  obtain ⟨y,rfl⟩ := h
  have he := (mem u k y x).mp hx
  ext z
  rw [mem,mem,he]

theorem unique (u : Fin K → Fin q → ℕ) (A : Finset (Fin q)) (x : Fin q) (hx : x ∈ A)
    (b : ℕ) (P : Fin K → Prop) [DecidablePred P] (count : (univ.filter P).card = 1)
    (hp : ∀ k, P k ↔ (cell u k x).card = b ∧ A ⊆ cell u k x) :
    ∃! p : Fin K × Finset (Fin q), classes u p.1 p.2 ∧ p.2.card = b ∧ A ⊆ p.2 := by
  obtain ⟨k,hk⟩ := card_eq_one.mp count
  have he (l : Fin K) : l = k ↔ (cell u l x).card = b ∧ A ⊆ cell u l x := by
    rw [← hp,← mem_singleton,← hk,mem_filter,and_iff_right (mem_univ _)]
  refine ⟨(k,cell u k x),⟨⟨x,rfl⟩,(he k).mp rfl⟩,?_⟩
  rintro ⟨l,B⟩ ⟨hl,hb,ha⟩
  have ht : B = cell u l x := containing hl (ha hx)
  subst B
  have h := (he l).mpr ⟨hb,ha⟩
  exact congrArg (fun j => (j,cell u j x)) h

/-- A table suffices when triples meet once and each pair meets
once in a cell of size two. -/
theorem certify (u : Fin K → Fin q → ℕ)
    (size : ∀ k x, (cell u k x).card = 4 ∨ (cell u k x).card = 2)
    (triples : ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
      (univ.filter fun k => u k y = u k x ∧ u k z = u k x).card = 1)
    (pairs : ∀ x y, x ≠ y →
      (univ.filter fun k => u k y = u k x ∧ (cell u k x).card = 2).card = 1) :
    Augmented (classes u) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro k _ ⟨x,rfl⟩
    exact size k x
  · exact fun _ _ _ h g _ a b => (containing h a).trans (containing g b).symm
  · exact fun k x => ⟨_,⟨x,rfl⟩,(mem u k x x).mpr rfl⟩
  · intro A ha
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp ha
    refine unique u _ x (by simp) 4 _ (triples x y z hxy hxz hyz) ?_
    intro k
    have he : ({x,y,z} : Finset (Fin q)) ⊆ cell u k x ↔
        u k y = u k x ∧ u k z = u k x := by simp [insert_subset_iff,mem]
    rw [← he]
    refine ⟨fun h => ⟨?_,h⟩,And.right⟩
    have hle := card_le_card h
    rw [ha] at hle
    exact (size k x).resolve_right (by omega)
  · intro A ha
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp ha
    refine unique u _ x (by simp) 2 _ (pairs x y hxy) ?_
    intro k
    simp [insert_subset_iff,mem,and_comm]

end ParticleLoss.Ten
