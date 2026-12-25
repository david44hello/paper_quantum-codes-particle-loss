/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Thirteen.Sound
import Mathlib.Tactic

/-! # Masks for finite sets of points and unordered pairs -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Thirteen
open Finset Families Hanani
variable {K : ℕ} {D : Blocks 13 K} {r : Fin K}

def flags {α : Type} (A : Finset α) (f : α → ℕ) : ℕ :=
  A.fold (· ||| ·) 0 (fun a => 2 ^ f a)

theorem flags_test {α : Type} (A : Finset α) (f : α → ℕ) (n : ℕ) :
    (flags A f).testBit n = true ↔ ∃ a ∈ A, f a = n := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [flags]
  | @insert a A ha ih =>
    unfold flags at *
    simp only [fold_insert ha, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, mem_insert]
    grind

theorem overlap (x y : ℕ) :
    x &&& y ≠ 0 ↔ ∃ n, x.testBit n = true ∧ y.testBit n = true := by
  constructor
  · intro hn
    by_contra! h
    apply hn
    apply Nat.eq_of_testBit_eq
    intro n
    simp only [Nat.testBit_and,Nat.zero_testBit]
    cases hx : x.testBit n
    · rfl
    · simp [h n hx]
  · rintro ⟨n,hx,hy⟩ he
    have := congrArg (fun a : ℕ => a.testBit n) he
    simp [hx,hy] at this

def vertices (A : Finset Point) : ℕ := flags A Fin.val

def joins (A : Finset Point) : ℕ :=
  flags ((A ×ˢ A).filter fun p => p.1 < p.2) (fun p => 13*p.1.val+p.2.val)

def code (A : Finset Point) : Tile := (joins A,vertices A)

theorem vertices_test (A : Finset Point) (n : ℕ) :
    (vertices A).testBit n = true ↔ ∃ a ∈ A, a.val = n :=
  flags_test _ _ _

theorem joins_test (A : Finset Point) (n : ℕ) :
    (joins A).testBit n = true ↔ ∃ i ∈ A, ∃ j ∈ A, i < j ∧ 13*i.val+j.val = n := by
  simp only [joins,flags_test,Prod.exists,mem_filter,mem_product]
  grind

theorem vertex_union (A B : Finset Point) :
    vertices (A ∪ B) = vertices A ||| vertices B := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Bool.eq_iff_iff, Nat.testBit_or, Bool.or_eq_true,vertices_test,vertices_test,vertices_test]
  simp only [mem_union]
  grind

theorem vertex_disjoint {A B : Finset Point} (h : Disjoint A B) :
    vertices A &&& vertices B = 0 := by
  by_contra hn
  obtain ⟨n,ha,hb⟩ := (overlap _ _).mp hn
  obtain ⟨i,hi,rfl⟩ := (vertices_test A n).mp ha
  obtain ⟨j,hj,e⟩ := (vertices_test B _).mp hb
  exact disjoint_left.mp h hi (Fin.ext e ▸ hj)

theorem vertex_inj : Function.Injective vertices := by
  intro A B he
  ext i
  have h : (vertices A).testBit i.val = true ↔ (vertices B).testBit i.val = true := by rw [he]
  simpa only [vertices_test, Fin.val_inj, exists_eq_right] using h

theorem tile_eq {i j k : Point} (hi : i < j) (hj : j < k) :
    code {i,j,k} = tile i j k := by
  have hik := hi.trans hj
  refine Prod.ext ?_ ?_ <;> apply Nat.eq_of_testBit_eq <;> intro n
  · rw [Bool.eq_iff_iff]
    simp only [code, tile,edge, joins_test,mem_insert,mem_singleton,
      Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
    grind
  · rw [Bool.eq_iff_iff]
    simp only [code, tile, vertices_test,mem_insert,mem_singleton,
      Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
    grind

theorem covers_edge {i j : Point} {A : Finset Point}
    (hi : i ∈ A) (hj : j ∈ A) (lt : i < j) : (code A).1 &&& edge i j ≠ 0 := by
  exact (overlap _ _).mpr ⟨_,(joins_test A _).mpr ⟨i,hi,j,hj,lt,rfl⟩,Nat.testBit_two_pow_self⟩

theorem shared_pair {A B : Finset Point} (meet : (code A).1 &&& (code B).1 ≠ 0) :
    ∃ i ∈ A, ∃ j ∈ A, i < j ∧ i ∈ B ∧ j ∈ B := by
  obtain ⟨n,ha,hb⟩ := (overlap _ _).mp meet
  obtain ⟨i,hi,j,hj,lt,he⟩ := (joins_test A n).mp ha
  obtain ⟨a,hm,b,hn,_,hf⟩ := (joins_test B n).mp hb
  have eq : i = a := by
    apply Fin.ext
    have hi' : i.val ≤ a.val := by omega
    have ha' : a.val ≤ i.val := by omega
    exact le_antisymm hi' ha'
  have eq' : j = b := by rw [eq] at he; apply Fin.ext; omega
  exact ⟨i,hi,j,hj,lt,eq.symm ▸ hm,eq'.symm ▸ hn⟩

end ParticleLoss.Thirteen
