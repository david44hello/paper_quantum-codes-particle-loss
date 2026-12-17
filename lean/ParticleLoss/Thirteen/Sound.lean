/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Thirteen.Search
import Mathlib.Tactic

/-! # Branching on a pair preserves every possible design -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Thirteen
open Finset Families Hanani
variable {K : ℕ} {D : Blocks 13 K} {r : Fin K}

/-- P is any collection of true triples. It is safe for the
candidate list and even the final list to contain extra triples. -/
def LinearFamily (P : Tile → Prop) : Prop :=
  ∀ x y, P x → P y → x.1 &&& y.1 ≠ 0 → x = y

def Available (P : Tile → Prop) (todo : List ℕ) (pool : List Tile) : Prop :=
  ∀ e ∈ todo, ∃ x ∈ pool, P x ∧ x.1 &&& e ≠ 0

def Retained (P : Tile → Prop) (pool : List Tile) (taken : List ℕ) : Prop :=
  ∀ x, P x → x ∈ pool ∨ x.2 ∈ taken

variable {P : Tile → Prop} {pool : List Tile} {taken es : List ℕ} {e : ℕ} {x : Tile}

theorem preserve_pairs (lin : LinearFamily P) (ok : Available P (e::es) pool) (hx : P x) :
    Available P (es.filter fun p => x.1 &&& p == 0)
      (pool.filter fun y => x.1 &&& y.1 == 0) := by
  intro p hp
  obtain ⟨hm,he⟩ := List.mem_filter.mp hp
  obtain ⟨y,hy,py,meet⟩ := ok p (List.mem_cons_of_mem _ hm)
  refine ⟨y,List.mem_filter.mpr ⟨hy,?_⟩,py,meet⟩
  apply beq_iff_eq.mpr
  by_contra hn
  obtain rfl := lin x y hx py hn
  exact meet (beq_iff_eq.mp he)

theorem preserve_blocks (lin : LinearFamily P) (ok : Retained P pool taken) (hx : P x) :
    Retained P (pool.filter fun y => x.1 &&& y.1 == 0) (x.2::taken) := by
  intro y py
  rcases ok y py with hy | hy
  · by_cases h : x.1 &&& y.1 = 0
    · exact Or.inl (List.mem_filter.mpr ⟨hy,beq_iff_eq.mpr h⟩)
    · obtain rfl := lin x y hx py h
      exact Or.inr (List.mem_cons_self ..)
  · exact Or.inr (List.mem_cons_of_mem _ hy)

theorem checked (lin : LinearFamily P) (n : ℕ) (ok : Available P es pool)
    (keep : Retained P pool taken) (h : check n es pool taken = true) :
    ∃ L : List ℕ, (∀ y, P y → y.2 ∈ L) ∧ few L = true := by
  have finish (S : List Tile) (T : List ℕ) (hs : Retained P S T) :
      ∀ y, P y → y.2 ∈ T ++ S.map Prod.snd := by
    intro y py
    exact List.mem_append.mpr ((hs y py).symm.imp_right (List.mem_map_of_mem (f := Prod.snd)))
  induction n generalizing es pool taken with
  | zero => exact ⟨_,finish pool taken keep,h⟩
  | succ n ih =>
    cases es with
    | nil => exact ⟨_,finish pool taken keep,h⟩
    | cons e es =>
      obtain ⟨y,hy,py,hit⟩ := ok e (List.mem_cons_self ..)
      rw [check] at h
      have branch := List.all_eq_true.mp h y hy
      rw [Bool.or_eq_true, beq_iff_eq] at branch
      exact ih (preserve_pairs lin ok py) (preserve_blocks lin keep py)
        (branch.resolve_left hit)

end ParticleLoss.Thirteen
