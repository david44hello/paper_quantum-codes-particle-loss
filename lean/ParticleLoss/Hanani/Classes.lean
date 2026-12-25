/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Hanani.Model
public import ParticleLoss.Links.Classes
public import ParticleLoss.Families.Cubic
import Mathlib.Tactic

/-! # Counting the points of the remaining partial parallel class -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Hanani
open Finset Families Links
variable {q K : ℕ} {D : Blocks q K} {r : Fin K}

theorem holes_proof (h : Resolution D r) :
    ∃ f : Fin K → Fin q, (∀ k, k ≠ r → ¬ Through D 3 (f k) k) ∧
      Set.InjOn f {k | k ≠ r} ∧ ∀ i, Through D 3 i r ↔ ∃ k, k ≠ r ∧ f k = i := by
  classical
  have hq : 0 < q := by have := h.count; omega
  let f : Fin K → Fin q := fun k =>
    if hk : k ≠ r then (h.almost k hk).exists.choose else ⟨0, hq⟩
  have miss (k) (hk : k ≠ r) : ¬ Through D 3 (f k) k := by
    simp only [f, dite_eq_left hk]
    exact (h.almost k hk).exists.choose_spec
  refine ⟨f, miss, ?_, ?_⟩
  · intro k hk l hl he
    exact (missed_once h.sts h.count (f l)).unique (he ▸ miss k hk) (miss l hl)
  intro i
  constructor
  · intro hi
    obtain ⟨k, hk⟩ := (missed_once h.sts h.count i).exists
    have ne : k ≠ r := by rintro rfl; contradiction
    exact ⟨k, ne, (h.almost k ne).unique (miss k ne) hk⟩
  · rintro ⟨k, hk, rfl⟩
    by_contra hr
    exact hk ((missed_once h.sts h.count (f k)).unique (miss k hk) hr)

theorem sizes_proof (h : Resolution D r) :
    6 * classSize D r 3 + 1 = q ∧
      ∀ k, k ≠ r → 3 * classSize D k 3 + 1 = q := by
  classical
  constructor
  · obtain ⟨f, _, inj, span⟩ := holes_proof h
    have he : (univ.filter fun i => Through D 3 i r) = (univ.erase r).image f := by
      ext i
      simp only [mem_filter, mem_univ, true_and, span, mem_image, mem_erase, and_true]
    have hc := through_count h.sts.packing r 3
    have heinj : Set.InjOn f (↑(univ.erase r) : Set (Fin K)) :=
      inj.mono fun _ hk => (mem_erase.mp hk).1
    rw [he, card_image_of_injOn heinj, card_erase_of_mem (mem_univ r),
      card_univ, Fintype.card_fin] at hc
    have := h.count
    omega
  · intro k hk
    have one : missed D k = 1 := by
      have hm := h.almost k hk
      rw [Fintype.existsUnique_iff_card_one] at hm
      exact hm
    simpa only [one] using triple_size_proof h.sts k

theorem forget_sizes_proof (input : ExistenceInput) : HananiInput := by
  intro v hv res h7 h13
  obtain ⟨m, F, _, h⟩ := input v hv res h7 h13
  exact ⟨m, F, h.sts, h.count⟩

theorem realize_proof (input : ExistenceInput) (hq : 3 ≤ q) (res : q % 6 = 1)
    (h7 : q ≠ 7) (h13 : q ≠ 13) :
    ∃ K, ∃ D : Blocks q K, ∃ r, Resolution D r ∧
      6 * classSize D r 3 + 1 = q ∧
      (∀ k, k ≠ r → 3 * classSize D k 3 + 1 = q) ∧ Attains 3 (cubic D) := by
  obtain ⟨m, F, a, h⟩ := input q hq res h7 h13
  obtain ⟨hr, ha⟩ := sizes_proof h
  exact ⟨m, F, a, h, hr, ha, (cubic_code (by omega) h.sts h.count).1⟩

end ParticleLoss.Hanani
