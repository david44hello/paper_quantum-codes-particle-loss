/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.LineGlue.Model
public import ParticleLoss.LocalTen.Statements
import Mathlib.Tactic

/-! # Partitions in each combined row -/
@[expose] public section
noncomputable section

namespace ParticleLoss.LineGlue
open Finset ParticleLoss.Relabel ParticleLoss.LocalTen
variable {V I : Type}

variable {L : I → Finset V} {D : Sheets V I} {H : Completion V I}

theorem center_iff (c : V) (B : Finset (Option V)) :
    combine D H (.inl c) B ↔ B = insertNone {c} ∨ ∃ i, D i (.inl c) B := by
  simp [combine,Sum.exists,includeLabel]

theorem extra_iff (i : I) (r : Fin 12) (B : Finset (Option V)) :
    combine D H (.inr (i,r)) B ↔ D i (.inr r) B ∨ H (i,r) B := by
  simp [combine,Sum.exists,includeLabel]

theorem centered (hl : UniqueLine L) (hd : ∀ i, Sheet (L i) (D i))
    (H : Completion V I) (c : V) (x : Option V) :
    ∃! B, combine D H (.inl c) B ∧ x ∈ B := by
  by_cases hx : x ∈ insertNone {c}
  · refine ⟨insertNone {c},⟨(center_iff _ _).mpr (.inl rfl),hx⟩,?_⟩
    rintro B ⟨hb,hxb⟩
    rcases (center_iff _ _).mp hb with he | ⟨i,hi⟩
    · exact he
    · obtain ⟨hc,inc⟩ := (hd i).support _ _ hi
      exact ((hd i).row _ hc x (inc hxb)).unique ⟨hi,hxb⟩ ⟨(hd i).center _ hc,hx⟩
  cases x with
  | none => exact (hx none_mem_insertNone).elim
  | some y =>
    have ne : c ≠ y := by rintro rfl; exact hx (by simp)
    obtain ⟨i,⟨hc,hy⟩,hu⟩ := hl c y ne
    obtain ⟨B,⟨hb,hxB⟩,uniq⟩ :=
      (hd i).row (.inl c) hc (some y) (some_mem_insertNone.mpr hy)
    refine ⟨B,⟨(center_iff _ _).mpr (.inr ⟨i,hb⟩),hxB⟩,?_⟩
    rintro C ⟨hC,hxC⟩
    rcases (center_iff _ _).mp hC with rfl | ⟨j,hj⟩
    · exact (hx hxC).elim
    · obtain ⟨hci,inc⟩ := (hd j).support _ _ hj
      have he := hu j ⟨hci,some_mem_insertNone.mp (inc hxC)⟩
      subst j
      exact uniq C ⟨hj,hxC⟩

/-- Each combined row partitions the full point set. -/
theorem rows {L : I → Finset V} {D : Sheets V I} {H : Completion V I}
    (hl : UniqueLine L) (hd : ∀ i, Sheet (L i) (D i)) (hh : Fills L H)
    (a : Class V I) (x : Option V) : ∃! B, combine D H a B ∧ x ∈ B := by
  rcases a with c | ⟨i,r⟩
  · exact centered hl hd H c x
  by_cases hx : x ∈ insertNone (L i)
  · obtain ⟨B,⟨hb,hxB⟩,hu⟩ := (hd i).row (.inr r) trivial x hx
    refine ⟨B,⟨(extra_iff _ _ _).mpr (.inl hb),hxB⟩,?_⟩
    rintro C ⟨hc,hxC⟩
    rcases (extra_iff _ _ _).mp hc with hin | hout
    · exact hu C ⟨hin,hxC⟩
    · exact (disjoint_left.mp (hh.outside _ _ hout) hxC hx).elim
  · obtain ⟨B,⟨hb,hxB⟩,hu⟩ := hh.row (i,r) x hx
    refine ⟨B,⟨(extra_iff _ _ _).mpr (.inr hb),hxB⟩,?_⟩
    rintro C ⟨hc,hxC⟩
    rcases (extra_iff _ _ _).mp hc with hin | hout
    · exact (hx (((hd i).support _ _ hin).2 hxC)).elim
    · exact hu C ⟨hout,hxC⟩

end ParticleLoss.LineGlue
