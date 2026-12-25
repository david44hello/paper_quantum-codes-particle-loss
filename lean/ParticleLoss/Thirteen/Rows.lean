/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Thirteen.Tables
import Mathlib.Tactic

/-! # Determining every cell from three missing columns -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Thirteen
open Finset Families Hanani
variable {K : ℕ} {D : Blocks 13 K} {r : Fin K}

abbrev cells (R C : Point → Label) (a : Label) :=
  (univ.filter fun i => R i = a).image C

theorem entry {R C : Point → Label} {a b : Label} :
    b ∈ cells R C a ↔ ∃ i, R i = a ∧ C i = b := by
  simp [cells]

theorem transpose {R C : Point → Label} {a b : Label} :
    b ∈ cells R C a ↔ a ∈ cells C R b := by
  simp only [entry, and_comm]

variable {R C : Point → Label}

theorem cells_count (hR : Profile R) (inj : Function.Injective fun i => (R i, C i))
    (a : Label) : (cells R C a).card = capacity a := by
  have hi : Set.InjOn C (↑(univ.filter fun i => R i = a) : Set Point) := by
    intro i hi j hj he
    exact inj (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) he)
  rw [cells, card_image_of_injOn hi]
  exact hR a

theorem one_gap (hR : Profile R) (inj : Function.Injective fun i => (R i, C i))
    (single : ∀ i, C i = 4 → R i = 0) (a : Label) (ha : a ≠ 0) (na : a ≠ 4) :
    ∃ x : Label, x ≠ 4 ∧ ∀ b, b ∈ cells R C a ↔ b ≠ 4 ∧ b ≠ x := by
  have sub : cells R C a ⊆ univ.erase 4 := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := entry.mp hb
    exact mem_erase.mpr ⟨fun he => ha (hi.symm.trans (single i he)),mem_univ _⟩
  have size : ((univ.erase 4) \ cells R C a).card = 1 := by
    rw [card_sdiff_of_subset sub,cells_count hR inj]
    simp [capacity, na]
  obtain ⟨x, hx⟩ := card_eq_one.mp size
  have mx := mem_sdiff.mp (show x ∈ (univ.erase 4) \ cells R C a by simp [hx])
  refine ⟨x,(mem_erase.mp mx.1).1,?_⟩
  intro b
  constructor
  · intro hb
    exact ⟨(mem_erase.mp (sub hb)).1,fun he => mx.2 (he ▸ hb)⟩
  · rintro ⟨nb,nx⟩
    by_contra no
    have mb : b ∈ (univ.erase 4) \ cells R C a := mem_sdiff.mpr ⟨mem_erase.mpr ⟨nb,mem_univ _⟩, no⟩
    rw [hx] at mb
    exact nx (mem_singleton.mp mb)

theorem last_row (hR : Profile R) (single : ∀ i, R i = 4 → C i = 0)
    (b : Label) : b ∈ cells R C 4 ↔ b = 0 := by
  rw [entry]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact single i hi
  · rintro rfl
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (univ.filter fun i => R i = 4).card by
      rw [hR]; decide)
    exact ⟨i,(mem_filter.mp hi).2, single i (mem_filter.mp hi).2⟩

theorem column (hC : Profile C) (inj : Function.Injective fun i => (R i, C i))
    (b : Label) : (∑ a : Label, if b ∈ cells R C a then 1 else 0) = capacity b := by
  have hi : Function.Injective fun i => (C i, R i) := by
    intro i j he
    exact inj (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))
  rw [← cells_count hC hi]
  simp only [transpose (R := R) (C := C), sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id]

theorem obtain_table (hR : Profile R) (hC : Profile C)
    (inj : Function.Injective fun i => (R i, C i))
    (sr : ∀ i, R i = 4 → C i = 0) (sc : ∀ i, C i = 4 → R i = 0) :
    ∃ (t : Bool) (u v : Fin 6), ∀ i : Point,
      relabel v (place t i).2 ∈ cells R C (relabel u (place t i).1) := by
  obtain ⟨x,nx,hx⟩ := one_gap hR inj sc 1 (by decide) (by decide)
  obtain ⟨y,ny,hy⟩ := one_gap hR inj sc 2 (by decide) (by decide)
  obtain ⟨z,nz,hz⟩ := one_gap hR inj sc 3 (by decide) (by decide)
  have eq (b : Label) :
      (if b ∈ cells R C 0 then 1 else 0) + used x y z b = capacity b := by
    have hb := column hC inj b
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero] at hb
    change (if b ∈ cells R C 0 then 1 else 0) + ((if b ∈ cells R C 1 then 1 else 0) +
      ((if b ∈ cells R C 2 then 1 else 0) + ((if b ∈ cells R C 3 then 1 else 0) +
      (if b ∈ cells R C 4 then 1 else 0)))) = capacity b at hb
    simpa only [hx,hy,hz,last_row hR sr,used,add_assoc] using hb
  have fit (b : Label) : used x y z b ≤ capacity b ∧ capacity b ≤ used x y z b + 1 := by
    have := eq b
    split at this <;> omega
  have first (b : Label) : b ∈ cells R C 0 ↔ used x y z b < capacity b := by
    have := eq b
    by_cases hb : b ∈ cells R C 0
    · rw [ite_eq_left hb] at this
      exact iff_of_true hb (by omega)
    · rw [ite_eq_right hb] at this
      exact iff_of_false hb (by omega)
  have actual (a b : Label) : filled x y z a b = true ↔ b ∈ cells R C a := by
    fin_cases a <;> simp [filled,first,hx,hy,hz,last_row hR sr]
  obtain ⟨t,u,v,he⟩ := normalize_table x y z nx ny nz fit
  exact ⟨t,u,v,fun i => (actual _ _).mp (he i)⟩

end ParticleLoss.Thirteen
