/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Progression.Model
public import ParticleLoss.Nested.Incidence
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Progression
open Finset Nested
open scoped ComplexConjugate

variable {q n m r N t K : ℕ}

theorem nearby_proof (N q : ℕ) (hq : N ≤ q) :
    0 < modulus N ∧ ∃ u, N ≤ u ∧ u ≤ q ∧ q-u < modulus N ∧ Nat.ModEq (modulus N) u N := by
  have hp : 0 < modulus N := by
    apply Nat.pos_of_ne_zero
    exact Finset.lcm_ne_zero_iff.mpr (fun i _ => Nat.succ_ne_zero i)
  have he := Nat.mod_add_div (q-N) (modulus N)
  have hm := Nat.mod_lt (q-N) hp
  refine ⟨hp,N + modulus N * ((q-N)/modulus N), by omega, by omega, by omega, ?_⟩
  exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)

theorem full_resolution_proof (N : ℕ) : Nonempty (Resolution N N) := by
  let B : Sector N N := ⟨univ, by simp⟩
  refine ⟨⟨fun _ _ => univ, ?_, ?_, ?_, ?_⟩⟩
  · intros; exact mem_univ _
  · intros; rfl
  · intros; exact Subset.rfl
  · intro r _ _ _ T
    refine ⟨B, ⟨mem_univ _, subset_univ _⟩, ?_⟩
    intro C _
    exact Subtype.ext (eq_univ_of_card C.val (by simp [C.property]))

theorem tower (P : Resolution q N) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (hj : j < N) (B : Sector q N) : P.part i B ⊆ P.part j B := by
  induction j, hij using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j h ih => exact (ih (by omega)).trans (P.refine j (by omega) hj B)

def pieces (P : Resolution q N) (t : ℕ) (F : Finset (Sector q N)) :=
  F.image (P.part t)

/-- Number the t-parts inside the selected outer part only. -/
def color (P : Resolution q N) (t : ℕ) (F : Finset (Sector q N)) (C : Sector q N) :
    Option (Fin (pieces P t F).card) :=
  if h : C ∈ F then
    some ((pieces P t F).equivFin ⟨P.part t C, mem_image_of_mem _ h⟩)
  else none

theorem color_iff (P : Resolution q N) (t : ℕ) (F : Finset (Sector q N))
    (C : Sector q N) (k : Fin (pieces P t F).card) :
    color P t F C = some k ↔ C ∈ F ∧ P.part t C = ((pieces P t F).equivFin.symm k).val := by
  by_cases h : C ∈ F
  · rw [color, dite_eq_left h, Option.some.injEq, and_iff_right h,
      ← Equiv.eq_symm_apply, Subtype.ext_iff]
  · simp [color, h]

theorem local_part (P : Resolution q N) (ht : 1 ≤ t) (hh : 2*t < N)
    (B : Sector q N) (k : Fin (pieces P t (P.part (N-t) B)).card) (T : Sector q t) :
    ∃! C, color P t (P.part (N-t) B) C = some k ∧ T.val ⊆ C.val := by
  let F := P.part (N-t) B
  let L := (pieces P t F).equivFin.symm k
  obtain ⟨A, hA, hL⟩ := mem_image.mp L.property
  have hi : t < N := by omega
  have hsub : P.part t A ⊆ F := by
    have h := tower P ht (by omega : t ≤ N-t) (by omega) A
    rw [P.same (N-t) (by omega) (by omega) B A hA] at h
    exact h
  obtain ⟨C, ⟨hc, htc⟩, hu⟩ := P.steiner t ht hi A T
  refine ⟨C, ⟨(color_iff P t F C k).mpr ⟨hsub hc, (P.same t ht hi A C hc).trans hL⟩,
    htc⟩, ?_⟩
  rintro D ⟨hd, htd⟩
  have he : P.part t D = P.part t A := ((color_iff P t F D k).mp hd).2.trans hL.symm
  exact hu D ⟨he ▸ P.own t ht hi D, htd⟩

theorem global_part (P : Resolution q N) (ht : 1 ≤ t) (hh : 2*t < N)
    (B : Sector q N) (Y : Sector q (N-t)) :
    ∃! p : Fin (pieces P t (P.part (N-t) B)).card × Sector q N,
      color P t (P.part (N-t) B) p.2 = some p.1 ∧ Y.val ⊆ p.2.val := by
  let F := P.part (N-t) B
  obtain ⟨C, ⟨hc, hy⟩, hu⟩ := P.steiner (N-t) (by omega) (by omega) B Y
  let k := (pieces P t F).equivFin ⟨P.part t C, mem_image_of_mem _ hc⟩
  have hk : color P t F C = some k := by rw [color, dite_eq_left hc]
  refine ⟨(k,C), ⟨hk, hy⟩, ?_⟩
  rintro ⟨l,D⟩ ⟨hl, hy'⟩
  have hd := hu D ⟨((color_iff P t F D l).mp hl).1,hy'⟩
  subst D
  exact Prod.ext (Option.some.inj (hl.symm.trans hk)) rfl

theorem extract_design_proof (hq : N ≤ q) (ht : 1 ≤ t) (hh : 2*t < N)
    (P : Resolution q N) : ∃ K, Nonempty (Design q N t K) := by
  have h : 0 < Fintype.card (Sector q N) := by rw [sector_card]; exact Nat.choose_pos hq
  obtain ⟨B⟩ := Fintype.card_pos_iff.mp h
  exact ⟨_, ⟨⟨hq,ht,by omega,color P t (P.part (N-t) B),
    local_part P ht hh B, global_part P ht hh B⟩⟩⟩

end ParticleLoss.Progression
