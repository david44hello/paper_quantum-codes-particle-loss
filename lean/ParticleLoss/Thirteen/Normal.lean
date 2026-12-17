/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Thirteen.Rows
import Mathlib.Tactic

/-! # Relabelling an arbitrary pair of partitions -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Thirteen
open Finset Families Hanani
variable {K : ℕ} {D : Blocks 13 K} {r : Fin K}

variable {R C : Point → Label}

theorem unique_hole (h : Profile R) : ∃ x, R x = 4 ∧ ∀ i, R i = 4 → i = x := by
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (univ.filter fun i => R i = 4).card = 1 by
    simpa using h 4)
  have iff (i) : R i = 4 ↔ i = x := by
    have eq := Finset.ext_iff.mp hx i
    simpa using eq
  exact ⟨x,(iff x).mpr rfl,fun i => (iff i).mp⟩

theorem perm_profile (h : Profile R) (u : Equiv.Perm Label) (hu : u 4 = 4) :
    Profile (u ∘ R) := by
  intro a
  have eq : (univ.filter fun i => (u ∘ R) i = a) = univ.filter fun i => R i = u.symm a := by
    ext i
    simp [Equiv.eq_symm_apply]
  rw [eq, h]
  simp [Equiv.symm_apply_eq,hu]

theorem normalize_anchored (hR : Profile R) (hC : Profile C)
    (inj : Function.Injective fun i => (R i, C i))
    (sr : ∀ i, R i = 4 → C i = 0) (sc : ∀ i, C i = 4 → R i = 0) :
    ∃ (t : Bool) (p : Equiv.Perm Point), ∀ i j,
      (R (p i) = R (p j) ↔ (place t i).1 = (place t j).1) ∧
      (C (p i) = C (p j) ↔ (place t i).2 = (place t j).2) := by
  obtain ⟨t,u,v,he⟩ := obtain_table hR hC inj sr sc
  choose p hp using fun i => entry.mp (he i)
  have same (i j) :
      (R (p i) = R (p j) ↔ (place t i).1 = (place t j).1) ∧
      (C (p i) = C (p j) ↔ (place t i).2 = (place t j).2) := by
    rw [(hp i).1, (hp j).1, (hp i).2, (hp j).2, (rename_inj u).eq_iff, (rename_inj v).eq_iff]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have hi : Function.Injective p := by
    intro i j eq
    exact place_inj t (Prod.ext ((same i j).1.mp (congrArg R eq))
      ((same i j).2.mp (congrArg C eq)))
  exact ⟨t,Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi),same⟩

theorem normal_proof (R C : Point → Label) (hR : Profile R) (hC : Profile C)
    (sep : ∀ i, R i ≠ 4 ∨ C i ≠ 4) (inj : Function.Injective fun i => (R i, C i)) :
    ∃ (t : Bool) (p : Equiv.Perm Point), ∀ i j,
      (R (p i) = R (p j) ↔ (place t i).1 = (place t j).1) ∧
      (C (p i) = C (p j) ↔ (place t i).2 = (place t j).2) := by
  obtain ⟨x,hx,hx'⟩ := unique_hole hR
  obtain ⟨y,hy,hy'⟩ := unique_hole hC
  let u := Equiv.swap (R y) 0
  let v := Equiv.swap (C x) 0
  have hu : u 4 = 4 :=
    Equiv.swap_apply_of_ne_of_ne ((sep y).resolve_right (not_not.mpr hy)).symm (by decide)
  have hv : v 4 = 4 :=
    Equiv.swap_apply_of_ne_of_ne ((sep x).resolve_left (not_not.mpr hx)).symm (by decide)
  have hi : Function.Injective fun i => ((u ∘ R) i, (v ∘ C) i) := by
    intro i j he
    exact inj (Prod.ext (u.injective (congrArg Prod.fst he)) (v.injective (congrArg Prod.snd he)))
  have sr (i) (hr : (u ∘ R) i = 4) : (v ∘ C) i = 0 := by
    rw [hx' i (u.injective (hr.trans hu.symm))]
    exact Equiv.swap_apply_left _ _
  have sc (i) (hc : (v ∘ C) i = 4) : (u ∘ R) i = 0 := by
    rw [hy' i (v.injective (hc.trans hv.symm))]
    exact Equiv.swap_apply_left _ _
  simpa only [Function.comp_apply,u.injective.eq_iff,v.injective.eq_iff] using
    normalize_anchored (perm_profile hR u hu) (perm_profile hC v hv) hi sr sc

end ParticleLoss.Thirteen
