/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Invariant.Model
public import ParticleLoss.Center.Statements
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Invariant
open Finset Boson Center Equality
open scoped ComplexConjugate
variable {q N K : ℕ} {G : Type} [AddCommGroup G]

theorem phase_test (e : Fin q ≃ G) (x y : G) (c : ℂ) :
    (∀ χ : AddChar G ℂ, χ x * c = χ y * c) ↔ (x ≠ y → c = 0) := by
  let _ : Fintype G := Fintype.ofEquiv _ e
  constructor
  · intro h hne
    by_contra hc
    apply hne
    apply sub_eq_zero.mp
    apply AddChar.forall_apply_eq_zero.mp
    intro χ
    have xy := mul_right_cancel₀ hc (h χ)
    rw [sub_eq_add_neg, χ.map_add_eq_mul, xy, ← χ.map_add_eq_mul, add_neg_cancel,χ.map_zero_eq_one]
  · intro h χ
    by_cases eq : x = y
    · rw [eq]
    · rw [h eq,mul_zero,mul_zero]

/-- Character invariance is exactly the zero-sum support condition. -/
theorem fixed_iff_proof (e : Fin q ≃ G) (f : Form q N) :
    Fixed e f ↔ (∀ a B, f (shift e a B) = f B) ∧
      ∀ B, charge e B ≠ 0 → f B = 0 := by
  constructor
  · rintro ⟨ht,hp,_⟩
    refine ⟨ht,fun B => (phase_test e _ 0 _).mp ?_⟩
    intro χ
    rw [χ.map_zero_eq_one,one_mul,hp]
  · rintro ⟨ht,hz⟩
    refine ⟨ht,?_,fun z he B => by rw [he,one_mul]⟩
    intro χ B
    simpa only [χ.map_zero_eq_one,one_mul] using (phase_test e _ 0 _).mpr (hz B) χ

theorem dual_scalar_proof (e : Fin q ≃ G) (M : Fin q → Fin q → ℂ)
    (ht : ∀ a i j, M (move e a i) (move e a j) = M i j)
    (hp : ∀ (χ : AddChar G ℂ) i j, χ (-(e i)) * M i j = χ (-(e j)) * M i j) :
    ∃ c : ℂ, ∀ i j, M i j = if i = j then c else 0 := by
  let o := e.symm 0
  refine ⟨M o o,?_⟩
  intro i j
  by_cases eq : i = j
  · subst j
    simpa only [move_diff,↓reduceIte] using ht (e i - e o) o o
  · rw [ite_eq_right eq]
    apply (phase_test e (-(e i)) (-(e j)) _).mp (fun χ => hp χ i j)
    exact fun he => eq (e.injective (neg_injective he))

theorem scalar_center (h : Geometry G N) (z : ℂ) (hz : z^N = 1) :
    z^(N-1) = z⁻¹ := by
  have hn := geometry_size h
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ N by omega),hz]

theorem label_charge (h : Geometry G N) (e : Fin q ≃ G) (Z : Rows e N) (i : Fin q) :
    charge e (label e N (Z,i)) = -(e i) := by
  rw [label,survivor_shift h,Z.property,zero_sub]

/-- The survivor coordinates are copies of the dual action. -/
theorem dual_copies_proof (h : Geometry G N) (e : Fin q ≃ G) (Z : Rows e N) (i : Fin q) :
    (∀ a, shift e a (label e N (Z,i)) = label e N (Z,move e a i)) ∧
    (∀ χ : AddChar G ℂ, χ (charge e (label e N (Z,i))) = χ (-(e i))) ∧
    ∀ z : ℂ, z^N = 1 → z^(N-1) = z⁻¹ := by
  refine ⟨?_,fun χ => by rw [label_charge h],scalar_center h⟩
  intro a
  simp only [label,shift_add,move_value,add_comm a]

theorem table_test (h : Geometry G N) (e : Fin q ≃ G) (U : Table q N) :
    Intertwines e N U ↔
    (∀ a i Y, U (move e a i) (shift e a Y) = U i Y) ∧
    (∀ i Y, charge e Y ≠ -(e i) → U i Y = 0) := by
  constructor
  · rintro ⟨ht,hp,_⟩
    exact ⟨ht,fun i Y => (phase_test e _ _ _).mp fun χ => hp χ i Y⟩
  · rintro ⟨ht,hp⟩
    exact ⟨ht,fun χ i Y => (phase_test e _ _ _).mpr (hp i Y) χ,
      fun z hz i Y => by rw [scalar_center h z hz]⟩

theorem pattern_table (h : Geometry G N) (e : Fin q ≃ G) {u : Rows e N → ℂ}
    {U : Table q N} (hu : Pattern e N u U) : Intertwines e N U := by
  apply (table_test h e U).mpr
  constructor
  · intro a j Y
    obtain ⟨⟨Z,i⟩,rfl⟩ := (survivor_coordinates h e).1.surjective Y
    rw [(dual_copies_proof h e Z i).1 a,hu,hu]
    simp only [(move_inj e a).eq_iff]
  · intro j Y
    obtain ⟨⟨Z,i⟩,rfl⟩ := (survivor_coordinates h e).1.surjective Y
    rw [label_charge h,hu]
    intro ne
    exact ite_eq_right (fun eq => ne (by rw [eq]))

/-- Each intertwiner has exactly one free entry per centered row. -/
theorem tables_proof (h : Geometry G N) (e : Fin q ≃ G) (U : Table q N) :
    Intertwines e N U ↔ ∃! u : Rows e N → ℂ, Pattern e N u U := by
  constructor
  · intro hu
    obtain ⟨ht,hp⟩ := (table_test h e U).mp hu
    let o := e.symm 0
    have zero : e o = 0 := e.apply_symm_apply _
    refine ⟨fun Z => U o Z.val, ?_, ?_⟩
    · intro Z i j
      by_cases eq : i = j
      · subst j
        have step := ht (e i - e o) o Z.val
        rw [move_diff,zero,sub_zero] at step
        rw [ite_eq_left rfl]
        exact step
      · rw [ite_eq_right eq]
        apply hp
        rw [label_charge h]
        exact fun he => eq (e.injective (neg_injective he))
    · intro u hU
      funext Z
      have val := hU Z o o
      rw [ite_eq_left rfl,label,zero,shift_zero] at val
      exact val.symm
  · rintro ⟨u,hu,_⟩
    exact pattern_table h e hu

end ParticleLoss.Invariant
