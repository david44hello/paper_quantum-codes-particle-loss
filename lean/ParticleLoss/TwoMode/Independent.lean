/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module
public import ParticleLoss.TwoMode.Blocks
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic

/-! # Dimension obstruction from the two families of windows -/
@[expose] public section
noncomputable section
namespace ParticleLoss.TwoMode
open Finset
open scoped ComplexConjugate

variable {p : ℕ} {r : ℝ} {f : Word}

/-- Testing a finite-dimensional linear relation against any word. -/
theorem form_relation {ι : Type} [Fintype ι] (n : ℕ) (v : ι → Word) (c : ι → ℂ)
    (rel : (∑ j, c j • (fun i : Fin (n+2) => v j i)) = 0) (y : Word) :
    (∑ j, c j * form n (v j) y) = 0 := by
  simp only [form, pair, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  have coord := congrFun rel ⟨i,mem_range.mp hi⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at coord
  calc
    _ = ((n:ℂ)+1)⁻¹ * weight (n+1) i * (∑ j, c j * v j i) * conj (y i) := by
      rw [mul_sum, sum_mul]
      apply sum_congr rfl
      intros
      ring
    _ = _ := by rw [coord, mul_zero, zero_mul]

def images (p : ℕ) (f : Word) : Fin p ⊕ Fin p → Word :=
  Sum.elim (fun a => vectorX p f a) (fun b => vectorY f b)

def Relation (p : ℕ) (f : Word) (u v : Fin p → ℂ) : Prop :=
  ∀ y : Word, (∑ a, u a * form (p+3) (vectorX p f a) y) +
    (∑ b, v b * form (p+3) (vectorY f b) y) = 0

theorem testX (h : UniformWindows p r f) {u v : Fin p → ℂ}
    (rel : Relation p f u v) (a : Fin p) :
    u a * (normX p r a : ℂ) +
      (∑ b : Fin p, v b * (if a.val+1 = b.val then (crossXY p r a : ℂ) else 0)) = 0 := by
  have eq := rel (vectorX p f a)
  simp only [fun i : Fin p => gramXX h i a i.isLt a.isLt,
    fun i : Fin p => gramYX h a i a.isLt i.isLt, Fin.val_inj, mul_ite, mul_zero,
    sum_ite_eq', mem_univ, ↓reduceIte] at eq ⊢
  exact eq

theorem testY (h : UniformWindows p r f) {u v : Fin p → ℂ}
    (rel : Relation p f u v) (b : Fin p) :
    (∑ a : Fin p, u a * (if a.val+1 = b.val then (crossXY p r a : ℂ) else 0)) +
      v b * (normY p r b : ℂ) = 0 := by
  have eq := rel (vectorY f b)
  simp only [fun i : Fin p => gramXY h i b i.isLt b.isLt,
    fun i : Fin p => gramYY h i b i.isLt b.isLt, Fin.val_inj, mul_ite, mul_zero,
    sum_ite_eq', mem_univ, ↓reduceIte] at eq ⊢
  exact eq

private theorem first_zero {A B D : ℝ} {x y : ℂ} (det : B^2 < A * D)
    (hx : x * A + y * B = 0) (hy : x * B + y * D = 0) : x = 0 := by
  have ne : (A:ℂ) * D - (B:ℂ)^2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast det.ne')
  apply (mul_eq_zero.mp (show x * ((A:ℂ) * D - (B:ℂ)^2) = 0 by
    linear_combination (D:ℂ) * hx - (B:ℂ) * hy)).resolve_right ne

/-- Test against the two members of each block. The final X has no partner. -/
theorem x_zero (hr : 0 < r) (h : UniformWindows p r f) {u v : Fin p → ℂ}
    (rel : Relation p f u v) (a : Fin p) : u a = 0 := by
  have hx := testX h rel a
  by_cases ha : a.val+1 < p
  · let b : Fin p := ⟨a.val+1, ha⟩
    have hy := testY h rel b
    have atB (i : Fin p) : a.val+1 = i.val ↔ b = i := by rw [Fin.ext_iff]
    have atA (i : Fin p) : i.val+1 = b.val ↔ i = a := by
      change i.val+1 = a.val+1 ↔ _
      rw [Nat.add_right_cancel_iff, Fin.ext_iff]
    simp only [atB, mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte] at hx
    simp only [atA, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte] at hy
    exact first_zero (gram_det hr ha) hx hy
  · have none (i : Fin p) : a.val+1 ≠ i.val := by omega
    simp only [none, ↓reduceIte, mul_zero, sum_const_zero, add_zero] at hx
    exact (mul_eq_zero.mp hx).resolve_right (by exact_mod_cast (normX_pos hr a.isLt).ne')

theorem y_zero (hr : 0 < r) (h : UniformWindows p r f) {u v : Fin p → ℂ}
    (rel : Relation p f u v) (b : Fin p) : v b = 0 := by
  have hy := testY h rel b
  simp only [x_zero hr h rel, zero_mul, sum_const_zero, zero_add] at hy
  exact (mul_eq_zero.mp hy).resolve_right (by exact_mod_cast (normY_pos hr b.isLt).ne')

theorem images_independent (hr : 0 < r) (h : UniformWindows p r f) :
    LinearIndependent ℂ (fun j => fun i : Fin (p+5) => images p f j i) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c rel
  have tests : Relation p f (fun a => c (.inl a)) (fun b => c (.inr b)) := by
    intro y
    have eq := form_relation (p+3) (images p f) c rel y
    rw [Fintype.sum_sum_type] at eq
    exact eq
  rintro (a | b)
  · exact x_zero hr h tests a
  · exact y_zero hr h tests b

/-- Two families of p independent images lie in dimension p+5. -/
theorem windows_bound (hr : 0 < r) (h : UniformWindows p r f) : p ≤ 5 := by
  have count := (images_independent hr h).fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at count
  omega

end ParticleLoss.TwoMode
