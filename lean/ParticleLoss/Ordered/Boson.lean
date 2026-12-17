/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Ordered.Model
public import ParticleLoss.Boson.Statements
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Ordered
open Finset Nested SquareFree
open scoped ComplexConjugate
variable {q N t : ℕ}

/-- Restore one occurrence in the loss multiset. -/
theorem mult_step (E : Multiset (Fin q)) (i : Fin q) :
    multiplicity (i ::ₘ E) = multiplicity E * (E.count i + 1) := by
  let f := fun j => (E.count j).factorial
  let g := fun j => ((i ::ₘ E).count j).factorial
  have same : ∏ j ∈ univ.erase i, g j = ∏ j ∈ univ.erase i, f j := by
    apply prod_congr rfl
    intro j hj
    simp [g,f,Multiset.count_cons_of_ne (mem_erase.mp hj).1]
  change (∏ j, g j) = (∏ j, f j) * _
  rw [← prod_erase_mul _ g (mem_univ i), ← prod_erase_mul _ f (mem_univ i),same]
  simp only [g, f, Multiset.count_cons_self, Nat.factorial_succ]
  ring

/-- The product of the loss factorial and the binomial multiplicity
changes by precisely the one-mode annihilation weight squared. -/
theorem weight_step (Y E : Multiset (Fin q)) (i : Fin q) :
    multiplicity (i ::ₘ E) * Boson.ways (Y + (i ::ₘ E)) (i ::ₘ E) =
      (Y.count i + 1) * (multiplicity E * Boson.ways ((i ::ₘ Y) + E) E) := by
  have h := Boson.ways_out ((i ::ₘ Y) + E) E i
  rw [Multiset.count_add,Multiset.count_cons_self, mul_add _ (Y.count i + 1) (E.count i)] at h
  have step := Nat.add_right_cancel h
  rw [mult_step, Multiset.add_cons, ← Multiset.cons_add]
  rw [mul_assoc, mul_comm (E.count i + 1), step]
  ring

/-- Any order gives the same bosonic coefficient, including repeated modes. -/
theorem bose_product_proof (v : Fock q) (L : List (Fin q)) (Y : Multiset (Fin q)) :
    let E : Multiset (Fin q) := L
    bose v L Y =
      (Real.sqrt ((multiplicity E * Boson.ways (Y+E) E : ℕ) : ℝ) : ℂ) * v (Y+E) := by
  induction L generalizing Y with
  | nil =>
    simp [bose,multiplicity,Boson.ways]
  | cons i L ih =>
    have he : (↑(i :: L) : Multiset (Fin q)) = i ::ₘ (L : Multiset (Fin q)) := rfl
    simp only [bose, he, ih]
    rw [weight_step, Nat.cast_mul (Y.count i + 1), Real.sqrt_mul (Nat.cast_nonneg _),
      Complex.ofReal_mul, Multiset.add_cons, Multiset.cons_add, mul_assoc]

theorem bose_entry_proof (ht : t ≤ N) (v : Boson.Occ q N → ℂ)
    (E : Boson.Occ q t) (Y : Boson.Occ q (N-t)) :
    Boson.splitLoss q N t v Y E =
      scale (N.choose t) * scale (multiplicity E.toMultiset) * boseImage v E Y := by
  let B := Boson.join (Nat.sub_add_cancel ht) Y E
  have hB : Y.toMultiset + E.toMultiset = B.toMultiset := rfl
  have hv : extendBoson v (Y.toMultiset + E.toMultiset) = v B := by
    have size : (Y.toMultiset + E.toMultiset).card = N := by
      rw [Multiset.card_add, Sym.card_coe, Sym.card_coe, Nat.sub_add_cancel ht]
    rw [extendBoson,dite_eq_left size]
    rfl
  have hm : 0 < multiplicity E.toMultiset :=
    prod_pos fun _ _ => Nat.factorial_pos _
  have hr : (Real.sqrt (multiplicity E.toMultiset : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast hm)).ne'
  rw [Boson.split_coeff v Y E B hB, boseImage, bose_product_proof]
  rw [Multiset.coe_toList, hv, ← hB, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Complex.ofReal_mul, Real.sqrt_div (Nat.cast_nonneg _), Complex.ofReal_div]
  unfold scale
  rw [div_eq_mul_inv]
  field_simp

end ParticleLoss.Ordered
