/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Raw.Coordinates
import Mathlib.Tactic

/-! # The two tensor traces and the law of the loss count -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Raw
open Finset Nested Tensor Damping
open scoped ComplexConjugate
variable {q N t m : ℕ} {A I E : Type}

variable [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
theorem trace_right {T : Expansion q A} {U : Expansion q E} {X X' : A → E → ℂ}
    {x y : StringOf q → ℂ} (h : Preserves x y) (hT : Coords T m) (hU : Isometry U t)
    (hx : ∀ (Y : Tuple q m) (L : Tuple q t), x (List.ofFn Y ++ List.ofFn L) =
      grouped T U X Y L)
    (hy : ∀ (Y : Tuple q m) (L : Tuple q t), y (List.ofFn Y ++ List.ofFn L) =
      grouped T U X' Y L)
    (σ : Equiv.Perm (Fin (m+t))) (Y Z : Tuple q m) :
    survivors σ x y Y Z = expand T (fun a b => ∑ e, X a e * conj (X' b e)) Y Z := by
  unfold survivors
  simp_rw [placed_pair h,hx,hy]
  exact contract hT hU X X' Y Z

theorem trace_left {T : Expansion q A} {U : Expansion q E} {X X' : A → E → ℂ}
    {x y : StringOf q → ℂ} (h : Preserves x y) (hT : Coords T m) (hU : Coords U t)
    (hi : Isometry T m)
    (hx : ∀ (Y : Tuple q m) (L : Tuple q t), x (List.ofFn Y ++ List.ofFn L) =
      grouped T U X Y L)
    (hy : ∀ (Y : Tuple q m) (L : Tuple q t), y (List.ofFn Y ++ List.ofFn L) =
      grouped T U X' Y L)
    (σ : Equiv.Perm (Fin (m+t))) (L R : Tuple q t) :
    lost σ x y L R = expand U (marginal X X') L R := by
  unfold lost
  simp_rw [placed_pair h,hx,hy,commute hT hU]
  exact contract hU hi (fun e a => X a e) (fun e a => X' a e) L R

theorem count_sum (γ : ℝ) (N t : ℕ) (z : ℂ) :
    (∑ P : Sector N t, (trial γ P.val : ℂ) * z) = (probability γ N t : ℂ) * z := by
  have mask (P : Sector N t) : trial γ P.val = γ^t * (1-γ)^(N-t) := by
    simp [trial,card_compl,P.property]
  simp only [mask,sum_const,card_univ,sector_card,nsmul_eq_mul,probability,
    Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]

theorem boson_factor (ht : t ≤ N) (v : Boson.Occ q N → ℂ)
    (Y : Tuple q (N-t)) (L : Tuple q t) :
    symmetric v (List.ofFn Y ++ List.ofFn L) =
      grouped symmetric symmetric (Boson.splitLoss q N t v) Y L :=
  symmetric_group ht v _ _ List.length_ofFn List.length_ofFn

theorem boson_survivors_proof (ht : t ≤ N) (v w : Boson.Occ q N → ℂ)
    (σ : Equiv.Perm (Fin (N-t+t))) (Y Z : Tuple q (N-t)) :
    survivors σ (symmetric v) (symmetric w) Y Z =
      expand symmetric (traceLost (Boson.splitLoss q N t) v w) Y Z := by
  exact trace_right (X := Boson.splitLoss q N t v) (X' := Boson.splitLoss q N t w)
    (fun {_ _} h => symmetric_cross v w h) (sym_coords q (N-t))
    (boson_isometry_proof (q := q) (N := t))
    (boson_factor ht v) (boson_factor ht w) σ Y Z

theorem boson_lost_proof (ht : t ≤ N) (v w : Boson.Occ q N → ℂ)
    (σ : Equiv.Perm (Fin (N-t+t))) (L R : Tuple q t) :
    lost σ (symmetric v) (symmetric w) L R =
      expand symmetric (marginal (Boson.splitLoss q N t v) (Boson.splitLoss q N t w)) L R := by
  exact trace_left (X := Boson.splitLoss q N t v) (X' := Boson.splitLoss q N t w)
    (fun {_ _} h => symmetric_cross v w h) (sym_coords q (N-t)) (sym_coords q t)
    (boson_isometry_proof (q := q) (N := N-t))
    (boson_factor ht v) (boson_factor ht w) σ L R

theorem boson_count_proof (ht : t ≤ N) (γ : ℝ) (v w : Boson.Occ q N → ℂ)
    (σ : Sector N t → Equiv.Perm (Fin (N-t+t))) (Y Z : Tuple q (N-t)) :
    (∑ P, (trial γ P.val : ℂ) * survivors (σ P) (symmetric v) (symmetric w) Y Z) =
      (probability γ N t : ℂ) * expand symmetric (traceLost (Boson.splitLoss q N t) v w) Y Z := by
  simp_rw [boson_survivors_proof ht]
  exact count_sum γ N t _

theorem square_factor (ht : t ≤ N) (fermion : Bool) (v : Sector q N → ℂ)
    (Y : Tuple q (N-t)) (L : Tuple q t) :
    squareFree fermion v (List.ofFn Y ++ List.ofFn L) =
      grouped (squareFree fermion) (squareFree fermion) (splitLoss q N t fermion v) Y L :=
  square_group ht fermion v _ _ List.length_ofFn List.length_ofFn

theorem square_survivors_proof (ht : t ≤ N) (fermion : Bool) (v w : Sector q N → ℂ)
    (σ : Equiv.Perm (Fin (N-t+t))) (Y Z : Tuple q (N-t)) :
    survivors σ (squareFree fermion v) (squareFree fermion w) Y Z =
      expand (squareFree fermion) (traceLost (splitLoss q N t fermion) v w) Y Z := by
  exact trace_right (X := splitLoss q N t fermion v) (X' := splitLoss q N t fermion w)
    (fun {_ _} h => square_cross fermion v w h) (sq_coords fermion q (N-t))
    (square_isometry_proof (q := q) (N := t) fermion)
    (square_factor ht fermion v) (square_factor ht fermion w) σ Y Z

theorem square_lost_proof (ht : t ≤ N) (fermion : Bool) (v w : Sector q N → ℂ)
    (σ : Equiv.Perm (Fin (N-t+t))) (L R : Tuple q t) :
    lost σ (squareFree fermion v) (squareFree fermion w) L R =
      expand (squareFree fermion) (marginal (splitLoss q N t fermion v) (splitLoss q N t fermion w)) L R := by
  exact trace_left (X := splitLoss q N t fermion v) (X' := splitLoss q N t fermion w)
    (fun {_ _} h => square_cross fermion v w h) (sq_coords fermion q (N-t)) (sq_coords fermion q t)
    (square_isometry_proof (q := q) (N := N-t) fermion)
    (square_factor ht fermion v) (square_factor ht fermion w) σ L R

theorem square_count_proof (ht : t ≤ N) (γ : ℝ) (fermion : Bool) (v w : Sector q N → ℂ)
    (σ : Sector N t → Equiv.Perm (Fin (N-t+t))) (Y Z : Tuple q (N-t)) :
    (∑ P, (trial γ P.val : ℂ) * survivors (σ P) (squareFree fermion v) (squareFree fermion w) Y Z) =
      (probability γ N t : ℂ) * expand (squareFree fermion) (traceLost (splitLoss q N t fermion) v w) Y Z := by
  simp_rw [square_survivors_proof ht]
  exact count_sum γ N t _

end ParticleLoss.Raw
