/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Raw.Isometry
public import Mathlib.Data.List.FinRange
import Mathlib.Tactic

/-! # Matrix coefficients of the two expansions -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Raw
open Finset Nested Tensor Damping
open scoped ComplexConjugate
variable {q N t m : ℕ} {A I E : Type}

def Preserves (x y : StringOf q → ℂ) : Prop :=
  ∀ {P Q : List (Fin q × Fin q)}, P.Perm Q → cross x y P = cross x y Q

theorem placed_pair {x y : StringOf q → ℂ} (h : Preserves x y)
    (σ : Equiv.Perm (Fin (m+t))) (Y Z : Tuple q m) (L R : Tuple q t) :
    x (place σ Y L) * conj (y (place σ Z R)) =
      x (List.ofFn Y ++ List.ofFn L) * conj (y (List.ofFn Z ++ List.ofFn R)) := by
  have hp := h (σ.ofFn_comp_perm fun i => (Fin.append Y L i,Fin.append Z R i))
  simp only [cross,List.map_ofFn,Function.comp_def] at hp
  rw [← List.ofFn_fin_append, ← List.ofFn_fin_append]
  exact hp

variable [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]

def Coords (T : Expansion q A) (n : ℕ) : Prop :=
  ∀ (v : A → ℂ) (Y : Tuple q n), T v (List.ofFn Y) = ∑ a, entry T Y a * v a

theorem sym_coords (q n : ℕ) : Coords (symmetric (q := q) (N := n)) n := by
  intro v Y
  simp only [entry, unfold_symmetric _ (List.ofFn Y) List.length_ofFn]
  simp [mul_ite,ite_mul]

theorem sq_coords (fermion : Bool) (q n : ℕ) :
    Coords (squareFree (q := q) (N := n) fermion) n := by
  intro v Y
  by_cases hd : (List.ofFn Y).Nodup
  · have hc := (List.toFinset_card_of_nodup hd).trans List.length_ofFn
    simp only [entry,squareFree,ite_eq_left hd,Ordered.extendSquare,dite_eq_left hc]
    simp [mul_ite,ite_mul]
  · simp [entry,squareFree,hd]

def Isometry (T : Expansion q A) (n : ℕ) : Prop :=
  ∀ v w, (∑ Y : Tuple q n, T v (List.ofFn Y) * conj (T w (List.ofFn Y))) =
    ∑ a, v a * conj (w a)

def grouped (T : Expansion q A) (U : Expansion q E) (X : A → E → ℂ)
    (Y : Tuple q m) (L : Tuple q t) : ℂ :=
  T (fun a => U (X a) (List.ofFn L)) (List.ofFn Y)

theorem commute {T : Expansion q A} {U : Expansion q E} (hT : Coords T m) (hU : Coords U t)
    (X : A → E → ℂ) (Y : Tuple q m) (L : Tuple q t) :
    grouped T U X Y L = grouped U T (fun e a => X a e) L Y := by
  unfold grouped
  unfold Coords at hT hU
  simp_rw [hT,hU,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro a _
  ring

omit [DecidableEq E] in
theorem contract {T : Expansion q A} {U : Expansion q E} (hT : Coords T m)
    (hU : Isometry U t) (X X' : A → E → ℂ) (Y Z : Tuple q m) :
    (∑ L : Tuple q t, grouped T U X Y L * conj (grouped T U X' Z L)) =
      expand T (fun a b => ∑ e, X a e * conj (X' b e)) Y Z := by
  unfold grouped
  unfold Coords at hT
  unfold Isometry at hU
  simp_rw [hT]
  rw [Successive.expand_pair (entry T Y) (entry T Z)
    (fun L : Tuple q t => fun a => U (X a) (List.ofFn L))
    (fun L : Tuple q t => fun a => U (X' a) (List.ofFn L))]
  simp only [hU,expand]

end ParticleLoss.Raw
