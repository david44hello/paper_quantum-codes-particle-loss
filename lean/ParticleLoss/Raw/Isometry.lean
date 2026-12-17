/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Raw.Model
public import ParticleLoss.Tensor.Statements
public import ParticleLoss.Ordered.Boson
import Mathlib.Tactic

/-! # Isometric embedding into all ordered strings

The vacuum gives one entry. Passing to one more position is a one-body
split followed by the smaller embedding, including all multiplicities.
-/

@[expose] public section
noncomputable section

namespace ParticleLoss.Raw
open Finset Nested Tensor Damping
open scoped ComplexConjugate
variable {q N t m : ℕ} {A I E : Type}

theorem last_mode (n : ℕ) (u : StringOf q → ℂ) :
    (∑ Y : Tuple q (n+1), u (List.ofFn Y)) =
      ∑ i : Fin q, ∑ Y : Tuple q n, u (List.ofFn Y ++ [i]) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) => Fin q)), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro Y _
  rw [List.ofFn_succ']
  simp [Fin.snocEquiv, List.concat_eq_append]

theorem boson_one (v : Boson.Occ q 1 → ℂ) (i : Fin q) :
    symmetric v [i] = v (Sym.oneEquiv i) := by
  have hm : Ordered.multiplicity ([i] : Multiset (Fin q)) = 1 := by
    change Ordered.multiplicity (i ::ₘ 0) = 1
    rw [Ordered.mult_step]
    simp [Ordered.multiplicity]
  rw [unfold_symmetric v [i] rfl,hm]
  simp only [scale,Nat.factorial_one,Nat.cast_one,Real.sqrt_one,Complex.ofReal_one,
    inv_one,one_mul]
  rfl

def point : Fin q ≃ Sector q 1 :=
  Equiv.ofBijective (fun i => ⟨{i},card_singleton _⟩) (by
    constructor
    · intro i j h
      simpa using congrArg Subtype.val h
    · intro T
      obtain ⟨i,hi⟩ := card_eq_one.mp T.property
      exact ⟨i,Subtype.ext hi.symm⟩)

theorem square_one (fermion : Bool) (v : Sector q 1 → ℂ) (i : Fin q) :
    squareFree fermion v [i] = v (point i) := by
  simp [squareFree,orient,inversions,SquareFree.crossings,scale,Ordered.extendSquare,point]

theorem boson_step (v : Boson.Occ q (N+1) → ℂ) (Y : Tuple q N) (i : Fin q) :
    symmetric v (List.ofFn Y ++ [i]) =
      symmetric (fun a => Boson.splitLoss q (N+1) 1 v a (Sym.oneEquiv i)) (List.ofFn Y) := by
  rw [symmetric_group (t := 1) (by omega) v _ _ (by simp) rfl]
  simp_rw [boson_one]

theorem square_step (fermion : Bool) (v : Sector q (N+1) → ℂ) (Y : Tuple q N) (i : Fin q) :
    squareFree fermion v (List.ofFn Y ++ [i]) =
      squareFree fermion (fun a => splitLoss q (N+1) 1 fermion v a (point i)) (List.ofFn Y) := by
  rw [square_group (t := 1) (by omega) fermion v _ _ (by simp) rfl]
  simp_rw [square_one]

theorem boson_isometry_proof (v w : Boson.Occ q N → ℂ) :
    (∑ Y : Tuple q N, symmetric v (List.ofFn Y) * conj (symmetric w (List.ofFn Y))) =
      ∑ B, v B * conj (w B) := by
  induction N with
  | zero =>
    rw [Fintype.sum_unique, Fintype.sum_unique, List.ofFn_zero]
    have h (x : Boson.Occ q 0 → ℂ) : symmetric x [] = x default := by
      rw [unfold_symmetric x [] rfl, Subsingleton.elim (Sym.mk _ _) (default : Boson.Occ q 0)]
      simp [scale,Ordered.multiplicity]
    rw [h,h]
  | succ n ih =>
    rw [last_mode n (fun L => symmetric v L * conj (symmetric w L))]
    simp_rw [boson_step,ih]
    rw [← Equiv.sum_comp (Sym.oneEquiv (α := Fin q)).symm]
    simp only [Equiv.apply_symm_apply]
    rw [sum_comm]
    exact Successive.cut_pair (Boson.cut_tp (q := q) (r := n) (m := 1) rfl) v w

theorem square_isometry_proof (fermion : Bool) (v w : Sector q N → ℂ) :
    (∑ Y : Tuple q N, squareFree fermion v (List.ofFn Y) * conj (squareFree fermion w (List.ofFn Y))) =
      ∑ B, v B * conj (w B) := by
  induction N with
  | zero =>
    let : Unique (Sector q 0) :=
      ⟨⟨⟨∅,card_empty⟩⟩, fun B => Subtype.ext (card_eq_zero.mp B.property)⟩
    rw [Fintype.sum_unique, Fintype.sum_unique, List.ofFn_zero]
    have h (x : Sector q 0 → ℂ) : squareFree fermion x [] = x default := by
      simp [squareFree,orient,inversions,scale,Ordered.extendSquare]
      exact congrArg x (Subsingleton.elim _ _)
    rw [h,h]
  | succ n ih =>
    rw [last_mode n (fun L => squareFree fermion v L * conj (squareFree fermion w L))]
    simp_rw [square_step,ih]
    rw [← Equiv.sum_comp (point (q := q)).symm]
    simp only [Equiv.apply_symm_apply]
    rw [sum_comm]
    have h := Successive.cut_pair (SquareFree.cut_tp (q := q) (r := n) (m := 1) rfl fermion) v w
    simp_rw [SquareFree.cut_apply] at h
    exact h

end ParticleLoss.Raw
