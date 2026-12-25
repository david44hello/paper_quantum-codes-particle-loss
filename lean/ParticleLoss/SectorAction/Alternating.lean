/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SectorAction.Places
import Mathlib.Tactic

/-! # Alternating amplitudes on repeated labels -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SectorAction
open Finset Matrix ParticleLoss.Raw ParticleLoss.Tensor ParticleLoss.Covariance
open ParticleLoss.Nested ParticleLoss.Power
open scoped ComplexConjugate ComplexOrder
variable {q n N t : ℕ} {X : Modes q}

theorem cross_move (X : Modes q) (v w : Sector q n → ℂ) (Y Z : Tuple q n)
    (σ : Equiv.Perm (Fin n)) :
    transform X (squareFree true v) (Y ∘ σ) * conj (squareFree true w (List.ofFn (Z ∘ σ))) =
      transform X (squareFree true v) Y * conj (squareFree true w (List.ofFn Z)) := by
  unfold transform mulVec dotProduct
  rw [← Equiv.sum_comp (permTuple σ q), Finset.sum_mul, Finset.sum_mul]
  refine sum_congr rfl fun W _ => ?_
  have h := square_cross true v w (σ.ofFn_comp_perm fun i => (W i,Z i))
  simp only [Tensor.cross, List.map_ofFn, Function.comp_def] at h
  rw [mul_assoc,mul_assoc]
  exact congrArg₂ (· * ·) (perm_entry X Y W σ) h

theorem first_swap (w : Sector q (n+2) → ℂ) (Z : Tuple q (n+2)) :
    squareFree true w (List.ofFn (Z ∘ Equiv.swap 0 1)) =
      -squareFree true w (List.ofFn Z) := by
  have ht (i : Fin n) : (Equiv.swap (0 : Fin (n+2)) 1) i.succ.succ = i.succ.succ :=
    Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
      change i.succ.succ ≠ (0 : Fin (n+1)).succ
      exact fun e => Fin.succ_ne_zero i (Fin.succ_injective _ e))
  have h := square_swap true w [] (List.ofFn (fun i : Fin n => Z i.succ.succ)) (Z 1) (Z 0)
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ (f := Z), List.ofFn_succ]
  simpa only [Function.comp_apply, ht, Fin.succ_zero_eq_one, Equiv.swap_apply_left,
    Equiv.swap_apply_right, List.nil_append, ite_true, neg_one_mul] using h

theorem repeat_pair (Y : Tuple q (n+2)) (h : ¬(List.ofFn Y).Nodup) :
    ∃ σ : Equiv.Perm (Fin (n+2)), (Y ∘ σ) 0 = (Y ∘ σ) 1 := by
  rw [List.nodup_ofFn,Function.Injective] at h
  push Not at h
  obtain ⟨i,j,eq,ne⟩ := h
  let f (u : Bool) : Fin (n+2) := if u then 1 else 0
  let g (u : Bool) := if u then j else i
  have hf : Function.Injective f := by
    intro u v he
    cases u <;> cases v <;> simp [f] at *
  have hg : Function.Injective g := by
    intro u v he
    cases u <;> cases v <;> simp [g, ne, Ne.symm ne] at *
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  refine ⟨σ,?_⟩
  change Y (σ (f false)) = Y (σ (f true))
  rw [hσ,hσ]
  exact eq

/-- Alternating strings with repeated labels still have zero amplitude. -/
theorem repeated (X : Modes q) (v : Sector q n → ℂ) (Y : Tuple q n)
    (h : ¬(List.ofFn Y).Nodup) :
    transform X (squareFree true v) Y = 0 := by
  match n with
  | 0 => exact (h (List.nodup_ofFn.mpr (Function.injective_of_subsingleton _))).elim
  | 1 => exact (h (List.nodup_ofFn.mpr (Function.injective_of_subsingleton _))).elim
  | n+2 =>
    obtain ⟨σ,he⟩ := repeat_pair Y h
    have hs : (Y ∘ σ) ∘ Equiv.swap 0 1 = Y ∘ σ := by
      funext i
      rw [Function.comp_apply, Equiv.swap_apply_def]
      split
      · subst i
        exact he.symm
      split
      · subst i
        exact he
      rfl
    by_cases hz : ∀ Z : Tuple q (n+2), squareFree true v (List.ofFn Z) = 0
    · simp only [transform, mulVec, dotProduct, hz, mul_zero, sum_const_zero]
    push Not at hz
    obtain ⟨Z,hz⟩ := hz
    have ha := cross_move X v v (Y ∘ σ) (Z ∘ σ) (Equiv.swap 0 1)
    rw [hs,first_swap,map_neg,mul_neg,cross_move X v v Y Z σ] at ha
    have eq := neg_eq_self.mp ha
    exact (mul_eq_zero.mp eq).resolve_right ((map_ne_zero _).mpr hz)

end ParticleLoss.SectorAction
