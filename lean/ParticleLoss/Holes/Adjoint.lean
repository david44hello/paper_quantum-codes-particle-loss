/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Holes.Signs
import Mathlib.Tactic

/-! # The common one-body matrix on the complementary occupations -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Holes
open Finset ParticleLoss.Nested
open scoped ComplexConjugate
variable {q N K : ℕ}

theorem remove_adjoint (i : Fin q) (x y : State q) :
    pairing (removeMode i x) y = pairing x (addMode i y) := by
  calc
    _ = ∑ B ∈ univ.filter (fun B : Finset (Fin q) => i ∉ B),
          eps B i * x (insert i B) * conj (y B) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro B _
      by_cases h : i ∈ B <;> simp [removeMode,h]
    _ = ∑ C ∈ univ.filter (fun C : Finset (Fin q) => i ∈ C),
          x C * conj (eps C i * y (C.erase i)) := by
      refine sum_bij' (fun B _ => insert i B) (fun C _ => C.erase i) ?_ ?_ ?_ ?_ ?_
      · simp
      · simp
      · intro B h
        exact erase_insert (mem_filter.mp h).2
      · intro C h
        exact insert_erase (mem_filter.mp h).2
      · intro B h
        rw [eps_self, erase_insert (mem_filter.mp h).2, map_mul,eps_real]
        ring
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro C _
      by_cases h : i ∈ C <;> simp [addMode,h]

theorem pairing_flip (x y : State q) : conj (pairing x y) = pairing y x := by
  simp [pairing,mul_comm]

theorem add_adjoint (i : Fin q) (x y : State q) :
    pairing (addMode i x) y = pairing x (removeMode i y) := by
  rw [← pairing_flip,← remove_adjoint,pairing_flip]

theorem hole_isometry (x y : State q) : pairing (holes x) (holes y) = pairing x y := by
  unfold pairing
  rw [← Equiv.sum_comp (Equiv.ofBijective (fun B : Finset (Fin q) => Bᶜ)
    (Function.Involutive.bijective compl_compl))]
  apply sum_congr rfl
  intro B _
  change holes x Bᶜ * conj (holes y Bᶜ) = _
  rw [holes,holes,compl_compl,map_mul,mul_mul_mul_comm,twist_unit,one_mul]

theorem hole_pair (x y : State q) (i j : Fin q) :
    pairing (removeMode i (holes x)) (removeMode j (holes y)) =
      (if i = j then pairing x y else 0) - pairing (removeMode j x) (removeMode i y) := by
  rw [hole_action,hole_action,hole_isometry,← remove_adjoint,eq_sub_iff_add_eq,← add_adjoint]
  have add (a b : State q) : pairing a y + pairing b y = pairing (a+b) y := by
    simp only [pairing, Pi.add_apply, add_mul,sum_add_distrib]
  rw [add,anticommutator]
  by_cases eq : i = j
  · simp [eq]
  · simp [eq,Ne.symm eq,pairing]

end ParticleLoss.Holes
