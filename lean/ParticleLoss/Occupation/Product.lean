/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Occupation.Model
import Mathlib.Tactic

/-! # Commuting creations and occupation products -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Occupation
open Finset Matrix ParticleLoss.Boson ParticleLoss.Number
open scoped ComplexConjugate ComplexOrder
variable {q n : ℕ}

abbrev C (v : Sector q 1) (n : ℕ) :=
  lifted (cut q (n+1) 1 n) v

/-- Coefficient of adding S then T through all intermediate occupations. -/
def doubleCut (Y : Occ q (n+2)) (Z : Occ q n) (S T : Occ q 1) : ℂ :=
  ∑ U : Occ q (n+1), cut q (n+1) 1 n Z S U * cut q (n+2) 1 (n+1) U T Y

theorem double_symm (Y : Occ q (n+2)) (Z : Occ q n) (S T : Occ q 1) :
    doubleCut Y Z S T = doubleCut Y Z T S := by
  have h := swap_groups (N := n+2) (t := 1) (by omega) (Pi.single Y 1) Z S T
  have hsplit (U : Occ q (n+1)) (P : Occ q 1) :
      splitLoss q (n+2) 1 (Pi.single Y 1) U P = cut q (n+2) 1 (n+1) U P Y := by
    change (cut q (n+2) 1 (n+1) U *ᵥ Pi.single Y 1) P = _
    rw [mulVec_single_one]
    rfl
  let M : Matrix (Occ q (n+1)) (Occ q 1) ℂ := Matrix.of (splitLoss q (n+2) 1 (Pi.single Y 1))
  have he : (cut q (n+1) 1 n Z * M) S T = (cut q (n+1) 1 n Z * M) T S := h
  simpa only [doubleCut, M, Matrix.mul_apply, of_apply, hsplit] using he

theorem product_entry (v w : Sector q 1) (Y : Occ q (n+2)) (Z : Occ q n) :
    (C v (n+1) * C w n) Y Z =
      ∑ T, ∑ S, conj (doubleCut Y Z S T) * v T * w S := by
  simp only [C, lifted, Matrix.mul_apply, of_apply, mulVec, dotProduct, conjTranspose_apply,
    ← starRingEnd_apply, doubleCut, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

/-- The physical creation maps commute, even in complex superpositions. -/
theorem commute (v w : Sector q 1) (x : Sector q n) :
    create v (create w x) = create w (create v x) := by
  have hc : C v (n+1) * C w n = C w (n+1) * C v n := by
    ext Y Z
    rw [product_entry, product_entry, sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [double_symm, mul_right_comm]
  change C v (n+1) *ᵥ C w n *ᵥ x = C w (n+1) *ᵥ C v n *ᵥ x
  rw [mulVec_mulVec, mulVec_mulVec, hc]

theorem peel_spec (s : Occ q (n+1)) : s = Sym.cons (peel s).1 (peel s).2 :=
  (Sym.exists_eq_cons_of_succ s).choose_spec.choose_spec

theorem head_choice (b : Fin q → Sector q 1) (i j : Fin q) (s t : Occ q (n+1))
    (he : Sym.cons i s = Sym.cons j t)
    (ih : ∀ k (u : Occ q n), word b (n+1) (Sym.cons k u) = create (b k) (word b n u)) :
    create (b i) (word b (n+1) s) = create (b j) (word b (n+1) t) := by
  by_cases e : i = j
  · subst j
    rw [(Sym.cons_inj_right _ _ _).mp he]
  have hm : i ∈ t := (Sym.mem_cons.mp (he ▸ Sym.mem_cons_self i s)).resolve_left e
  obtain ⟨u,rfl⟩ := Sym.exists_cons_of_mem hm
  rw [Sym.cons_swap j i] at he
  rw [(Sym.cons_inj_right _ _ _).mp he, ih, ih, commute]

/-- Occupation products are independent of the order of creation. -/
theorem word_cons (b : Fin q → Sector q 1) (i : Fin q) (s : Occ q n) :
    word b (n+1) (Sym.cons i s) = create (b i) (word b n s) := by
  induction n generalizing i with
  | zero =>
    have h := peel_spec (Sym.cons i s)
    have hs : (peel (Sym.cons i s)).2 = s := Subsingleton.elim _ _
    rw [hs] at h
    change create (b (peel (Sym.cons i s)).1) (word b 0 (peel (Sym.cons i s)).2) = _
    rw [hs, ← (Sym.cons_inj_left _ _ _).mp h]
  | succ m ih =>
    rw [word]
    exact head_choice b _ _ _ _ (peel_spec (Sym.cons i s)).symm ih

end ParticleLoss.Occupation
