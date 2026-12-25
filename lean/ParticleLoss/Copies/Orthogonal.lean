/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Copies.Independence
import Mathlib.Tactic

/-! # Joint orthogonality after rotating and normalizing the errors -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Copies
open Finset Matrix ParticleLoss.Bound
open scoped ComplexConjugate ComplexOrder
variable {I A E : Type} {K : ℕ} [Fintype A] [Fintype E] [DecidableEq E]
variable {V : Split I A E} {W : Fin K → I → ℂ} {G : E → E → ℂ}
variable {U : Matrix E E ℂ} {d : E → ℝ}

omit [DecidableEq E] in
theorem joint_entry (V : Split I A E) (W : Fin K → I → ℂ) (U : Matrix E E ℂ)
    (d : E → ℝ) (k l : Fin K) (e f : E) :
    ((normalized V W U d)ᴴ * normalized V W U d) (k,e) (l,f) =
      ((mixed V W U k)ᴴ * mixed V W U l) e f /
        ((Real.sqrt (d e) : ℂ) * (Real.sqrt (d f) : ℂ)) := by
  simp only [Matrix.mul_apply,conjTranspose_apply,normalized,Matrix.of_apply,
    ← starRingEnd_apply,map_div₀,Complex.conj_ofReal,div_mul_div_comm,Finset.sum_div]

theorem orthogonal_proof (hc : Common V W G) (hd : Resolves G U d) :
    (normalized V W U d)ᴴ * normalized V W U d = 1 := by
  ext ⟨k,e⟩ ⟨l,f⟩
  rw [joint_entry,rotated_proof hc hd, Matrix.one_apply]
  by_cases h : k = l
  · subst l
    by_cases he : e = f
    · subst f
      have ne := Complex.ofReal_ne_zero.mpr (hd.positive e).ne'
      simp only [↓reduceIte, diagonal_apply_eq, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hd.positive e).le, div_self ne]
    · simp [he]
  · simp [h]

/-- One mutually orthogonal isometric copy of the code for each loss label.
No further simulation is needed in this case. -/
theorem independent_copies_proof [Fintype I] [DecidableEq A] (hp : 0 < K) (h : Corrects V W)
    (hi : LinearIndependent ℂ (errors V W)) :
    ∃ G U d, Common V W G ∧ Resolves G U d ∧
      (normalized V W U d)ᴴ * normalized V W U d = 1 := by
  obtain ⟨G,hc⟩ := recovery_common h
  obtain ⟨U,d,hd⟩ := diagonalize_proof hp hc hi
  exact ⟨G,U,d,hc,hd,orthogonal_proof hc hd⟩

theorem counting_bound_proof [Fintype I] [DecidableEq A] (h : Corrects V W)
    (hi : LinearIndependent ℂ (errors V W)) :
    K * Fintype.card E ≤ Fintype.card A := by
  by_cases hz : K = 0
  · simp [hz]
  obtain ⟨_,U,d,_,_,ho⟩ := independent_copies_proof (Nat.pos_of_ne_zero hz) h hi
  let C := normalized V W U d
  have hr := (Matrix.rank_mul_le_right Cᴴ C).trans C.rank_le_card_height
  rw [show Cᴴ * C = 1 from ho, Matrix.rank_one,Fintype.card_prod,Fintype.card_fin] at hr
  exact hr

end ParticleLoss.Copies
