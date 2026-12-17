/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Copies.Orthogonal

/-! # Counting the orthogonal copies when the restricted errors
are linearly independent. -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Copies
open Finset Matrix
open scoped ComplexConjugate ComplexOrder
variable {I A E : Type} {K : ℕ} [Fintype A] [Fintype E] [DecidableEq E]
variable {V : Split I A E} {W : Fin K → I → ℂ} {G : E → E → ℂ}
variable {U : Matrix E E ℂ} {d : E → ℝ}

omit [DecidableEq E] in
theorem independent_iff (hp : 0 < K) (hc : Common V W G) :
    LinearIndependent ℂ (errors V W) ↔ (Matrix.of G)ᵀ.PosDef := by
  exact independent_iff_proof hp hc

theorem diagonalize (hp : 0 < K) (hc : Common V W G) (hi : LinearIndependent ℂ (errors V W)) :
    ∃ U d, Resolves G U d := by
  exact diagonalize_proof hp hc hi

theorem rotated (hc : Common V W G) (hd : Resolves G U d) (k l : Fin K) :
    (mixed V W U k)ᴴ * mixed V W U l =
      if k = l then diagonal (fun e => (d e : ℂ)) else 0 := by
  exact rotated_proof hc hd k l

theorem orthogonal (hc : Common V W G) (hd : Resolves G U d) :
    (normalized V W U d)ᴴ * normalized V W U d = 1 := by
  exact orthogonal_proof hc hd

/-- One mutually orthogonal isometric copy of the code for each loss label.
No further simulation is needed in this case. -/
theorem independent_copies [Fintype I] [DecidableEq A] (hp : 0 < K) (h : Corrects V W)
    (hi : LinearIndependent ℂ (errors V W)) :
    ∃ G U d, Common V W G ∧ Resolves G U d ∧
      (normalized V W U d)ᴴ * normalized V W U d = 1 := by
  exact independent_copies_proof hp h hi

theorem counting_bound [Fintype I] [DecidableEq A] (h : Corrects V W)
    (hi : LinearIndependent ℂ (errors V W)) :
    K * Fintype.card E ≤ Fintype.card A := by
  exact counting_bound_proof h hi

end ParticleLoss.Copies
