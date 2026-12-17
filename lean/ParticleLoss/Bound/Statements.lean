/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Bound.Dimension

@[expose] public section
noncomputable section

namespace ParticleLoss.Bound
open Finset Matrix
open scoped ComplexConjugate

variable {I A E J : Type} {K : ℕ}
variable [Fintype I] [Fintype A] [Fintype E] [Fintype J] [DecidableEq A] [DecidableEq E]

variable {V : Split I A E} {W : Fin K → I → ℂ}
variable {R : J → Matrix E A ℂ} {d : ℝ} {G : E → E → ℂ}

/-- Necessary direction of the correction criterion.
The matrix may have zero eigenvalues. -/
theorem recovery_common (h : Corrects V W) : ∃ G, Common V W G := by
  exact recovery_common_proof h

/-- The further trace scales identity by the sector dimension ratio. -/
theorem trace_ratio (hf : Further V R d) :
    d * Fintype.card E = (Fintype.card A : ℝ) := by
  exact trace_ratio_proof hf

/-- A finite sum of squares for the dimension deficit. -/
theorem residual (hf : Further V R d) (hc : Common V W G) :
    (∑ i, trace (defect R (survivorSum V W) G i * (defect R (survivorSum V W) G i)ᴴ)) =
      ((d : ℂ) - K) * trace (Matrix.of G * (Matrix.of G)ᴴ) := by
  exact residual_proof hf hc

/-- Abstract common-marginal dimension bound with no rank assumption. -/
theorem common_bound (hn : Normalized V) (hf : Further V R d)
    (hw : Orth W) (hc : Common V W G) :
    K * Fintype.card E ≤ Fintype.card A := by
  exact common_bound_proof hn hf hw hc

/-- Abstract form of Theorem 3. The three concrete sector splittings
require separate proofs of normalization and of the further trace identities. -/
theorem code_bound (hn : Normalized V) (hf : Further V R d) (h : Corrects V W) :
    K * Fintype.card E ≤ Fintype.card A := by
  exact code_bound_proof hn hf h

/-- At equality every further trace matrix intertwines the marginals. -/
theorem intertwine (hn : Normalized V) (hf : Further V R d)
    (hw : Orth W) (hc : Common V W G) (hp : 0 < K)
    (heq : K * Fintype.card E = Fintype.card A) (i : J) :
    R i * survivorSum V W = Matrix.of G * R i := by
  exact intertwine_proof hn hf hw hc hp heq i

end ParticleLoss.Bound
