/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Forms.Dual

/-! # The polynomial action and irreducible dual -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Forms
open Finset Boson Center Invariant
open scoped ComplexConjugate
variable {q N : ℕ} {G : Type} [AddCommGroup G]

theorem read_back (f : Form q N) :
    coordinates N (polynomial f) = f := by
  exact read_back_proof f

theorem homogeneous (p : Poly q) (N : ℕ) :
    p.IsHomogeneous N ↔ polynomial (coordinates N p) = p := by
  exact homogeneous_proof p N

theorem monomial (B : Occ q N) :
    polynomial (fun C => if C = B then 1 else 0) =
      MvPolynomial.monomial B.toMultiset.toFinsupp ((factor B)⁻¹) := by
  exact monomial_proof B

theorem isometry (f g : Form q N) :
    pairing N (polynomial f) (polynomial g) = ∑ B, conj (f B) * g B := by
  exact isometry_proof f g

theorem orthonormal (B C : Occ q N) :
    pairing N (MvPolynomial.monomial B.toMultiset.toFinsupp ((factor B)⁻¹))
      (MvPolynomial.monomial C.toMultiset.toFinsupp ((factor C)⁻¹)) =
      if B = C then 1 else 0 := by
  exact orthonormal_proof B C

theorem differentiation (hn : 1 ≤ N) (f : Form q N) (i : Fin q) :
    MvPolynomial.pderiv i (polynomial f) = polynomial (deriv f i) := by
  exact differentiation_proof hn f i

theorem directional (hn : 1 ≤ N) (f : Form q N) (u : Fin q → ℂ) :
    differential (polynomial f) u = polynomial (fun Y => ∑ i, u i * deriv f i Y) := by
  exact directional_proof hn f u

/-- The dual action has no proper nonzero complex invariant subspace. -/
theorem irreducible (e : Fin q ≃ G) (S : Submodule ℂ (Fin q → ℂ)) (hs : Stable e S) :
    S = ⊥ ∨ S = ⊤ := by
  exact irreducible_proof e S hs

end ParticleLoss.Forms
