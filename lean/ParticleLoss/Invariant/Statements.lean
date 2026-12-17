/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Invariant.Code

@[expose] public section
noncomputable section

namespace ParticleLoss.Invariant
open Finset Boson Center Equality
open scoped ComplexConjugate
variable {q N K : ℕ} {G : Type} [AddCommGroup G]

/-- Character invariance is exactly the zero-sum support condition. -/
theorem fixed_iff (e : Fin q ≃ G) (f : Form q N) :
    Fixed e f ↔ (∀ a B, f (shift e a B) = f B) ∧
      ∀ B, charge e B ≠ 0 → f B = 0 := by
  exact fixed_iff_proof e f

theorem dual_scalar (e : Fin q ≃ G) (M : Fin q → Fin q → ℂ)
    (ht : ∀ a i j, M (move e a i) (move e a j) = M i j)
    (hp : ∀ (χ : AddChar G ℂ) i j, χ (-(e i)) * M i j = χ (-(e j)) * M i j) :
    ∃ c : ℂ, ∀ i j, M i j = if i = j then c else 0 := by
  exact dual_scalar_proof e M ht hp

/-- The survivor coordinates are copies of the dual action. -/
theorem dual_copies (h : Geometry G N) (e : Fin q ≃ G) (Z : Rows e N) (i : Fin q) :
    (∀ a, shift e a (label e N (Z,i)) = label e N (Z,move e a i)) ∧
    (∀ χ : AddChar G ℂ, χ (charge e (label e N (Z,i))) = χ (-(e i))) ∧
    ∀ z : ℂ, z^N = 1 → z^(N-1) = z⁻¹ := by
  exact dual_copies_proof h e Z i

/-- Each intertwiner has exactly one free entry per centered row. -/
theorem tables (h : Geometry G N) (e : Fin q ≃ G) (U : Table q N) :
    Intertwines e N U ↔ ∃! u : Rows e N → ℂ, Pattern e N u U := by
  exact tables_proof h e U

theorem derivative (h : Geometry G N) (e : Fin q ≃ G) (f : Form q N) :
    Fixed e f ↔ Intertwines e N (deriv f) := by
  exact derivative_proof h e f

/-- Differentiation identifies the invariant space with the full space
of equivariant maps, including the repeated-occupation cases. -/
theorem inverse_derivative (h : Geometry G N) (e : Fin q ≃ G) (U : Table q N)
    (hu : Intertwines e N U) :
    ∃! f : Form q N, Fixed e f ∧ deriv f = U := by
  exact inverse_derivative_proof h e U hu

theorem derivative_trace (hN : 1 ≤ N) (f g : Form q N) :
    (∑ i, ∑ Y, conj (deriv f i Y) * deriv g i Y) =
      (N : ℂ) * ∑ B, conj (f B) * g B := by
  exact derivative_trace_proof hN f g

theorem scalar_gram (h : Geometry G N) (e : Fin q ≃ G) {f g : Form q N}
    (hf : Fixed e f) (hg : Fixed e g) (i j : Fin q) :
    (∑ Y, conj (deriv f i Y) * deriv g j Y) =
      if i = j then ((N : ℂ) / q) * ∑ B, conj (f B) * g B else 0 := by
  exact scalar_gram_proof h e hf hg i j

/-- An orthonormal basis of the entire invariant space, a bijective
survivor decoder and an upper bound against all competing encoders. -/
theorem code (h : Geometry G N) (e : Fin q ≃ G) :
    ∃ K, ∃ W : Fin K → Form q N, (∀ k, Fixed e (W k)) ∧
      (∀ f : Form q N, Fixed e f ↔ ∃ x, encode W x = f) ∧
      K*q = (q+N-2).choose (N-1) ∧ Corrects (splitLoss q N 1) W ∧
      (∃ b : Fin K × Occ q 1 ≃ Occ q (N-1),
        ∀ k Y T, splitLoss q N 1 (W k) Y T = if Y = b (k,T) then scale q else 0) ∧
      ∀ J, ∀ V : Fin J → Form q N, Corrects (splitLoss q N 1) V → J ≤ K := by
  exact code_proof h e

end ParticleLoss.Invariant
