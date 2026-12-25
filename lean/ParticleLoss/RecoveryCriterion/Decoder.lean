/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.RecoveryCriterion.Inverse
public import ParticleLoss.Bound.Purity
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.RecoveryCriterion
open Finset Matrix ParticleLoss.Bound
open scoped ComplexConjugate

variable {q N t K : ℕ} {I A E : Type} [Fintype I] [Fintype A] [Fintype E]
variable [DecidableEq A] [DecidableEq E]

theorem complete_tp (R : Fin K → Matrix A A ℂ) (j : Fin K)
    (hp : projectionSum R * projectionSum R = projectionSum R) : TP (complete R j) := by
  have he : projectionSum R + (1 - projectionSum R)ᴴ * (1 - projectionSum R) = 1 := by
    rw [conjTranspose_sub, projection_adjoint, conjTranspose_one, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hp, sub_self, sub_zero, add_sub_cancel]
  intro a b
  have hm := congrArg (fun M : Matrix A A ℂ => M b a) he
  rw [Fintype.sum_sum_type]
  conv_lhs => lhs; rw [sum_comm]
  simpa only [complete, ite_mul, zero_mul, sum_ite_eq, sum_ite_eq', mem_univ, ↓reduceIte, projectionSum,
    Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply,
    conjTranspose_apply, starRingEnd_apply, mul_comm, eq_comm] using hm

variable {X : Fin K → Matrix A E ℂ} {G H : Matrix E E ℂ}

theorem old_entry (gram : ∀ k l, (X k)ᴴ * X l = if k = l then G else 0)
    (hi : G * H * G = G) (j k l : Fin K) (b : A) (e : E) :
    decode (complete (operators X H j) j) (X l) (.inl b) k e =
    if k = l then X j b e else 0 := by
  change (operators X H j k * X l) b e = _
  rw [action gram hi]
  by_cases hk : k = l <;> simp [hk]

theorem new_entry (gram : ∀ k l, (X k)ᴴ * X l = if k = l then G else 0)
    (hi : G * H * G = G) (j k l : Fin K) (b : A) (e : E) :
    decode (complete (operators X H j) j) (X l) (.inr b) k e = 0 := by
  by_cases hk : k = j
  · subst k
    simp only [decode, complete, ↓reduceIte]
    change (((1 : Matrix A A ℂ) - projectionSum (operators X H j)) * X l : Matrix A E ℂ) b e = 0
    rw [Matrix.sub_mul, Matrix.one_mul, projection_action gram hi, sub_self, Matrix.zero_apply]
  · simp [decode, complete, hk]

theorem recover_entries (gram : ∀ k l, (X k)ᴴ * X l = if k = l then G else 0)
    (hi : G * H * G = G) (j : Fin K) (hunit : (∑ a, ∑ e, X j a e * conj (X j a e)) = 1)
    (k l x y : Fin K) :
    (∑ s, ∑ e, decode (complete (operators X H j) j) (X k) s x e *
        conj (decode (complete (operators X H j) j) (X l) s y e)) =
      if x = k ∧ y = l then 1 else 0 := by
  rw [Fintype.sum_sum_type]
  by_cases hx : x = k <;> by_cases hy : y = l <;>
    simp [new_entry gram hi, old_entry gram hi, hx, hy, hunit]

theorem common_corrects_proof {V : Split I A E} {W : Fin K → I → ℂ} {G : E → E → ℂ}
    (hk : 0 < K) (hn : Normalized V) (ho : Orth W) (hc : Common V W G) :
    Corrects V W := by
  let X := fun k => Matrix.of (V (W k))
  let M := (Matrix.of G)ᵀ
  have gram (k l : Fin K) : (X k)ᴴ * X l = if k = l then M else 0 :=
    gram_pair hc k l
  obtain ⟨H,hi⟩ := inner_inverse M
  let j : Fin K := ⟨0,hk⟩
  have hunit : (∑ a, ∑ e, X j a e * conj (X j a e)) = 1 := by
    simp only [X, of_apply, hn (W j), ho j j, ↓reduceIte]
  exact ⟨ho,A ⊕ A,inferInstance,complete (operators X H j) j,
    complete_tp _ j (projection_square gram hi j), recover_entries gram hi j hunit⟩

end ParticleLoss.RecoveryCriterion
