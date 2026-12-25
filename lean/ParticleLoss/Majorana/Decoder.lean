/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Majorana.Gram
public import ParticleLoss.RecoveryCriterion.Decoder
import Mathlib.Tactic

/-! # Recovery independent of the coefficients of the errors -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Majorana
open Finset Nested
open scoped ComplexConjugate

open Matrix RecoveryCriterion

def family (k : Fin 8) : Matrix Occupation Fault ℂ :=
  Matrix.of fun B f => error f (basis k) B

theorem gram (k l : Fin 8) : (family k)ᴴ * family l = if k = l then 1 else 0 := by
  ext e f
  rw [Matrix.mul_apply]
  have he := error_gram_proof l k f e
  simp only [conjTranspose_apply,family,of_apply,← starRingEnd_apply]
  conv_lhs => arg 2; ext i; rw [mul_comm]
  rw [he]
  by_cases h : k = l <;> by_cases g : e = f <;> simp [h,g,eq_comm,Matrix.one_apply]

theorem orth : Orth basis := by
  intro k l
  simpa only [error,and_true] using error_gram_proof k l none none

def recovery : Recovery 8 Occupation (Occupation ⊕ Occupation) :=
  complete (operators family 1 0) 0

theorem neutral : (1 : Matrix Fault Fault ℂ) * 1 * 1 = 1 := by simp

theorem trace_preserving : TP recovery :=
  complete_tp _ _ (projection_square gram neutral _)

variable {E : Type}

theorem expand (w : E → Fault → ℂ) (k : Fin 8) (s : Occupation ⊕ Occupation)
    (j : Fin 8) (e : E) :
    decode recovery (noise w (basis k)) s j e =
      ∑ f, w e f * decode recovery (family k) s j f := by
  simp only [noise,decode,family,of_apply,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem old (w : E → Fault → ℂ) (k j : Fin 8) (B : Occupation) (e : E) :
    decode recovery (noise w (basis k)) (.inl B) j e =
      if j = k then noise w (basis 0) B e else 0 := by
  rw [expand]
  simp only [recovery,old_entry gram neutral]
  by_cases he : j = k <;> simp [he,noise,family]

theorem extra (w : E → Fault → ℂ) (k j : Fin 8) (B : Occupation) (e : E) :
    decode recovery (noise w (basis k)) (.inr B) j e = 0 := by
  rw [expand]
  simp [recovery,new_entry gram neutral]

/-- Only the normalization on the first word is needed. -/
theorem on_code [Fintype E] (w : E → Fault → ℂ)
    (hu : (∑ B, ∑ e, noise w (basis 0) B e * conj (noise w (basis 0) B e)) = 1) :
    Recovers (noise w) basis recovery := by
  refine ⟨trace_preserving,?_⟩
  intro k l j m
  rw [Fintype.sum_sum_type]
  by_cases hj : j = k <;> by_cases hm : m = l <;> simp [old,extra,hj,hm,hu]

theorem correction_proof : Orth basis ∧
    ∃ R : Recovery 8 Occupation (Occupation ⊕ Occupation),
      ∀ (E : Type) [Fintype E] (w : E → Fault → ℂ), Bound.Normalized (noise w) →
        Recovers (noise w) basis R := by
  refine ⟨orth,recovery,?_⟩
  intro E _ w hn
  exact on_code w ((hn (basis 0)).trans (by simpa using orth 0 0))

end ParticleLoss.Majorana
