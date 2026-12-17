/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Physical.Model
import Mathlib.Tactic

/-! # Encoding, support and composition of recovery maps -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Physical
open Finset Matrix Entropy Input
open scoped ComplexConjugate ComplexOrder
variable {I A E S : Type} {K q N t : ℕ}
variable [Fintype I] [Fintype A] [Fintype E] [DecidableEq I] [DecidableEq A]
variable {V : Split I A E} {W : Fin K → I → ℂ}

omit [DecidableEq I] in
theorem isometry (ho : Orth W) : (columns W)ᴴ * columns W = 1 := by
  ext k l
  have he := ho l k
  simpa only [Matrix.mul_apply, Matrix.one_apply, columns, of_apply, conjTranspose_apply,
    starRingEnd_apply, mul_comm, eq_comm] using he

omit [DecidableEq I] in
theorem supported_iff_proof (ho : Orth W) (M : Matrix I I ℂ) :
    Supported W M ↔ ∃ X, M = insertCode W X := by
  constructor
  · intro h
    refine ⟨(columns W)ᴴ * M * columns W,?_⟩
    simpa only [insertCode,projector,Matrix.mul_assoc] using
      (show M = projector W * M * projector W from h.symm)
  · rintro ⟨X,rfl⟩
    have he : projector W * columns W = columns W := by
      rw [projector,Matrix.mul_assoc,isometry ho,Matrix.mul_one]
    have hf : (columns W)ᴴ * projector W = (columns W)ᴴ := by
      rw [projector,← Matrix.mul_assoc,isometry ho,Matrix.one_mul]
    rw [Supported,insertCode,← Matrix.mul_assoc,← Matrix.mul_assoc,he,
      Matrix.mul_assoc _ (columns W)ᴴ,hf]

variable {J : Type} [Fintype S] [Fintype J]

omit [Fintype A] in
theorem trace_iff (F : S → Matrix (Fin K) A ℂ) :
    TP (fun s k a => F s k a) ↔ IsChannel F := by
  constructor
  · intro h
    ext a b
    simpa only [Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,starRingEnd_apply,
      Matrix.one_apply,mul_comm,eq_comm] using h b a
  · intro h a b
    have he := congrArg (fun M : Matrix A A ℂ => M b a)
      (show (∑ s, (F s)ᴴ * F s) = 1 from h)
    simpa only [Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,starRingEnd_apply,
      Matrix.one_apply,mul_comm,eq_comm] using he

omit [DecidableEq I] [DecidableEq A] [Fintype E] in
theorem cascade (F : S → Matrix I A ℂ) (G : J → Matrix E I ℂ) (M : Matrix A A ℂ) :
    send (fun p : J × S => G p.1 * F p.2) M = send G (send F M) := by
  simp only [send,Fintype.sum_prod_type,conjTranspose_mul,Matrix.mul_assoc,
    Matrix.mul_sum,Matrix.sum_mul]

omit [Fintype A] in
theorem compose_tp {F : S → Matrix I A ℂ} {G : J → Matrix E I ℂ}
    (hf : IsChannel F) (hg : IsChannel G) :
    IsChannel (fun p : J × S => G p.1 * F p.2) := by
  unfold IsChannel at *
  rw [Fintype.sum_prod_type,sum_comm]
  rw [← hf]
  refine sum_congr rfl fun s _ => ?_
  simp only [conjTranspose_mul,Matrix.mul_assoc]
  simp_rw [← Matrix.mul_assoc (G _)ᴴ (G _) (F s)]
  rw [← Matrix.mul_sum,← Matrix.sum_mul,hg,Matrix.one_mul]

end ParticleLoss.Physical
