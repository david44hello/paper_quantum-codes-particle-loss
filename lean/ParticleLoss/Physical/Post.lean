/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Physical.Maps
import Mathlib.Tactic

/-! # A trace-preserving inverse of the encoding on its range -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Physical
open Finset Matrix Entropy Input
open scoped ComplexConjugate ComplexOrder
variable {I A E S : Type} {K q N t : ℕ}
variable [Fintype I] [Fintype A] [Fintype E] [DecidableEq I] [DecidableEq A]
variable {V : Split I A E} {W : Fin K → I → ℂ}

def discard (b : Fin K) (i : I) : Matrix (Fin K) I ℂ :=
  Matrix.of fun k j => if k = b ∧ j = i then 1 else 0

theorem discard_tp (b : Fin K) :
    ∑ i : I, (discard b i)ᴴ * discard b i = 1 := by
  ext a c
  by_cases eq : a = c
  · subst c
    simp [Matrix.sum_apply,Matrix.mul_apply,discard,ite_and]
  · simp [Matrix.sum_apply,Matrix.mul_apply,discard,ite_and,eq]

def inverse (W : Fin K → I → ℂ) (b : Fin K) : Option I → Matrix (Fin K) I ℂ
  | none => (columns W)ᴴ
  | some i => discard b i * (1 - projector W)

theorem inverse_tp (ho : Orth W) (b : Fin K) : IsChannel (inverse W b) := by
  let Q : Matrix I I ℂ := 1 - projector W
  have idemp : projector W * projector W = projector W := by
    unfold projector
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (columns W)ᴴ,isometry ho,Matrix.one_mul]
  have sq : Qᴴ * Q = Q := by
    have self : (projector W)ᴴ = projector W := by
      rw [projector,conjTranspose_mul,conjTranspose_conjTranspose]
    rw [show Q = 1 - projector W from rfl,conjTranspose_sub,self,conjTranspose_one,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,idemp,sub_self,sub_zero]
  have eq (i : I) : (inverse W b (some i))ᴴ * inverse W b (some i) =
      Qᴴ * ((discard b i)ᴴ * discard b i) * Q := by
    simp only [inverse,Q,conjTranspose_mul,Matrix.mul_assoc]
  rw [IsChannel,Fintype.sum_option]
  simp only [eq,← Matrix.mul_sum,← Matrix.sum_mul,discard_tp,Matrix.mul_one,sq]
  change ((columns W)ᴴ)ᴴ * (columns W)ᴴ + Q = 1
  rw [conjTranspose_conjTranspose]
  exact add_sub_cancel _ _

theorem inverse_action (ho : Orth W) (b : Fin K) (X : Matrix (Fin K) (Fin K) ℂ) :
    send (inverse W b) (insertCode W X) = X := by
  have hz (i : I) : inverse W b (some i) * columns W = 0 := by
    rw [inverse,Matrix.mul_assoc, Matrix.sub_mul,Matrix.one_mul,projector,
      Matrix.mul_assoc (columns W),isometry ho,Matrix.mul_one,sub_self,Matrix.mul_zero]
  have eq (s) : inverse W b s * insertCode W X * (inverse W b s)ᴴ =
      (inverse W b s * columns W) * X * (inverse W b s * columns W)ᴴ := by
    simp only [insertCode,conjTranspose_mul,Matrix.mul_assoc]
  simp only [send,Fintype.sum_option,eq,hz,Matrix.zero_mul,sum_const_zero,add_zero]
  rw [inverse,isometry ho,Matrix.one_mul,conjTranspose_one,Matrix.mul_one]

end ParticleLoss.Physical
