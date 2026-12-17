/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Physical.Maps
public import ParticleLoss.Links.Statements
import Mathlib.Tactic

/-! # The return channel on arbitrary logical matrices -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Physical
open Finset Matrix Entropy Input
open scoped ComplexConjugate ComplexOrder
variable {I A E S : Type} {K q N t : ℕ}
variable [Fintype I] [Fintype A] [Fintype E] [DecidableEq I] [DecidableEq A]
variable {V : Split I A E} {W : Fin K → I → ℂ}

variable [Fintype S]

def decoded (V : Split I A E) (W : Fin K → I → ℂ) (F : S → Matrix (Fin K) A ℂ)
    (x y k l : Fin K) : ℂ :=
  ∑ s, ∑ e, decode (fun t i j => F t i j) (V (W k)) s x e *
    conj (decode (fun t i j => F t i j) (V (W l)) s y e)

omit [DecidableEq A] in
theorem result (hl : LinearSplit V) (F : S → Matrix (Fin K) A ℂ)
    (X : Matrix (Fin K) (Fin K) ℂ) (x y : Fin K) :
    send F (send (keep V) (insertCode W X)) x y =
      ∑ k, ∑ l, X k l * decoded V W F x y k l := by
  let Z (p : S × E) := F p.1 * keep V p.2 * columns W
  have elem (p : S × E) (i j : Fin K) :
      Z p i j = decode (fun t a b => F t a b) (V (W j)) p.1 i p.2 := by
    rw [show Z p = F p.1 * (keep V p.2 * columns W) from Matrix.mul_assoc ..]
    simp only [decode,Matrix.mul_apply,columns,keep,of_apply]
    exact sum_congr rfl fun a _ => congrArg (F p.1 i a * ·) (hl (W j) a p.2).symm
  have calcZ : send F (send (keep V) (insertCode W X)) = ∑ p, Z p * X * (Z p)ᴴ := by
    rw [← cascade]
    simp only [send,Z,insertCode,conjTranspose_mul,Matrix.mul_assoc]
  have coeff (k l : Fin K) : decoded V W F x y k l =
      ∑ p : S × E, Z p x k * conj (Z p y l) := by
    simp only [decoded,Fintype.sum_prod_type,elem]
  rw [calcZ, Matrix.sum_apply]
  simp only [coeff, Finset.mul_sum]
  conv_rhs =>
    arg 2
    ext k
    rw [sum_comm]
  rw [sum_comm (s := (univ : Finset (Fin K))) (t := (univ : Finset (S × E)))]
  refine sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_apply,sum_comm (s := (univ : Finset (Fin K))) (t := (univ : Finset (Fin K)))]
  refine sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_apply,Finset.sum_mul,conjTranspose_apply,starRingEnd_apply]
  exact sum_congr rfl fun k _ => by ring

theorem reencode_proof (hl : LinearSplit V) (h : Corrects V W) :
    ∃ (S : Type) (_ : Fintype S) (F : S → Matrix I A ℂ), IsChannel F ∧
      ∀ M, Supported W M → send F (send (keep V) M) = M := by
  obtain ⟨ho,S,fs,R,hr⟩ := h
  let F := fun s => Matrix.of (R s)
  have ht := (trace_iff F).mp hr.1
  refine ⟨S,fs,fun s => columns W * F s,?_,?_⟩
  · unfold IsChannel
    simp only [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (columns W)ᴴ (columns W),
      isometry ho,Matrix.one_mul]
    exact ht
  intro M hm
  obtain ⟨X,rfl⟩ := (supported_iff_proof ho M).mp hm
  have he : send F (send (keep V) (insertCode W X)) = X := by
    ext x y
    rw [result hl]
    exact Links.all_matrices hr X x y
  calc
    _ = insertCode W (send F (send (keep V) (insertCode W X))) := by
      unfold insertCode
      simp only [send, Matrix.sum_mul,Matrix.mul_sum,conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [he]

end ParticleLoss.Physical
