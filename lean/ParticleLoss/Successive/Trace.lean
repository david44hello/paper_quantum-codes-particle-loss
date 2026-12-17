/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Successive.Model
public import ParticleLoss.Bound.Symmetry
public import ParticleLoss.Bound.Kraus
import Mathlib.Tactic

/-! # Regrouping the loss registers preserves all input cross terms -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Successive
open Finset Matrix ParticleLoss.Nested ParticleLoss.Boson
open scoped ComplexConjugate
variable {q N s t K : ℕ}

variable {I A B E F J S : Type}

/-- Isometric columns preserve the inner product of any two input vectors. -/
theorem cut_pair [Fintype J] [Fintype F] [Fintype E] [DecidableEq J]
    {L : F → Matrix E J ℂ} (hl : ∑ f, (L f)ᴴ * L f = 1) (v w : J → ℂ) :
    (∑ f, ∑ e, (∑ j, L f e j * v j) * conj (∑ j, L f e j * w j)) =
      ∑ j, v j * conj (w j) := by
  let X : Matrix J Bool ℂ := Matrix.of fun j i => if i then v j else w j
  have eq := congrArg (fun M : Matrix Bool Bool ℂ => M false true) (Bound.matrix_tp hl X)
  simpa only [X, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, ← starRingEnd_apply, Bool.false_eq_true, ↓reduceIte, mul_comm] using eq

theorem trace_law [Fintype B] [Fintype E] [Fintype F] [Fintype J] [DecidableEq J]
    {small : Split I B E} {large : Split I A J} {D : A → Matrix F B ℂ} {L : F → Matrix E J ℂ}
    (split : Regroup small large D L) (hl : ∑ f, (L f)ᴴ * L f = 1) :
    TraceLaw small large D := by
  intro v w a c
  unfold Regroup at split
  simp_rw [split]
  exact cut_pair hl (large v a) (large w c)

theorem prepend_tp [Fintype A] [Fintype F] [Fintype S] [DecidableEq A] [DecidableEq B]
    {D : A → Matrix F B ℂ} {R : Recovery K A S}
    (hd : ∑ a, (D a)ᴴ * D a = 1) (hr : TP R) : TP (prepend D R) := by
  intro b c
  have collapse (f : F) :
      (∑ z, ∑ k, prepend D R (z,f) k b * conj (prepend D R (z,f) k c)) =
        ∑ a, D a f b * conj (D a f c) :=
    Bound.decode_pair hr (fun a j => D a f j) (fun a j => D a f j) b c
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [collapse]
  rw [Finset.sum_comm]
  have eq := congrArg (fun M : Matrix B B ℂ => M c b) hd
  simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, ← starRingEnd_apply,
    Matrix.one_apply, mul_comm, eq_comm (a := c) (b := b)] using eq

theorem prepend_entry [Fintype A] [Fintype B] (D : A → Matrix F B ℂ)
    (R : Recovery K A S) (X : B → E → ℂ) (z : S) (f : F) (x : Fin K) (e : E) :
    decode (prepend D R) X (z,f) x e =
      ∑ a, R z x a * (∑ b, D a f b * X b e) := by
  simp only [decode, prepend, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem expand_pair {T : Type} [Fintype A] [Fintype T] (u v : A → ℂ) (X Y : T → A → ℂ) :
    (∑ t, (∑ a, u a * X t a) * conj (∑ a, v a * Y t a)) =
      ∑ a, ∑ c, (u a * conj (v c)) * (∑ t, X t a * conj (Y t c)) := by
  have term (t : T) :
      (∑ a, u a * X t a) * conj (∑ a, v a * Y t a) =
        ∑ a, ∑ c, (u a * conj (v c)) * (X t a * conj (Y t c)) := by
    rw [map_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro c _
    rw [map_mul]
    ring
  simp_rw [term]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

end ParticleLoss.Successive
