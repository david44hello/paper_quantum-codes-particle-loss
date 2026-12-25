/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Symmetric.Model
import Mathlib.Tactic

/-! # The one-particle trace and its kernel -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Symmetric
open Finset ParticleLoss.TwoMode
open scoped ComplexConjugate
variable {N K M n r p : ℕ}

variable {C : Encoder K}

private def liftTrace (X : ℕ → Word) : ℕ → Word
  | 0 => fun _ => 0
  | i+1 => fun j => match j with
    | 0 => 0
    | k+1 => X i k - liftTrace X i k

theorem trace_onto (N : ℕ) (X : ℕ → Word) :
    ∃ A : ℕ → Word, ∀ i < N, ∀ j < N, reduceOne A i j = X i j := by
  refine ⟨liftTrace X,?_⟩
  intro i _ j _
  change liftTrace X i j + (X i j - liftTrace X i j) = X i j
  ring

theorem kernel_iff (N : ℕ) (A : ℕ → Word) :
    (∀ i < N, ∀ j < N, reduceOne A i j = 0) ↔
    ∃ v : Word, (∀ i, 2*N < i → v i = 0) ∧ Signed N A v := by
  constructor
  · intro zero
    let H : ℕ → Word := fun i j => (-1)^j * A i (N-j)
    have shift : ∀ i < N, ∀ j < N, H (i+1) j = H i (j+1) := by
      intro i hi j hj
      have eq := zero i hi (N-(j+1)) (by omega)
      rw [reduceOne,show N-(j+1)+1=N-j by omega] at eq
      unfold H
      rw [pow_succ]
      linear_combination (-1:ℂ)^j * eq
    obtain ⟨f,hf⟩ := window_of_shift H shift
    refine ⟨fun j => if j ≤ 2*N then f j else 0,fun i hi => ite_eq_right (by omega),?_⟩
    intro i hi j hj
    change (if i+j ≤ 2*N then f (i+j) else 0) = _
    rw [ite_eq_left (by omega : i+j ≤ 2*N)]
    exact hf i hi j hj
  · rintro ⟨v,_,hv⟩ i hi j hj
    have a := hv i hi.le (N-j) (by omega)
    have b := hv (i+1) hi (N-(j+1)) (by omega)
    rw [Nat.sub_sub_self hj.le,show N-j = N-(j+1)+1 by omega,pow_succ] at a
    rw [Nat.sub_sub_self hj,show i+1+(N-(j+1)) = i+(N-(j+1)+1) by omega] at b
    apply mul_left_cancel₀ (show (-1:ℂ)^(N-(j+1)) ≠ 0 by simp)
    rw [mul_zero,reduceOne]
    linear_combination a - b

theorem centered_square (orth : Orthonormal N C) (i j : ℕ) (hi : i ≤ N) (hj : j ≤ N) :
    let c := (K:ℂ)/(N+1)
    pair N (centered N C i) (centered N C j) =
      (1-2*c) * projector C i j + c^2 * delta N i j := by
  dsimp only
  rw [centered_gram orth i j hi hj,centered_eq N C i j]
  ring

theorem projector_trace (orth : Orthonormal N C) :
    (∑ i ∈ range (N+1), weight N i * projector C i i) = K := by
  simp only [projector, mul_sum, ← mul_assoc]
  rw [sum_comm]
  change (∑ k, pair N (C k) (C k)) = _
  simp [orth.2]

theorem trace_square (orth : Orthonormal N C) :
    squareTrace N (centered N C) = (K:ℂ)*(1-(K:ℂ)/(N+1)) := by
  let c := (K:ℂ)/(N+1)
  have term (i : ℕ) (hi : i ∈ range (N+1)) :
      weight N i * pair N (centered N C i) (centered N C i) =
        (1-2*c) * (weight N i * projector C i i) + c^2 := by
    have le := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [centered_square orth _ _ le le]
    change weight N i * ((1-2*c)*projector C i i + c^2*delta N i i) = _
    rw [mul_add, mul_left_comm, mul_left_comm _ (c^2)]
    simp only [delta,↓reduceIte,mul_inv_cancel₀ (weight_ne le),mul_one]
  rw [squareTrace, sum_congr rfl term, sum_add_distrib, ← mul_sum, projector_trace orth,
    sum_const, card_range, nsmul_eq_mul, Nat.cast_succ]
  have ne : (N:ℂ)+1 ≠ 0 := by exact_mod_cast N.succ_ne_zero
  unfold c
  field_simp
  ring

end ParticleLoss.Symmetric
