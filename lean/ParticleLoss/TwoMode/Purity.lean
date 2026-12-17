/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.TwoMode.Recovery
import Mathlib.Tactic

/-! # The survivor and lost-particle Gram matrices -/
@[expose] public section
noncomputable section
namespace ParticleLoss.TwoMode
open Finset
open scoped ComplexConjugate

variable {K n : ℕ} {C : Encoder K} {G : Gram}

def kernel {α : Type*} [Fintype α] (v : α → Word) (i j : ℕ) : ℂ :=
  ∑ k, v k i * conj (v k j)

def survivor (C : Encoder K) := kernel (fun t : Fin K × Bool => slice t.2 (C t.1))

def purity (G : Gram) := ∑ b, ∑ d, G b d * conj (G b d)

theorem kernel_conj {α : Type*} [Fintype α] (v : α → Word) (i j : ℕ) :
    conj (kernel v i j) = kernel v j i := by
  simp [kernel, mul_comm]

theorem survivor_eq (C : Encoder K) (i j : ℕ) :
    survivor C i j = projector C i j + projector C (i+1) (j+1) := by
  simp [survivor, kernel, Fintype.sum_prod_type, slice, projector,
    sum_add_distrib, add_comm]

theorem kernel_row {α : Type*} [Fintype α] (v : α → Word) (n i j : ℕ) :
    pair n (kernel v i) (kernel v j) =
      ∑ k, ∑ l, v k i * conj (v l j) * pair n (v l) (v k) := by
  unfold pair
  simp only [kernel, map_sum, map_mul, starRingEnd_self_apply, mul_sum]
  simp only [sum_mul]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro r _
  ring

theorem kernel_purity {α : Type*} [Fintype α] (v : α → Word) (n : ℕ) :
    (∑ i ∈ range (n+1), weight n i * pair n (kernel v i) (kernel v i)) =
      ∑ k, ∑ l, pair n (v k) (v l) * conj (pair n (v k) (v l)) := by
  simp only [kernel_row, mul_sum, pair_conj]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  unfold pair
  rw [sum_mul]
  apply sum_congr rfl
  intros
  ring

theorem survivor_purity (h : Flat (n+1) C G) :
    (∑ i ∈ range (n+1), weight n i * pair n (survivor C i) (survivor C i)) =
      K * purity G := by
  unfold survivor
  rw [kernel_purity]
  change ∀ k l b d, pair n (slice b (C k)) (slice d (C l)) =
    if k = l then G b d else 0 at h
  simp only [Fintype.sum_prod_type, h]
  simp [apply_ite, ite_mul, purity, mul_add]

theorem flat_trace (orth : Orthonormal (n+1) C) (h : Flat (n+1) C G) (k : Fin K) :
    G false false + G true true = 1 := by
  have e := orth.2 k k
  have f := h k k false false
  have g := h k k true true
  rw [pair_split] at e
  simp only [Nat.add_sub_cancel, ↓reduceIte] at f g e
  rwa [f, g] at e

theorem survivor_marginal (h : Flat (n+2) C G) (b d : Bool) :
    (∑ r ∈ range (n+1), weight n r * survivor C (r+b.toNat) (r+d.toNat)) =
      K * G b d := by
  calc
    _ = ∑ k, pair (n+1) (slice b (C k)) (slice d (C k)) := by
      simp only [survivor_eq, projector, ← sum_add_distrib, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [pair_split]
      simp only [pair, slice, Bool.toNat_false, Bool.toNat_true, Nat.add_zero,
        Nat.add_right_comm _ 1, mul_add, sum_add_distrib, mul_assoc]
    _ = _ := by
      have hh (k : Fin K) : pair (n+1) (slice b (C k)) (slice d (C k)) = G b d :=
        by simpa using h k k b d
      simp [hh]

end ParticleLoss.TwoMode
