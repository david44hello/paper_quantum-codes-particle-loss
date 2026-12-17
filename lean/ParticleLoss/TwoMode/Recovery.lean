/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.TwoMode.Pair
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace ParticleLoss.TwoMode
open Finset
open scoped ComplexConjugate

theorem swap_pairs {α β γ δ : Type*} (A : Finset α) (B : Finset β)
    (S : Finset γ) (T : Finset δ) (f : α → β → γ → δ → ℂ) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ i ∈ S, ∑ j ∈ T, f a b i j) =
      ∑ i ∈ S, ∑ j ∈ T, ∑ a ∈ A, ∑ b ∈ B, f a b i j := by
  simpa only [Finset.sum_product] using
    (sum_comm (s := A ×ˢ B) (t := S ×ˢ T) (f := fun ab ij => f ab.1 ab.2 ij.1 ij.2))

theorem sq_sum_zero {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℂ)
    (h : (∑ i, ∑ j, f i j * conj (f i j)) = 0) (i : α) (j : β) : f i j = 0 := by
  have hz : (∑ a, ∑ b, Complex.normSq (f a b)) = 0 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum, Complex.ofReal_zero, Complex.mul_conj] using h
  have row := (sum_eq_zero_iff_of_nonneg (fun a _ =>
    sum_nonneg (fun b _ => Complex.normSq_nonneg (f a b)))).mp hz i (mem_univ _)
  exact Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun b _ => Complex.normSq_nonneg (f i b))).mp row j (mem_univ _))

variable {N K r : ℕ} {C : Encoder K} {R : Recovery K r}

private theorem recovery_pair (hN : 1 ≤ N) (h : Recovers N C R)
    (k l : Fin K) (b d : Bool) :
    (∑ a, ∑ x, amplitude N C R a b x k * conj (amplitude N C R a d x l)) =
      pair (N-1) (slice b (C k)) (slice d (C l)) := by
  simp only [amplitude, map_sum, map_mul, sum_mul, mul_sum]
  rw [swap_pairs, sum_comm]
  unfold pair
  rw [Nat.sub_add_cancel hN]
  apply sum_congr rfl
  intro i hi
  have calc_entry (j : ℕ) (hj : j ∈ range N) :
      (∑ a, ∑ x, R a x i * slice b (C k) i * (conj (R a x j) * conj (slice d (C l) j))) =
      (if i = j then weight (N-1) i else 0) * slice b (C k) i * conj (slice d (C l) j) := by
    rw [← h.1 i (mem_range.mp hi) j (mem_range.mp hj)]
    simp only [sum_mul]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro x _
    ring
  rw [sum_congr rfl calc_entry]
  simp [ite_mul, hi]

private theorem scalar_amplitude (h : Recovers N C R) (e : Fin K) (a : Fin r)
    (b : Bool) (x k : Fin K) :
    amplitude N C R a b x k = if x = k then amplitude N C R a b e e else 0 := by
  split
  next hx =>
    subst x
    have hz : (∑ u, ∑ v, (amplitude N C R u v k k - amplitude N C R u v e e) *
        conj (amplitude N C R u v k k - amplitude N C R u v e e)) = 0 := by
      simp only [map_sub, sub_mul, mul_sub, sum_sub_distrib, h.2, ↓reduceIte, and_self]
      ring
    exact sub_eq_zero.mp (sq_sum_zero (fun u v => amplitude N C R u v k k -
      amplitude N C R u v e e) hz a b)
  next hx =>
    apply sq_sum_zero (fun u v => amplitude N C R u v x k) _ a b
    simpa only [hx, and_self, ↓reduceIte] using h.2 k k x x

theorem recovery_flat (hN : 2 ≤ N) (hC : Corrects N C) : ∃ G, Flat N C G := by
  obtain ⟨_,r,R,h⟩ := hC
  rcases isEmpty_or_nonempty (Fin K) with emp | ne
  · exact ⟨0,fun k => isEmptyElim k⟩
  obtain ⟨e⟩ := ne
  refine ⟨fun b d => ∑ a, amplitude N C R a b e e * conj (amplitude N C R a d e e),?_⟩
  intro k l b d
  rw [← recovery_pair (by omega) h]
  by_cases eq : k = l
  · subst l
    simp [fun a b x => scalar_amplitude h e a b x k, ite_mul]
  · simp [fun a b x => scalar_amplitude h e a b x k, fun a b x =>
      scalar_amplitude h e a b x l, ite_mul, eq]

end ParticleLoss.TwoMode
