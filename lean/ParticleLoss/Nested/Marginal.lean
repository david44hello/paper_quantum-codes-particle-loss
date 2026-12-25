/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Nested.Decoder
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Nested
open Finset
open scoped ComplexConjugate

variable {q N t K : ℕ}

theorem marginal_combination {A E : Type} [Fintype A] (v : Fin K → A → E → ℂ)
    (x y : Fin K → ℂ) (T S : E) :
    marginal (fun a e => ∑ k, x k * v k a e) (fun a e => ∑ l, y l * v l a e) T S =
      ∑ k, ∑ l, x k * conj (y l) * marginal (v k) (v l) T S := by
  simp only [marginal, map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intros
  ring

theorem superposition_marginal_proof (D : Design q N t K) {ω : Sector q N → ℂ}
    (hω : Phases D ω) (fermion : Bool) (x : Fin K → ℂ)
    (hx : (∑ k, x k * conj (x k)) = 1) (T S : Sector q t) :
    let v := splitLoss q N t fermion (encode (word D ω) x)
    marginal v v T S = if T = S then (q.choose t : ℂ)⁻¹ else 0 := by
  dsimp only
  have h : splitLoss q N t fermion (encode (word D ω) x) =
      fun Y T => ∑ k, x k * splitLoss q N t fermion (word D ω k) Y T :=
    funext fun Y => funext fun T => split_encode x (word D ω) fermion Y T
  rw [h, marginal_combination (fun k => splitLoss q N t fermion (word D ω k))]
  have hG := flat_marginal_proof D hω fermion
  unfold Common at hG
  simp only [hG, mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  by_cases ht : T = S
  · simp only [ht, ↓reduceIte, ← sum_mul, hx, one_mul]
  · simp [ht]

end ParticleLoss.Nested
