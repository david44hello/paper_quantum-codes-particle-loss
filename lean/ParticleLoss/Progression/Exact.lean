/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Progression.Extract
public import ParticleLoss.SquareFree.Statements
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Progression
open Finset Nested
open scoped ComplexConjugate

variable {q n m r N t K : ℕ}

theorem exact_of_resolution_proof (hq : N ≤ q) (ht : 1 ≤ t) (hh : 2*t < N)
    (P : Resolution q N) :
    ∃ K, 0 < K ∧ 0 < q.choose t ∧ K * q.choose t = q.choose (N-t) ∧
      (∀ fermion, Maximum q N t fermion K) ∧
      ∃ W : Fin K → Sector q N → ℂ, Corrects (splitLoss q N t true) W ∧
        ∀ x : Fin K → ℂ, (∑ k, x k * conj (x k)) = 1 →
        ∀ T S : Sector q t, let v := splitLoss q N t true (encode W x)
        marginal v v T S = if T = S then (q.choose t : ℂ)⁻¹ else 0 := by
  obtain ⟨K, ⟨D⟩⟩ := extract_design_proof hq ht hh P
  let ω : Sector q N → ℂ := fun _ => 1
  have hω : Phases D ω := by intro B _; simp [ω]
  obtain ⟨hk,htq,hkq⟩ := dimension D
  refine ⟨K,hk,htq,hkq,?_,word D ω,(nested_code D hω true).1,?_⟩
  · intro fermion
    obtain ⟨hw,hu⟩ := SquareFree.optimal_design D hω fermion
    exact ⟨⟨word D ω,hw⟩,hu⟩
  · exact superposition_marginal D hω true

theorem progression_proof (ht : 1 ≤ t) (hh : 2*t < N) (hres : CompleteResolutionInput N) :
    ∃ q₀, ∀ q : ℕ, q₀ < q → Nat.ModEq (modulus N) q N →
    ∃ K, 0 < K ∧ 0 < q.choose t ∧ K * q.choose t = q.choose (N-t) ∧
      (∀ fermion, Maximum q N t fermion K) ∧
      ∃ W : Fin K → Sector q N → ℂ, Corrects (splitLoss q N t true) W ∧
        ∀ x : Fin K → ℂ, (∑ k, x k * conj (x k)) = 1 →
        ∀ T S : Sector q t, let v := splitLoss q N t true (encode W x)
        marginal v v T S = if T = S then (q.choose t : ℂ)⁻¹ else 0 := by
  obtain ⟨q₀,h⟩ := hres
  refine ⟨max q₀ N, ?_⟩
  intro q hq hm
  obtain ⟨P⟩ := h q (by omega) hm
  exact exact_of_resolution_proof (by omega) ht hh P

end ParticleLoss.Progression
