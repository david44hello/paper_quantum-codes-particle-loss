/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Damping.Conditioning

@[expose] public section
noncomputable section

namespace ParticleLoss.Damping
open Finset Nested
open scoped ComplexConjugate
variable {q N t : ℕ} {I A E : Type} {γ : ℝ}

/-- Erasing tensor positions related by a permutation gives the same
survivor density, including all coherences in signed coordinates. -/
theorem sign_cancels [Fintype E] (V : Split I A E) (neg : Bool)
    (v w : I → ℂ) (a b : A) :
    traceLost (permuted V neg) v w a b = traceLost V v w a b := by
  exact sign_cancels_proof V neg v w a b

/-- Grouping the independent particle trials by their count.
The signs may depend arbitrarily on the erased positions. -/
theorem independent [Fintype E] (γ : ℝ) (neg : Sector N t → Bool) (V : Split I A E)
    (v w : I → ℂ) (a b : A) :
    countBlock γ neg V v w a b = (probability γ N t : ℂ) * traceLost V v w a b := by
  exact independent_proof γ neg V v w a b

theorem count_law (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (N : ℕ) :
    (∀ t, 0 ≤ probability γ N t) ∧ ∑ t ∈ range (N+1), probability γ N t = 1 := by
  exact count_law_proof h₀ h₁ N

/-- For unit input the trace of the count block is its probability in
both square-free sectors. Includes zero and full loss. -/
theorem square_trace (ht : t ≤ N) (γ : ℝ) (neg : Sector N t → Bool) (fermion : Bool)
    (v : Sector q N → ℂ) (hv : ∑ B, v B * conj (v B) = 1) :
    (∑ Y, countBlock γ neg (splitLoss q N t fermion) v v Y Y) = (probability γ N t : ℂ) := by
  exact square_trace_proof ht γ neg fermion v hv

theorem boson_trace (ht : t ≤ N) (γ : ℝ) (v : Boson.Occ q N → ℂ)
    (hv : ∑ B, v B * conj (v B) = 1) :
    (∑ Y, countBlock γ (fun _ : Sector N t => false) (Boson.splitLoss q N t) v v Y Y) =
      (probability γ N t : ℂ) := by
  exact boson_trace_proof ht γ v hv

/-- A mask contributes only on the corresponding weight sector, including
the impossibility of more jumps than excitations. -/
theorem support (γ : ℝ) (v : Sector q N → ℂ) (Y T : Finset (Fin q))
    (hne : damp γ v Y T ≠ 0) :
    Disjoint Y T ∧ Y.card + T.card = N := by
  exact support_proof γ v Y T hne

/-- The surviving and decayed bits give the same factors for every input
occupation at fixed count. -/
theorem amplitude (ht : t ≤ N) (γ : ℝ) (v : Sector q N → ℂ)
    (Y : Sector q (N-t)) (T : Sector q t) :
    damp γ v Y.val T.val =
      (Real.sqrt γ : ℂ)^t * (Real.sqrt (1-γ) : ℂ)^(N-t) *
      (Real.sqrt (N.choose t : ℝ) : ℂ) * splitLoss q N t false v Y T := by
  exact amplitude_proof ht γ v Y T

theorem decay (ht : t ≤ N) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (v w : Sector q N → ℂ)
    (Y Z : Sector q (N-t)) :
    decayBlock γ t v w Y.val Z.val =
      (probability γ N t : ℂ) * traceLost (splitLoss q N t false) v w Y Z := by
  exact decay_proof ht h₀ h₁ v w Y Z

theorem decay_trace (ht : t ≤ N) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (v : Sector q N → ℂ)
    (hv : ∑ B, v B * conj (v B) = 1) :
    (∑ Y : Sector q (N-t), decayBlock γ t v v Y.val Y.val) = (probability γ N t : ℂ) := by
  exact decay_trace_proof ht h₀ h₁ v hv

/-- Conditioning is only defined for positive count probability. -/
theorem conditional (ht : t ≤ N) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (hp : 0 < probability γ N t) (v w : Sector q N → ℂ) (Y Z : Sector q (N-t)) :
    decayBlock γ t v w Y.val Z.val / (probability γ N t : ℂ) =
      traceLost (splitLoss q N t false) v w Y Z := by
  exact conditional_proof ht h₀ h₁ hp v w Y Z

end ParticleLoss.Damping
