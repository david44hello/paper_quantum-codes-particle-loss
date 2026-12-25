/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Nested.Marginal

@[expose] public section
noncomputable section

namespace ParticleLoss.Nested
open Finset
open scoped ComplexConjugate

variable {q N t K : ℕ}

/-- The construction is nonempty even at the lower endpoint q = N
and when exactly half the particles are lost (Theorem 4). -/
theorem full_block (ht : 1 ≤ t) (hh : 2*t ≤ N) : Nonempty (Design N N t 1) := by
  exact full_block_proof ht hh

/-- Number of flags with a specified class (Theorem 4). -/
theorem class_count (D : Design q N t K) (k : Fin K) :
    (classBlocks D k).card * N.choose t = q.choose t := by
  exact class_count_proof D k

/-- Number of flags in the outer system (Theorem 4). -/
theorem total_count (D : Design q N t K) :
    (blocks D).card * N.choose t = q.choose (N-t) := by
  exact total_count_proof D

/-- Inverse lookup uses just the survivor (Theorem 4). -/
theorem inverse_lookup (D : Design q N t K) :
    (∀ k T, lookup D (survivor D k T) = (k,T)) ∧
    ∀ Y, survivor D (lookup D Y).1 (lookup D Y).2 = Y := by
  exact inverse_lookup_proof D

/-- Exact, unrounded dimension and positivity (Theorem 4). -/
theorem dimension (D : Design q N t K) :
    0 < K ∧ 0 < q.choose t ∧ K * q.choose t = q.choose (N-t) := by
  exact dimension_proof D

/-- Separation of different blocks. -/
theorem separation (D : Design q N t K) {B C : Sector q N}
    (hB : B ∈ blocks D) (hC : C ∈ blocks D) (h : B ≠ C) :
    (B.val ∩ C.val).card < N-t ∧ t+1 ≤ (B.val \ C.val).card := by
  exact separation_proof D hB hC h

/-- The class words (5) are orthonormal (Theorem 4). -/
theorem orthogonal (D : Design q N t K) {ω : Sector q N → ℂ} (hω : Phases D ω) :
    Orth (word D ω) := by
  exact orthogonal_proof D hω

/-- Equation (6) in each square-free sector. -/
theorem split_word (D : Design q N t K) (ω : Sector q N → ℂ) (fermion : Bool)
    (k : Fin K) (Y : Sector q (N-t)) (T : Sector q t) :
    splitLoss q N t fermion (word D ω k) Y T =
      if Y = survivor D k T then eta D ω fermion k T * scale (q.choose t) else 0 := by
  exact split_word_proof D ω fermion k Y T

/-- Both unitary identities for the phase-corrected permutation U
(Theorem 4). -/
theorem unitary (D : Design q N t K) {ω : Sector q N → ℂ}
    (hω : Phases D ω) (fermion : Bool) :
    TP (decoder D ω fermion) ∧ ∀ T S k l,
      (∑ Y, decoder D ω fermion T k Y * conj (decoder D ω fermion S l Y)) =
        if k = l ∧ T = S then 1 else 0 := by
  exact unitary_proof D hω fermion

/-- Equation (7), coordinatewise for arbitrary complex inputs. -/
theorem factor (D : Design q N t K) {ω : Sector q N → ℂ}
    (hω : Phases D ω) (fermion : Bool) (x : Fin K → ℂ) (S : Sector q t)
    (k : Fin K) (T : Sector q t) :
    decode (decoder D ω fermion) (splitLoss q N t fermion (encode (word D ω) x)) S k T =
      if S = T then x k * scale (q.choose t) else 0 := by
  exact factor_proof D hω fermion x S k T

/-- Recovery after discarding the syndrome, on all matrix units
(Theorem 4). -/
theorem recover (D : Design q N t K) {ω : Sector q N → ℂ}
    (hω : Phases D ω) (fermion : Bool) :
    Recovers (splitLoss q N t fermion) (word D ω) (decoder D ω fermion) := by
  exact recover_proof D hω fermion

/-- Theorem 4. Perfect correction in both square-free sectors. -/
theorem nested_code (D : Design q N t K) {ω : Sector q N → ℂ}
    (hω : Phases D ω) (fermion : Bool) :
    Corrects (splitLoss q N t fermion) (word D ω) ∧
    K * q.choose t = q.choose (N-t) := by
  exact nested_code_proof D hω fermion

/-- The marginal from (7), including logical cross-terms
(Corollary 5). -/
theorem flat_marginal (D : Design q N t K) {ω : Sector q N → ℂ}
    (hω : Phases D ω) (fermion : Bool) :
    Common (splitLoss q N t fermion) (word D ω)
      (fun T S => if T = S then (q.choose t : ℂ)⁻¹ else 0) := by
  exact flat_marginal_proof D hω fermion

/-- Every unit vector in the encoded space has the uniform marginal
(Corollary 5). -/
theorem superposition_marginal (D : Design q N t K) {ω : Sector q N → ℂ}
    (hω : Phases D ω) (fermion : Bool) (x : Fin K → ℂ)
    (hx : (∑ k, x k * conj (x k)) = 1) (T S : Sector q t) :
    let v := splitLoss q N t fermion (encode (word D ω) x)
    marginal v v T S = if T = S then (q.choose t : ℂ)⁻¹ else 0 := by
  exact superposition_marginal_proof D hω fermion x hx T S

end ParticleLoss.Nested
