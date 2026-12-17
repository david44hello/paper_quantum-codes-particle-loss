/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Equality.Overlap
import Mathlib.Tactic

/-! # Uniform lost and survivor states at equality -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Equality
open Finset Matrix ParticleLoss.Bound ParticleLoss.Boson
open scoped ComplexConjugate
variable {q N K : ℕ}

variable {W : Fin K → Occ q N → ℂ}

theorem card_survivors (hq : 1 ≤ q) (hN : 3 ≤ N)
    (eq : K * q = (q+N-2).choose (N-1)) :
    K * q = Fintype.card (Occ q (N-1)) ∧ 0 < K := by
  constructor
  · rw [sector_card, show q+(N-1)-1 = q+N-2 by omega, eq]
  · have he := Nat.choose_pos (show N-1 ≤ q+N-2 by omega)
    rw [← eq] at he
    exact Nat.pos_of_mul_pos_right he

theorem raw_balance (hq : 1 ≤ q) (hN : 3 ≤ N) (h : Corrects (splitLoss q N 1) W)
    (eq : K * q = (q+N-2).choose (N-1)) :
    Common (splitLoss q N 1) W (fun i j => if i = j then (q:ℂ)⁻¹ else 0) ∧
    survivorSum (splitLoss q N 1) W =
      (q:ℂ)⁻¹ • (1 : Matrix (Occ q (N-1)) (Occ q (N-1)) ℂ) := by
  obtain ⟨G,hc⟩ := recovery_common h
  obtain ⟨card,hk⟩ := card_survivors hq hN eq
  have hn := normalized_split (q := q) (show 1 ≤ N by omega)
  have hf := further_split hq (show 2*1 ≤ N by omega)
  have he : K * Fintype.card (Occ q 1) = Fintype.card (Occ q (N-1)) := by
    simpa only [sector_card q 1, Nat.add_sub_cancel, Nat.choose_one_right] using card
  have comp : Compatible (N-2*1) (survivorSum (splitLoss q N 1) W) G :=
    intertwine hn hf h.1 hc hk he
  have uni := uniform_env (by omega) (by omega) comp (common_trace hn h.1 hc hk)
  refine ⟨?_,scalar_survivors comp hf.tp uni⟩
  exact (funext fun i => funext (uni i)) ▸ hc

theorem balance (hq : 1 ≤ q) (hN : 3 ≤ N) (h : Corrects (splitLoss q N 1) W)
    (eq : K * q = (q+N-2).choose (N-1)) :
    Common (splitLoss q N 1) W (fun i j => if i = j then (q:ℂ)⁻¹ else 0) ∧
    (K:ℂ)⁻¹ • survivorSum (splitLoss q N 1) W =
      (Fintype.card (Occ q (N-1)) : ℂ)⁻¹ • (1 : Matrix (Occ q (N-1)) (Occ q (N-1)) ℂ) := by
  obtain ⟨hc,hs⟩ := raw_balance hq hN h eq
  refine ⟨hc,?_⟩
  rw [hs, smul_smul, ← (card_survivors hq hN eq).1, Nat.cast_mul, mul_inv]

end ParticleLoss.Equality
