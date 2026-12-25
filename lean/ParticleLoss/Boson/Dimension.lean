/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Boson.Split
public import ParticleLoss.Bound.Statements
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Boson
open Finset Matrix ParticleLoss.Bound
open scoped ComplexConjugate

variable {q n m r N t K : ℕ}

theorem boson_bound_proof (hq : 1 ≤ q) (ht : 1 ≤ t) (hh : 2*t ≤ N)
    {W : Fin K → Occ q N → ℂ} (h : Corrects (splitLoss q N t) W) :
    K * (q+t-1).choose t ≤ (q+(N-t)-1).choose (N-t) := by
  have hv := normalized_split_proof (q := q) (by omega : t ≤ N)
  have hf := further_split_proof hq hh
  simpa only [sector_card_proof] using code_bound hv hf h

theorem one_loss_bound_proof (hq : 1 ≤ q) (hN : 2 ≤ N) {W : Fin K → Occ q N → ℂ}
    (h : Corrects (splitLoss q N 1) W) : K * q ≤ (q+N-2).choose (N-1) := by
  have hb := boson_bound_proof hq le_rfl (by omega : 2*1 ≤ N) h
  rw [Nat.add_sub_cancel, Nat.choose_one_right, show q+(N-1)-1 = q+N-2 by omega] at hb
  exact hb

end ParticleLoss.Boson
