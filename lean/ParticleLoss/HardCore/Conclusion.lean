/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HardCore.Permutation
import Mathlib.Tactic

/-! # The finite averaging bound for hard-core codes -/
@[expose] public section
noncomputable section

namespace ParticleLoss.HardCore
open Finset Matrix ParticleLoss.Bound ParticleLoss.Nested ParticleLoss.Entropy
open ParticleLoss.Input ParticleLoss.Covariance
open scoped ComplexOrder ComplexConjugate
variable {q n N t K : ℕ}

/-- For a hard-core code use the same random phases and permutation in
the two outputs, followed by concavity. -/
theorem bound (hh : 2*t ≤ N) {W : Fin K → Sector q N → ℂ}
    (h : Corrects (splitLoss q N t false) W) (hp : 0 < K) :
    Real.log K ≤ Real.log (q.choose (N-t)) - Real.log (q.choose t) := by
  let V := splitLoss q N t false
  have hl := square_free_linear q N t false
  have hn := SquareFree.normalized_split (show t ≤ N by omega) false
    (q := q)
  have hf := SquareFree.further_split hh false (q := q)
  obtain ⟨G,hc⟩ := recovery_common h
  obtain ⟨hm,_,_,hi⟩ := Input.code hl hn hf h.1 hc hp
  obtain ⟨ha,he,_⟩ := mixed hl hn hf _ hm
  let p := fun _ : Choice q => (Fintype.card (Choice q) : ℝ)⁻¹
  have hpos : 0 < (Fintype.card (Choice q) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hp0 (g : Choice q) : 0 ≤ p g := (inv_pos.mpr hpos).le
  have hp1 : ∑ g, p g = 1 := by
    simp only [p,sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hpos.ne']
  have hs (g : Choice q) : Respects V (action N g) (action (N-t) g) (action t g) :=
    respects (by omega : t ≤ N) _ (sign_unit g.2) g.1
  have hb := average_bound hl hn hf p hp0 hp1 _ _ _ hs _ hm
    (uniform_average _ ha) (uniform_average _ he)
  rw [hi, Nested.sector_card, Nested.sector_card] at hb
  exact hb

end ParticleLoss.HardCore
