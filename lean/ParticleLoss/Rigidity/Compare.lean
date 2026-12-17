/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Rigidity.Modes
public import ParticleLoss.Occupation.Statements
public import ParticleLoss.Okada.Ratio
import Mathlib.Tactic

/-! # The top eigenspace contains all occupations meeting a top mode -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Rigidity
open Finset Matrix ParticleLoss.Boson ParticleLoss.Bound ParticleLoss.Spectral
open ParticleLoss.Number ParticleLoss.Occupation ParticleLoss.Okada
open scoped ComplexConjugate ComplexOrder
variable {q n N K : ℕ}

theorem one_card (q : ℕ) : Fintype.card (Occ q 1) = q := by
  rw [sector_card, Nat.add_sub_cancel, Nat.choose_one_right]

theorem code_pos (hq : 1 ≤ q) (eq : K * q = dimSym q n) : 0 < K :=
  Nat.pos_of_mul_pos_right (eq.symm ▸ dim_pos hq n : 0 < K * q)

/-- Both traces and the range inclusion for the physical number operator
on the n+1 particles left after one loss. -/
theorem physical (hq : 1 ≤ q) {W : Fin K → Sector q (n+2)} {G : Occ q 1 → Occ q 1 → ℂ}
    (hc : Common (splitLoss q (n+2) 1) W G) (eq : K * q = dimSym q (n+1))
    (r : ℝ) (hr : Highest (Matrix.of G) r) (v : Sector q 1)
    (hv : Matrix.of G *ᵥ v = (r : ℂ) • v) (hu : star v ⬝ᵥ v = 1) :
    let B : Matrix (Occ q (n+1)) (Occ q (n+1)) ℂ := rho (splitLoss q (n+2) 1) W
    let D := number (n+1) (cut q (n+1) 1 n) v
    trace (B * D) = ((n+1 : ℕ) : ℂ) * r ∧ trace D = ((n+1 : ℕ) : ℂ) * K ∧
    LinearMap.range D.mulVecLin ≤ Module.End.eigenspace B.mulVecLin ((r : ℂ) / K) := by
  have hf : Further (splitLoss q (n+2) 1) (cut q (n+1) 1 n) (ratio q (n+1) 1 n) :=
    further_split (N := n+2) (t := 1) hq (by omega)
  have he : K * Fintype.card (Occ q 1) = Fintype.card (Occ q (n+1)) := by
    rw [one_card, sector_card]
    exact eq
  have hp := code_pos hq eq
  have hpos : 0 < Fintype.card (Occ q 1) := by rw [one_card]; exact hq
  obtain ⟨ha,hb⟩ := traces hf hc hp hpos he (n+1) r v hv hu
  exact ⟨ha,hb,(saturation hf hc hp hpos he (n+1) r hr v hv).2.2⟩

/-- The top-mode occupation span lies in the top survivor eigenspace.
The dimension comparison is explicit, including the one-survivor case. -/
theorem compare (hq : 1 ≤ q) {W : Fin K → Sector q (n+2)} {G : Occ q 1 → Occ q 1 → ℂ}
    (hc : Common (splitLoss q (n+2) 1) W G) (eq : K * q = dimSym q (n+1))
    (r : ℝ) (hr : Highest (Matrix.of G) r) (b : Module.Basis (Fin q) ℂ (Sector q 1))
    (S : Finset (Fin q)) (hb : Diagonalizes (Matrix.of G) r b S) :
    joint b S n ≤ Module.End.eigenspace (rho (splitLoss q (n+2) 1) W).mulVecLin ((r : ℂ) / K) ∧
    dimSym q (n+1) - dimSym (q-S.card) (n+1) ≤ S.card * K := by
  have hle : joint b S n ≤
      Module.End.eigenspace (rho (splitLoss q (n+2) 1) W).mulVecLin ((r : ℂ) / K) := by
    refine iSup_le fun i => iSup_le fun hi => ?_
    have hu : star (b i) ⬝ᵥ b i = 1 := by simpa using hb.1 i i
    exact (physical hq hc eq r hr (b i) ((hb.2.2.1 i).mp hi) hu).2.2
  refine ⟨hle, ?_⟩
  have hd := Submodule.finrank_mono hle
  change Module.finrank ℂ (joint b S n) ≤ mult (rho (splitLoss q (n+2) 1) W) ((r : ℂ) / K) at hd
  rw [joint_dimension, (highest_survivor hc (code_pos hq eq) r hr).2, ← hb.2.2.2] at hd
  exact hd

/-- Strict counting forces full multiplicity once at least two particles survive. -/
theorem full (hq : 1 ≤ q) (hn : 2 ≤ n+1) {W : Fin K → Sector q (n+2)}
    {G : Occ q 1 → Occ q 1 → ℂ} (hc : Common (splitLoss q (n+2) 1) W G)
    (eq : K * q = dimSym q (n+1)) (r : ℝ) (hr : Highest (Matrix.of G) r) :
    mult (Matrix.of G) r = q ∧
    mult (rho (splitLoss q (n+2) 1) W) ((r : ℂ) / K) = dimSym q (n+1) := by
  have hp := code_pos hq eq
  have hps : (Matrix.of G).PosSemidef := by
    let k : Fin K := ⟨0,hp⟩
    have hpair := gram_pair hc k k
    rw [ite_eq_left rfl] at hpair
    rw [← posSemidef_transpose_iff, ← hpair]
    exact posSemidef_conjTranspose_mul_self _
  obtain ⟨b,S,hb⟩ := modes _ hps.1 r
  have hle := (Rigidity.compare hq hc eq r hr b S hb).2
  have hm : mult (Matrix.of G) r = q := by
    have hmax := mult_le (Matrix.of G) r
    rw [one_card] at hmax
    apply le_antisymm hmax
    by_contra! hlt
    rw [hb.2.2.2] at hle
    exact (span_count hn hr.2.1 hlt eq).not_ge hle
  refine ⟨hm, ?_⟩
  rw [(highest_survivor hc hp r hr).2, hm, Nat.mul_comm, eq]

end ParticleLoss.Rigidity
