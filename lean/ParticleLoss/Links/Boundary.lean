/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Links.Model
public import ParticleLoss.Comparison.Statements
public import ParticleLoss.RecoveryCriterion.Statements
public import ParticleLoss.TwoMode.Statements
public import ParticleLoss.Affine.Bridge
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Links
open Finset Nested Progression Families Comparison
open scoped ComplexConjugate ComplexOrder
variable {q N t K : ℕ} {I A E S : Type}

/-- The upper panel at the half-loss boundary, for all mode counts
including those outside the progression. -/
theorem half_loss_proof (ht : 1 ≤ t) (hq : 2*t ≤ q) (fermion : Bool) :
    Maximum q (2*t) t fermion 1 := by
  obtain ⟨D⟩ := full_block ht (le_refl (2*t))
  have phases : Phases D (fun _ => 1) := by intro B _; simp
  refine ⟨⟨_,Padding.leave_vacant hq (by decide : 0 < 1) fermion
    (nested_code D phases fermion).1⟩, ?_⟩
  intro J W h
  have bound := SquareFree.square_free_bound hq ht (le_refl (2*t)) fermion h
  rw [show 2*t-t = t by omega] at bound
  exact Nat.le_of_mul_le_mul_right (by simpa using bound : J*q.choose t ≤ 1*q.choose t)
    (Nat.choose_pos (by omega))

theorem boson_half_loss_proof (ht : 1 ≤ t) (hq : 1 ≤ q) :
    Rates.optimum q (2*t) t .boson 1 := by
  classical
  let B : Boson.Occ q (2*t) := Sym.replicate (2*t) (⟨0,hq⟩ : Fin q)
  let W : Fin 1 → Boson.Occ q (2*t) → ℂ := fun _ X => if X = B then 1 else 0
  have ho : Orth W := by
    intro k l
    simp [W, Subsingleton.elim k l]
  let V := Boson.splitLoss q (2*t) t
  have hc : Common V W (marginal (V (W 0)) (V (W 0))) := by
    intro k l e f
    rw [Subsingleton.elim k 0, Subsingleton.elim l 0, ite_eq_left rfl]
  refine ⟨⟨W, RecoveryCriterion.common_corrects (by decide)
    (Boson.normalized_split (by omega : t ≤ 2*t)) ho hc⟩, ?_⟩
  rintro J ⟨U,h⟩
  have bound := Boson.boson_bound hq ht (le_refl (2*t)) h
  rw [show 2*t-t = t by omega] at bound
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (by omega : t ≤ q+t-1))
  simpa using bound

/-- The strict two-mode exclusion in the lower panel, also valid at
odd counts without excluding equality after rounding. -/
theorem strict_bound_proof (hN : 7 ≤ N) {C : TwoMode.Encoder K} (h : TwoMode.Corrects N C) :
    2*K < N := by
  have hn : 2 ≤ N := by omega
  refine lt_of_le_of_ne (TwoMode.one_loss_bound hn h) ?_
  intro eq
  have := (TwoMode.perfect_iff hn).mp ⟨K,eq,C,h⟩
  omega

/-- The rounded comparison size can itself be realized on a supplied
nested design. This makes no claim for other packings. -/
theorem rounded_code_proof (D : Design q N t K) {ω : Sector q N → ℂ} (hω : Phases D ω) :
    0 < rounded D ∧ ∃ ι : Fin (rounded D) ↪ Fin K,
      Corrects (splitLoss q N t false) (fun k => Nested.word D ω (ι k)) := by
  obtain ⟨_,_,lo,_,hi⟩ := Comparison.ceiling D
  have hp : 0 < rounded D := Nat.pos_of_mul_pos_left ((dimension D).1.trans_le lo)
  let ι : Fin (rounded D) ↪ Fin K := Fin.castLEEmb hi
  have ht : t ≤ N := by have := D.half; omega
  refine ⟨hp,ι,RecoveryCriterion.common_corrects hp
    (SquareFree.normalized_split ht false) ?_ (G :=
      fun T S => if T = S then (q.choose t : ℂ)⁻¹ else 0) ?_⟩
  · intro k l
    simpa only [ι.injective.eq_iff] using orthogonal D hω (ι k) (ι l)
  · intro k l T S
    simpa only [ι.injective.eq_iff] using flat_marginal D hω false (ι k) (ι l) T S

/-- The entire second residue class in the discussion. -/
theorem extra_residue_proof (input : QuadrupleInput) (h : q % 12 = 8) :
    ¬ Nat.ModEq (modulus 4) q 4 ∧
      ∃ D : Blocks q (q.choose 3 / q), Uniform D 4 3 ∧ Full D ∧ Affine.Realized 4 D := by
  refine ⟨?_, Affine.quadruple_codes input (.inr h)⟩
  rw [Comparison.outside.1]
  unfold Nat.ModEq
  rw [h]
  decide

end ParticleLoss.Links
