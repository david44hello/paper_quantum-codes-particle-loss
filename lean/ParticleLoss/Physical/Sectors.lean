/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Physical.Entries
public import ParticleLoss.Physical.Post
public import ParticleLoss.Input.Statements
import Mathlib.Tactic

/-! # Recovery of supported states and logical matrix units -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Physical
open Finset Matrix Entropy Input
open scoped ComplexConjugate ComplexOrder
variable {I A E S : Type} {K q N t : ℕ}
variable [Fintype I] [Fintype A] [Fintype E] [DecidableEq I] [DecidableEq A]
variable {V : Split I A E} {W : Fin K → I → ℂ}

omit [DecidableEq I] in
theorem pure (ho : Orth W) (x : Fin K → ℂ)
    (hx : (∑ i, x i * conj (x i)) = 1) :
    Density (insertCode W (vecMulVec x (star x))) := by
  constructor
  · rw [insertCode,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_conjTranspose,
      star_star]
    exact posSemidef_vecMulVec_self_star _
  · rw [insertCode,trace_mul_comm,← Matrix.mul_assoc,isometry ho,Matrix.one_mul,trace_vecMulVec]
    simpa only [dotProduct,Pi.star_apply,starRingEnd_apply,mul_comm] using hx

variable [Fintype S] {F : S → Matrix (Fin K) A ℂ}

omit [DecidableEq A] in
theorem all_units (hl : LinearSplit V)
    (h : ∀ x : Fin K → ℂ, (∑ i, x i * conj (x i)) = 1 →
      send F (send (keep V) (insertCode W (vecMulVec x (star x)))) = vecMulVec x (star x))
    (i j k l : Fin K) : decoded V W F i j k l = if i = k ∧ j = l then 1 else 0 := by
  let M := fun a b => decoded V W F i j a b - if i = a ∧ j = b then 1 else 0
  have hz (x : Fin K → ℂ) (hx : (∑ a, x a * conj (x a)) = 1) :
      Polarization.quad M x = 0 := by
    have he := result (W := W) hl F (vecMulVec x (star x)) i j
    rw [h x hx] at he
    change x i * conj (x j) = ∑ a, ∑ b, x a * conj (x b) * decoded V W F i j a b at he
    simp only [Polarization.quad,M,mul_sub,sum_sub_distrib]
    rw [← he,sub_eq_zero]
    simp [ite_and,mul_ite]
  have hm := Polarization.polarize M 0 hz k l
  exact sub_eq_zero.mp (by simpa only [ite_self,M] using hm)

theorem equivalent_proof (hk : 0 < K) (hl : LinearSplit V) :
    Restores V W ↔ Corrects V W := by
  constructor
  · rintro ⟨ho,S,fs,F,hf,h⟩
    let b : Fin K := ⟨0,hk⟩
    let G := fun p : Option I × S => inverse W b p.1 * F p.2
    refine ⟨ho,Option I × S,inferInstance,fun s i a => G s i a,
      (trace_iff G).mpr (compose_tp hf (inverse_tp ho b)),?_⟩
    have hu (x : Fin K → ℂ) (hx : (∑ i, x i * conj (x i)) = 1) :
        send G (send (keep V) (insertCode W (vecMulVec x (star x)))) = vecMulVec x (star x) := by
      unfold G
      rw [cascade,h _ (pure ho x hx) ((supported_iff_proof ho _).mpr ⟨_,rfl⟩),inverse_action ho]
    intro k l i j
    exact all_units hl hu i j k l
  · intro h
    obtain ⟨S,fs,F,ht,hm⟩ := reencode_proof hl h
    exact ⟨h.1,S,fs,F,ht,fun M _ => hm M⟩

theorem boson_proof (hk : 0 < K) (W : Fin K → Boson.Occ q N → ℂ) :
    Restores (Boson.splitLoss q N t) W ↔ Corrects (Boson.splitLoss q N t) W :=
  equivalent_proof hk (boson_linear q N t)

theorem square_proof (hk : 0 < K) (W : Fin K → Nested.Sector q N → ℂ) (fermion : Bool) :
    Restores (Nested.splitLoss q N t fermion) W ↔ Corrects (Nested.splitLoss q N t fermion) W :=
  equivalent_proof hk (square_free_linear q N t fermion)

end ParticleLoss.Physical
