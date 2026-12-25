/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SpinLink.Model
public import ParticleLoss.SpinProjector.Statements
public import ParticleLoss.Spin.Statements
import Mathlib.Tactic

/-! # The one-body marginal on every encoded vector -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SpinLink
open Finset Matrix ParticleLoss.Binary ParticleLoss.Boson
open ParticleLoss.SpinProjector ParticleLoss.DecoderChange
open scoped ComplexConjugate
variable {n N K j : ℕ}

/-- One-body entries in the actual one-particle occupation basis. -/
theorem one_body (hN : 1 ≤ N) (x : H N) (b d : Bool) :
    SpinProjector.marginal 1 x (bit b) (bit d) =
      Spin.OneBody N (rawWord x) b d := by
  have he := marginals (r := 1) hN (rawWord x)
  rw [(DecoderChange.word _).2] at he
  have hw (a : Bool) : TwoMode.window (rawWord x) a.toNat =
      TwoMode.slice a (rawWord x) := by
    funext i
    rw [TwoMode.window,TwoMode.slice,Nat.add_comm]
  have hr (a : Bool) : root 1 a.toNat = 1 := by cases a <;> norm_num [root]
  rw [he,SpinTrace.operator,of_apply,index_bit,index_bit,hr,hr,one_mul,one_mul,
    Symmetric.reduced,hw,hw]
  rfl

theorem unit_raw (x : H N) :
    star x ⬝ᵥ x = TwoMode.pair N (rawWord x) (rawWord x) := by
  have he := dot_pair N (rawWord x) (rawWord x)
  rwa [(DecoderChange.word _).2] at he

theorem uniform_iff (hN : 1 ≤ N) (x : H N) :
    Spin.OneBody N (rawWord x) = TwoMode.half ↔
      SpinProjector.marginal 1 x = (1/2:ℂ) • (1 : Op 1) := by
  have he (b d : Bool) : ((1/2:ℂ) • (1 : Op 1)) (bit b) (bit d) = TwoMode.half b d := by
    simp [Matrix.one_apply,bit_bijective.1.eq_iff,TwoMode.half]
  constructor
  · intro h
    ext Y Z
    obtain ⟨b,rfl⟩ := bit_bijective.2 Y
    obtain ⟨d,rfl⟩ := bit_bijective.2 Z
    rw [one_body hN,h,he]
  · intro h
    funext b d
    rw [← one_body hN,h,he]

/-- The physical zero-mean and one-body conditions are equivalent. -/
theorem mean_iff (hN : 1 ≤ N) (W : Fin K → H N) : zeroSpin W ↔ halfSpin W := by
  unfold zeroSpin halfSpin
  refine forall_congr' fun v => imp_congr_right fun hv => ?_
  rw [Spin.zero_iff hN _ ((unit_raw _).symm.trans hv),uniform_iff hN]

theorem encoded (W : Fin K → H N) (v : Fin K → ℂ) :
    rawWord (encode W v) = Spin.superpose (fun k => rawWord (W k)) v := by
  funext i
  simp only [Spin.superpose,rawWord,encode,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun Y _ => ?_
  by_cases e : index Y = i
  · simp only [ite_eq_left e,Finset.sum_div,mul_div_assoc]
  · simp [e]

theorem anticoherent (W : Fin K → H N) :
    zeroSpin W ↔ Spin.Anticoherent N (fun k => rawWord (W k)) := by
  unfold zeroSpin Spin.Anticoherent
  simp only [unit_raw,encoded]

end ParticleLoss.SpinLink
