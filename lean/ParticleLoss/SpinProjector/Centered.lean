/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SpinProjector.Physical
import Mathlib.Tactic

/-! # Trace, centered square and the top spin -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SpinProjector
open Finset Matrix ParticleLoss.Binary ParticleLoss.Boson ParticleLoss.Power
open ParticleLoss.SectorAction ParticleLoss.Covariance ParticleLoss.Rotation ParticleLoss.SpinTrace
open ParticleLoss.SpinKernel
open scoped ComplexConjugate
variable {n N K M r : ℕ}

theorem encoder_eq (W : Fin K → H N) :
    (fun k => physical N (DecoderChange.rawWord (W k))) = W :=
  funext fun k => (DecoderChange.word (W k)).2

theorem raw_orth (W : Fin K → H N) (h : Orth W) :
    TwoMode.Orthonormal N (fun k => DecoderChange.rawWord (W k)) := by
  apply (Binary.orthogonal _ (fun k => (DecoderChange.word (W k)).1)).mpr
  rwa [encoder_eq]

/-- At equality the projector has scalar survivor output and its centered
part lies in the top spin. -/
theorem traces (W : Fin K → H (n+1)) (hn : 3 ≤ n+1) (eq : 2*K = n+1)
    (h : Corrects (Boson.splitLoss 2 (n+1) 1) W) :
    down n (projector W) = (1/2 : ℂ) • (1 : Op n) ∧
    down n (centered W) = 0 ∧ topMap (n+1) (pull (n+1) (centered W)) = centered W := by
  let C := fun k => DecoderChange.rawWord (W k)
  have hc : TwoMode.Corrects (n+1) C := (DecoderChange.physical_corrects W).mp h
  obtain ⟨G,hg⟩ := TwoMode.recovery_flat (by omega) hc
  have he : centered W = SpinTrace.operator (n+1) (TwoMode.centered (n+1) C) := by
    simpa only [C,encoder_eq] using (operators (n+1) C).2
  have hz : down n (centered W) = 0 := by
    rw [he,reduction,SpinKernel.zero_iff]
    exact TwoMode.centered_recurrence hn eq hc.1 hg
  refine ⟨?_,hz,?_⟩
  · rw [centered,map_sub,map_smul,identity,smul_smul,sub_eq_zero] at hz
    rw [hz,Nat.cast_succ]
    have hk : (2:ℂ)*K = n+1 := by exact_mod_cast eq
    have h₁ : (n:ℂ)+1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have h₂ : (n:ℂ)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
    congr 1
    rw [show (n:ℂ)+1+1 = n+2 by ring]
    field_simp
    linear_combination hk
  · rw [← LinearMap.mem_ker,SpinKernel.kernel] at hz
    obtain ⟨v,hv⟩ := hz
    rw [← hv,left_inverse _]

/-- The centered square and its trace in orthonormal coordinates. -/
theorem square (W : Fin K → H N) (h : Orth W) :
    let c := (K:ℂ)/(N+1)
    centered W * (centered W)ᴴ = (1-2*c) • projector W + c^2 • (1 : Op N) ∧
    trace (centered W * (centered W)ᴴ) = (K:ℂ)*(1-c) := by
  let C := fun k => DecoderChange.rawWord (W k)
  have hc : TwoMode.Orthonormal N C := raw_orth W h
  have he := operators N C
  unfold C at he
  rw [encoder_eq] at he
  dsimp only
  rw [he.1,he.2,gram_trace,Symmetric.trace_square hc]
  refine ⟨?_,rfl⟩
  ext Y Z
  rw [gram,Symmetric.centered_square hc _ _ (index_le Y) (index_le Z),
    Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
    SpinTrace.operator,of_apply,← delta]
  ring

end ParticleLoss.SpinProjector
