/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Input.Mixed
import Mathlib.Tactic

/-! # Input information and the normalized code projector -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Input
open Finset Matrix ParticleLoss.Bound ParticleLoss.Entropy
open scoped ComplexOrder ComplexConjugate
variable {A E I J : Type} {q N t K : ℕ} [Fintype A] [Fintype E] [Fintype I]
variable [DecidableEq A] [DecidableEq E] [DecidableEq I]
variable {V : Split I A E}

theorem info_eq [Fintype J] {R : J → Matrix E A ℂ} {d : ℝ}
    (hl : LinearSplit V) (hn : Normalized V) (hf : Further V R d)
    (M : Matrix I I ℂ) (hm : Density M) :
    info V M = coherent R (send (keep V) M) := by
  rw [info,coherent,(mixed hl hn hf M hm).2.2]

/-- The channel information equals the conditional entropy after the isometry. -/
theorem conditional [Fintype J] [DecidableEq J] {R : J → Matrix E A ℂ} {d : ℝ}
    (hl : LinearSplit V) (hn : Normalized V) (hf : Further V R d)
    (M : Matrix I I ℂ) (hm : Density M) :
    info V M = Dilation.conditional (Dilation.joint R (send (keep V) M)) := by
  rw [info_eq hl hn hf M hm]
  exact Dilation.identity hf _ (mixed hl hn hf M hm).1

/-- Concavity on the original input density matrices. -/
theorem concave [Fintype J] {R : J → Matrix E A ℂ} {d : ℝ}
    (hl : LinearSplit V) (hn : Normalized V) (hf : Further V R d) :
    ConcaveOn ℝ {M : Matrix I I ℂ | Density M} (info V) := by
  refine ⟨Variational.density_convex _,?_⟩
  intro M hm B hb p t hp ht he
  have hmix := Variational.density_convex I hm hb hp ht he
  rw [info_eq hl hn hf _ hm, info_eq hl hn hf _ hb, info_eq hl hn hf _ hmix,
    Variational.send_mix]
  exact (Variational.concave hf).2 (mixed hl hn hf M hm).1 (mixed hl hn hf B hb).1 hp ht he

omit [DecidableEq I] in
theorem state {W : Fin K → I → ℂ} (hw : Orth W) (hp : 0 < K) : Density (codeState W) := by
  have hs := posSemidef_sum univ fun k _ => posSemidef_vecMulVec_self_star (W k)
  refine ⟨hs.smul (Spectral.inv_card_nonneg K), ?_⟩
  have ht (k : Fin K) : trace (vecMulVec (W k) (star (W k))) = 1 := by
    simpa only [trace_vecMulVec, dotProduct, Pi.star_apply, starRingEnd_apply, ite_true]
      using hw k k
  rw [codeState, trace_smul, trace_sum]
  simp only [ht, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact inv_mul_cancel₀ (by exact_mod_cast hp.ne')

omit [DecidableEq A] [DecidableEq E] in
theorem keep_code (hl : LinearSplit V) (W : Fin K → I → ℂ) :
    send (keep V) (codeState W) = Spectral.rho V W := by
  have hsmul (M : Matrix I I ℂ) (z : ℂ) : send (keep V) (z • M) = z • send (keep V) M := by
    simp only [send, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  rw [codeState, hsmul, send_sum, Spectral.rho, survivorSum]
  simp_rw [fun x => (pure_outputs hl x).1]

/-- The code projector has the prescribed two output states and information. -/
theorem code [Fintype J] {R : J → Matrix E A ℂ} {d : ℝ}
    (hl : LinearSplit V) (hn : Normalized V) (hf : Further V R d)
    {W : Fin K → I → ℂ} {G : E → E → ℂ} (hw : Orth W) (hc : Common V W G) (hp : 0 < K) :
    Density (codeState W) ∧ send (keep V) (codeState W) = Spectral.rho V W ∧
    send (lose V) (codeState W) = Matrix.of G ∧ info V (codeState W) = Real.log K := by
  have hs := state hw hp
  have hk := keep_code hl W
  have he := (mixed hl hn hf _ hs).2.2
  rw [hk, environment hf hc hp] at he
  refine ⟨hs,hk,he.symm,?_⟩
  obtain ⟨hpure,hlog⟩ := purified hn hw hc hp
  rw [info, hk, ← he, hpure, hlog]

end ParticleLoss.Input
