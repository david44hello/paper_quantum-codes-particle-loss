/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SpinExamples.Model
import Mathlib.Tactic

/-! # Conversion from binary string amplitudes to the cited occupation coordinates -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SpinExamples
open ParticleLoss.TwoMode

private theorem ratio (m n : ℕ) :
    (Real.sqrt (m:ℝ) : ℂ) * TwoMode.scale n = (Real.sqrt ((m:ℝ)/n) : ℂ) := by
  rw [Real.sqrt_div (by positivity), Complex.ofReal_div, div_eq_mul_inv]
  rfl

private theorem unit (n : ℕ) (hn : 0 < n) :
    (Real.sqrt (n:ℝ) : ℂ) * TwoMode.scale n = 1 := by
  rw [ratio, div_self (by positivity : (n:ℝ) ≠ 0), Real.sqrt_one, Complex.ofReal_one]

theorem two_particles_proof :
    amplitudes 2 (codeTwo 0) = (fun i => if i = 1 then 1 else 0) := by
  have h := unit 2 (by decide)
  norm_num at h
  funext i
  fin_cases i <;> norm_num [amplitudes, fock, codeTwo, Nat.choose, h]

theorem four_particles_proof (k : Fin 2) : amplitudes 4 (codeFour k) = four k := by
  have h := unit 6 (by decide)
  norm_num at h
  have a : TwoMode.scale 2 = (Real.sqrt 2 : ℂ)⁻¹ := by norm_num [TwoMode.scale]
  funext i
  fin_cases k <;> fin_cases i <;> norm_num [amplitudes, fock, codeFour, four, Nat.choose, h, a]

theorem central_proof :
    amplitudes 6 (codeSix 0) = (fun i => if i = 3 then 1 else 0) := by
  have h := unit 20 (by decide)
  norm_num at h
  funext i
  fin_cases i <;> norm_num [amplitudes, fock, codeSix, Nat.choose, h]

private theorem middle :
    (Real.sqrt 6 : ℂ) * TwoMode.scale 10 = (Real.sqrt (3/5) : ℂ) := by
  convert ratio 6 10 using 1
  norm_num

private theorem endpoint :
    2 * TwoMode.scale 10 = (Real.sqrt (2/5) : ℂ) := by
  convert ratio 4 10 using 1 <;> norm_num [Real.sqrt_eq_iff_eq_sq]

theorem okada_pair_proof : amplitudes 6 (codeSix 1) = okadaWord 1 ∧
    amplitudes 6 (codeSix 2) = okadaWord 0 := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [amplitudes, fock, codeSix, okadaWord, okada, Nat.choose, middle, neg_mul, endpoint]

theorem okada_span_proof :
    Submodule.span ℂ {amplitudes 6 (codeSix 1), amplitudes 6 (codeSix 2)} =
      Submodule.span ℂ (Set.range okadaWord) := by
  rw [okada_pair_proof.1, okada_pair_proof.2]
  congr 1
  ext x
  constructor
  · rintro (rfl | hx)
    · exact ⟨1,rfl⟩
    · exact ⟨0,(Set.mem_singleton_iff.mp hx).symm⟩
  · rintro ⟨k,rfl⟩
    fin_cases k <;> simp

theorem spin_basis_proof : amplitudes 6 (codeSix 0) = spinWord 2 ∧
    amplitudes 6 (codeSix 1) = spinWord 0 ∧ amplitudes 6 (codeSix 2) = -spinWord 1 := by
  rw [central_proof, okada_pair_proof.1, okada_pair_proof.2]
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    norm_num [okadaWord, okada, spinWord, spinThree]

end ParticleLoss.SpinExamples
