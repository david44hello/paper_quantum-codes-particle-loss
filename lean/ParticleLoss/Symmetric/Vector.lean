/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Symmetric.Marginals
import Mathlib.Tactic

/-! # Normalization of the vector obtained by signed reversal -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Symmetric
open Finset ParticleLoss.TwoMode
open scoped ComplexConjugate
variable {N K M n r p : ℕ}

variable {C : Encoder K} {G : Gram}

theorem normalize_trace (hN : 3 ≤ N) (eq : 2*K = N) (orth : Orthonormal N C) :
    ∃ a : ℝ, 0 < a ∧ (a:ℂ)^2 * squareTrace N (centered N C) = 1 := by
  let R : ℝ := K*(1-(K:ℝ)/(N+1))
  have hk : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have lt : (K:ℝ) < N+1 := by exact_mod_cast (show K < N+1 by omega)
  have hr : 0 < R := mul_pos hk (sub_pos.mpr ((div_lt_one (by positivity)).mpr lt))
  have he : squareTrace N (centered N C) = (R:ℂ) := by
    rw [trace_square orth]
    simp [R]
  refine ⟨(Real.sqrt R)⁻¹,by positivity,?_⟩
  rw [he, ← Complex.ofReal_pow, ← Complex.ofReal_mul, inv_pow, Real.sq_sqrt hr.le,
    inv_mul_cancel₀ hr.ne', Complex.ofReal_one]

theorem normalized_top (hN : 3 ≤ n+2) (eq : 2*K = n+2)
    (orth : Orthonormal (n+2) C) (h : Flat (n+2) C G)
    {v : Word} (sig : Signed (n+2) (centered (n+2) C) v) {a : ℝ}
    (norm : (a:ℂ)^2 * squareTrace (n+2) (centered (n+2) C) = 1) :
    Uniform (2*(n+2)) (n+1) (fun i => (a:ℂ)*v i) := by
  have hk : (2:ℂ)*K = ↑(n+2:ℕ) := by exact_mod_cast eq
  have ne : (↑(n+1:ℕ):ℂ)+1 ≠ 0 := by exact_mod_cast (show n+1+1 ≠ 0 by omega)
  have number : (↑(n+1:ℕ):ℂ)+1 = 2 * K := by rw [hk]; push_cast; ring
  rw [trace_square orth] at norm
  have fac : (a:ℂ)^2 * ((1 - (K:ℂ)/(↑(n+2:ℕ)+1))/2) = ((↑(n+1:ℕ):ℂ)+1)⁻¹ := by
    apply mul_right_cancel₀ ne
    rw [inv_mul_cancel₀ ne,number]
    linear_combination norm
  intro i hi j hj
  rw [reduced_scale,reduced_center hN eq orth h sig i j hi hj,← mul_assoc,fac]

theorem symmetric_vector (hN : 3 ≤ N) (eq : 2*K = N) (orth : Orthonormal N C)
    (h : Flat N C G) :
    ∃ (v : Word) (a : ℝ), 0 < a ∧ UnitState (2*N) v ∧
      Signed N (fun i j => (a:ℂ) * centered N C i j) v ∧
      (a:ℂ)^2 * squareTrace N (centered N C) = 1 ∧
      (∀ i ≤ N, ∀ j ≤ N, reduced (2*N) N v i j =
        pair N (centered N C i) (centered N C j) / squareTrace N (centered N C)) ∧
      ∀ r ≤ N-1, Uniform (2*N) r v := by
  obtain _|_|n := N
  · omega
  · omega
  obtain ⟨v,supp,sig⟩ := (kernel_iff (n+2) _).mp (centered_recurrence hN eq orth h)
  obtain ⟨a,ha,norm⟩ := normalize_trace hN eq orth
  have top := normalized_top hN eq orth h sig norm
  have unit := unit_of_uniform (by omega) top (fun i hi => by rw [supp i hi,mul_zero])
  refine ⟨_,a,ha,unit,?_,norm,?_,?_⟩
  · intro i hi j hj
    change (a:ℂ)*v (i+j) = _
    rw [sig i hi j hj,mul_left_comm]
  · intro i hi j hj
    rw [reduced_scale,signed_gram sig i j hi hj,div_eq_mul_inv,← eq_inv_of_mul_eq_one_left norm,
      mul_comm]
  · exact lower_marginals (by omega) top

end ParticleLoss.Symmetric
