/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Symmetric.Kernels
import Mathlib.Tactic

/-! # Iterated reduction of symmetric tensors -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Symmetric
open Finset ParticleLoss.TwoMode
open scoped ComplexConjugate
variable {N K M n r p : ℕ}

variable {v : Word} {C : Encoder K} {G : Gram}

theorem reduce_step (hp : p+1 ≤ M) (v : Word) (i j : ℕ) :
    reduced M p v i j = reduced M (p+1) v i j + reduced M (p+1) v (i+1) (j+1) := by
  unfold reduced
  rw [show M-p=M-(p+1)+1 by omega,window_split]

theorem uniform_step (hp : p+1 ≤ M) (h : Uniform M (p+1) v) : Uniform M p v := by
  intro i hi j hj
  rw [reduce_step hp,h i (by omega) j (by omega),h (i+1) (by omega) (j+1) (by omega),
    ← mul_add,delta_split p i j hi,Nat.cast_succ,show (p:ℂ)+1+1=p+2 by ring]
  have ne : (p:ℂ)+2 ≠ 0 := by exact_mod_cast (show p+2 ≠ 0 by omega)
  have ne' : (p:ℂ)+1 ≠ 0 := by exact_mod_cast p.succ_ne_zero
  field_simp

theorem lower_marginals (hp : p ≤ M) (h : Uniform M p v) :
    ∀ r ≤ p, Uniform M r v := by
  intro r hr
  induction hr using Nat.decreasingInduction with
  | self => exact h
  | of_succ k hk ih => exact uniform_step (by omega) ih

theorem unit_of_uniform (hp : p ≤ M) (h : Uniform M p v)
    (supp : ∀ i, M < i → v i = 0) : UnitState M v := by
  have hz := lower_marginals hp h 0 (by omega) 0 le_rfl 0 le_rfl
  refine ⟨supp,?_⟩
  have wid : window v 0 = v := by funext i; simp [window]
  simpa [reduced,delta,weight,wid] using hz

theorem signed_gram {A : ℕ → Word} (sig : Signed N A v)
    (i j : ℕ) (hi : i ≤ N) (hj : j ≤ N) :
    reduced (2*N) N v i j = pair N (A i) (A j) := by
  rw [reduced,show 2*N-N = N by omega]
  exact reversed_gram A v sig i j hi hj

theorem reduced_center (hN : 3 ≤ n+2) (eq : 2*K = n+2)
    (orth : Orthonormal (n+2) C) (h : Flat (n+2) C G)
    (sig : Signed (n+2) (centered (n+2) C) v) (i j : ℕ) (hi : i ≤ n+1) (hj : j ≤ n+1) :
    reduced (2*(n+2)) (n+1) v i j =
      (1 - (K:ℂ)/(↑(n+2:ℕ)+1))/2 * delta (n+1) i j := by
  have recu := centered_recurrence hN eq orth h i (by omega) j (by omega)
  have unif := uniform_survivor eq h (balance hN eq orth h) i j hi hj
  rw [reduce_step (by omega : n+1+1 ≤ 2*(n+2)),signed_gram sig i j (by omega) (by omega),
    signed_gram sig (i+1) (j+1) (by omega) (by omega),
    centered_gram orth i j (by omega) (by omega),
    centered_gram orth (i+1) (j+1) (by omega) (by omega), sub_add_sub_comm, ← mul_add,
    ← mul_add,recu,← survivor_eq,unif]
  ring

theorem reduced_scale (M r : ℕ) (a : ℝ) (v : Word) (i j : ℕ) :
    reduced M r (fun t => (a:ℂ) * v t) i j = (a:ℂ)^2 * reduced M r v i j := by
  change pair (M-r) (fun t => (a:ℂ)*window v i t) (fun t => (a:ℂ)*window v j t) = _
  rw [pair_scale_left,pair_scale_right,Complex.conj_ofReal,reduced]
  ring

end ParticleLoss.Symmetric
