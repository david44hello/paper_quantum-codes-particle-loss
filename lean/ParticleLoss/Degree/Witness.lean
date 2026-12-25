/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Degree.Identify
import Mathlib.Tactic

/-! # A nonzero witness in every layer -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Degree
open Finset Matrix ParticleLoss.Boson ParticleLoss.Okada ParticleLoss.Ladder ParticleLoss.Layers
open scoped ComplexConjugate
variable {q N n K j : ℕ}

theorem seed (hq : 2 ≤ q) (n : ℕ) :
    ∃ X : Endo q n, X ≠ 0 ∧ composite q n X = 0 := by
  cases n with
  | zero => exact ⟨1,one_ne_zero,rfl⟩
  | succ n =>
    let a : Fin q := ⟨0,by omega⟩
    let b : Fin q := ⟨1,by omega⟩
    let x (i : Fin q) : Occ q (n+1) → ℂ := Pi.single (Sym.replicate (n+1) i) 1
    have hx (i k : Fin q) (h : i ≠ k) : ann n i *ᵥ x k = 0 := by
      funext B
      have he : Sym.cons i B ≠ Sym.replicate (n+1) k := by
        intro eq
        exact h (Sym.mem_replicate.mp (eq ▸ Sym.mem_cons_self i B)).2
      dsimp only [x]
      rw [mulVec,dotProduct,Ladder.row,Pi.single_apply,ite_eq_right he,mul_zero,Pi.zero_apply]
    refine ⟨vecMulVec (x a) (star (x b)),?_,?_⟩
    · intro h
      have he := congrArg (fun M : Endo q (n+1) =>
        M (Sym.replicate (n+1) a) (Sym.replicate (n+1) b)) h
      simp [vecMulVec_apply,x] at he
    · rw [composite,LinearMap.comp_apply]
      suffices contract q n (vecMulVec (x a) (star (x b))) = 0 by rw [this,map_zero]
      change (∑ i, ann n i * vecMulVec (x a) (star (x b)) * (ann n i)ᴴ) = 0
      refine sum_eq_zero fun i _ => ?_
      rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← star_mulVec]
      by_cases h : i = a
      · have he : i ≠ b := by subst i; exact fun e => Nat.zero_ne_one (congrArg Fin.val e)
        rw [hx i b he,star_zero,vecMulVec_zero]
      · rw [hx i a h,zero_vecMulVec]

theorem witness (hq : 2 ≤ q) (hj : j ≤ n) :
    ∃ X : Endo q n, X ≠ 0 ∧ composite q n X = (value q n j : ℂ) • X := by
  induction n, hj using Nat.le_induction with
  | base =>
    obtain ⟨X,hx,he⟩ := seed hq j
    exact ⟨X,hx,by simp [he,value]⟩
  | succ n hj ih =>
    obtain ⟨X,hx,he⟩ := ih
    have ht := lift_value X he
    refine ⟨raiseBoth q n X,?_,?_⟩
    · intro h
      rw [h,map_zero] at ht
      exact (smul_ne_zero (value_ne hq hj) hx) ht.symm
    · rw [composite,LinearMap.comp_apply,ht,map_smul]

/-- No label between zero and the particle count is absent. -/
theorem nonzero (hq : 2 ≤ q) (hj : j ≤ n) : part q n j ≠ 0 := by
  obtain ⟨X,hx,he⟩ := witness hq hj
  intro h
  have hf := fixes hq hj X he
  rw [h,LinearMap.zero_apply] at hf
  exact hx hf.symm

end ParticleLoss.Degree
