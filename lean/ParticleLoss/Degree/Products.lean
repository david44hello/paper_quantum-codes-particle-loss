/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Degree.Insert
import Mathlib.Tactic

/-! # All products up to a given degree -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Degree
open Finset Matrix ParticleLoss.Boson ParticleLoss.Okada ParticleLoss.Ladder ParticleLoss.Layers
open scoped ComplexConjugate
variable {q N n K j : ℕ}

theorem base (q n : ℕ) : extend q 0 n 1 = (n.factorial:ℂ) • (1 : Endo q n) := by
  induction n with
  | zero => rw [same]; simp
  | succ n ih =>
    rw [more (Nat.zero_le n),ih,map_smul,lift_one,smul_smul,Nat.factorial_succ,Nat.cast_mul,
      Nat.cast_succ,mul_comm]

theorem degree_zero (q n : ℕ) :
    degree q n 0 = LinearMap.range (extend q 0 n) := by
  rw [degree]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ (rfl : _ = (1 : Endo q n))
    have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    exact ((LinearMap.range (extend q 0 n)).smul_mem_iff hn).mp ⟨1,base q n⟩
  · rintro _ ⟨X,rfl⟩
    have he : X = X 0 0 • (1 : Endo q 0) := by
      ext Y Z
      rw [Subsingleton.elim Y 0,Subsingleton.elim Z 0]
      simp
    rw [he,map_smul,base]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))

theorem all_pairs (Y : Endo q (j+1)) :
    (∑ i : Fin q, ∑ k : Fin q, insertPair i k (ann j i * Y * (ann j k)ᴴ)) =
      ((↑(j+1:ℕ):ℂ)^2) • Y := by
  have he (i k : Fin q) : insertPair i k (ann j i * Y * (ann j k)ᴴ) =
      gen (j+1) i i * Y * gen (j+1) k k := by
    simp only [insertPair,gen,Matrix.mul_assoc]
  simp only [he,← Matrix.mul_sum,← Finset.smul_sum,← Matrix.sum_mul,total,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,smul_smul,sq]

theorem higher (hj : j ≤ n) (X : Endo q j) :
    extend q j (n+1) X ∈ LinearMap.range (extend q (j+1) (n+1)) :=
  ⟨_,after hj X⟩

theorem in_next (hj : j ≤ n) (ih : degree q (n+1) j = LinearMap.range (extend q j (n+1)))
    (i k : Fin q) (X : Endo q j) :
    extend q (j+1) (n+1) (insertPair i k X) ∈ degree q (n+1) (j+1) := by
  have h1 : gen (n+1) i k * extend q j (n+1) X ∈ degree q (n+1) (j+1) := by
    rw [degree,ih]
    exact Submodule.subset_span (Or.inr ⟨i,k,_,⟨X,rfl⟩,rfl⟩)
  have h2 : extend q j (n+1) (gen j i k * X) ∈ degree q (n+1) (j+1) := by
    rw [degree,ih]
    exact Submodule.subset_span (Or.inl ⟨_,rfl⟩)
  have h3 := (degree q (n+1) (j+1)).sub_mem h1 h2
  rw [move hj,add_sub_cancel_left] at h3
  have hn : ((n+1-j:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show n+1-j ≠ 0 by omega)
  exact ((degree q (n+1) (j+1)).smul_mem_iff hn).mp h3

/-- The product filtration equals the iterated lift range. -/
theorem range_eq (hj : j ≤ n) :
    degree q n j = LinearMap.range (extend q j n) := by
  induction j with
  | zero => exact degree_zero q n
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hl : j ≤ n := Nat.le_of_succ_le_succ hj
      have hh := ih (by omega)
      apply le_antisymm
      · rw [degree,hh]
        apply Submodule.span_le.mpr
        rintro _ (⟨X,rfl⟩|⟨i,k,_,⟨X,rfl⟩,rfl⟩)
        · exact higher hl X
        · rw [move hl]
          exact Submodule.add_mem _ (higher hl _) (Submodule.smul_mem _ _ ⟨_,rfl⟩)
      · rintro _ ⟨Y,rfl⟩
        have hn : ((↑(j+1:ℕ):ℂ)^2) ≠ 0 :=
          pow_ne_zero _ (by exact_mod_cast Nat.succ_ne_zero j)
        apply ((degree q (n+1) (j+1)).smul_mem_iff hn).mp
        rw [← map_smul,← all_pairs,map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [map_sum]
        exact Submodule.sum_mem _ fun k _ => in_next hl hh i k _

end ParticleLoss.Degree
