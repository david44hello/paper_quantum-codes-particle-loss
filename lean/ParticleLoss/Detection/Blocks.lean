/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Detection.Model
public import ParticleLoss.Distribution.Statements
import Mathlib.Tactic

/-! # Compression of the centered frame -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Detection
open Finset Matrix ParticleLoss.Boson ParticleLoss.Okada ParticleLoss.Ladder ParticleLoss.Layers ParticleLoss.OneFrame ParticleLoss.Distribution
open scoped ComplexConjugate
variable {q N n K j : ℕ}
variable {W : Fin K → Occ q n → ℂ}

open ParticleLoss.Equality

theorem trace_block (W : Fin K → Occ q n → ℂ) (X : Endo q n) :
    hs (proj W) X = trace (block W X) := by
  rw [hs,Distribution.hermitian,proj,block,trace_mul_cycle,trace_mul_cycle]

theorem block_sub (W : Fin K → Occ q n → ℂ) (X Y : Endo q n) :
    block W (X-Y) = block W X - block W Y := by
  simp only [block,Matrix.mul_sub,Matrix.sub_mul]

theorem block_smul (W : Fin K → Occ q n → ℂ) (X : Endo q n) (a : ℂ) :
    block W (a • X) = a • block W X := by
  rw [block,block,Matrix.mul_smul,Matrix.smul_mul]

/-- The ordered occupation matrices use the logical bra in the first slot. -/
theorem products (hn : 1 ≤ n) (W : Fin K → Occ q n → ℂ) (i k : Fin q) (x y : Fin K) :
    block W (gen n i k) x y =
      Compression.product n (splitLoss q n 1) W (Equality.mode i) (Equality.mode k) x y := by
  cases n with
  | zero => omega
  | succ n =>
    have he (a : Fin q) (k : Fin K) (Y : Occ q n) :
        (ann n a * basisMatrix W) Y k = Equality.annihilate (W k) a Y :=
      congrFun (Ladder.physical (W k) a) Y
    rw [block,gen,← Matrix.mul_assoc,← conjTranspose_mul,Matrix.mul_assoc,
      Matrix.mul_apply,Compression.product]
    refine sum_congr rfl fun Y _ => ?_
    rw [conjTranspose_apply,he,he,starRingEnd_apply]
    rfl

theorem modes_sum (f : Occ q 1 → ℂ) : ∑ e, f e = ∑ i : Fin q, f (mode i) :=
  (Equiv.sum_comp (Equiv.ofBijective _ (mode_bijective q)) f).symm

theorem uncentered (hn : 1 ≤ n) (W : Fin K → Occ q n → ℂ)
    (H : Occ q 1 → Occ q 1 → ℂ) (x y : Fin K) :
    Compression.compression n (splitLoss q n 1) W H x y =
      ∑ i, ∑ k, H (mode i) (mode k) * block W (gen n i k) x y := by
  rw [Compression.compression,modes_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [modes_sum]
  simp only [products hn]

theorem total_block (W : Fin K → Occ q n → ℂ) (x y : Fin K) :
    ∑ i : Fin q, block W (gen n i i) x y = (n:ℂ) * block W 1 x y := by
  rw [← Matrix.sum_apply]
  simp only [block,← Matrix.sum_mul,← Matrix.mul_sum,total,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_apply,smul_eq_mul]

theorem correction (W : Fin K → Occ q n → ℂ) (i k : Fin q) (x y : Fin K) :
    block W (OneFrame.unit n i k) x y = block W (gen n i k) x y -
      if i = k then ((n:ℂ)/q) * block W 1 x y else 0 := by
  rw [OneFrame.unit,block_sub,Matrix.sub_apply]
  split
  · rw [block_smul,Matrix.smul_apply,smul_eq_mul]
  · simp [block]

/-- The centered unit is a traceless test on the one-particle sector. -/
theorem centered_test (hq : 2 ≤ q) (hn : 1 ≤ n) (W : Fin K → Occ q n → ℂ)
    (i k : Fin q) :
    (∑ e, testUnit i k e e) = 0 ∧
    ∀ x y, block W (OneFrame.unit n i k) x y =
      Compression.compression n (splitLoss q n 1) W (testUnit i k) x y := by
  constructor
  · rw [modes_sum]
    have ne : (q:ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    by_cases e : i = k
    · subst k
      simp [testUnit,(mode_bijective q).1.eq_iff,sum_sub_distrib,mul_inv_cancel₀ ne]
    · have hf (a : Fin q) : ¬(a = i ∧ a = k) := fun h => e (h.1.symm.trans h.2)
      simp [testUnit,(mode_bijective q).1.eq_iff,e,hf]
  · intro x y
    rw [uncentered hn,correction]
    simp only [testUnit,(mode_bijective q).1.eq_iff,sub_mul,sum_sub_distrib,
      ite_and,ite_mul,zero_mul,one_mul]
    by_cases e : i = k
    · simp [e,← Finset.mul_sum,total_block]
      ring
    · simp [e]

end ParticleLoss.Detection
