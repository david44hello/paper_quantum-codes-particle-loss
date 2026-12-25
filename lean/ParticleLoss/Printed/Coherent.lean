/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Printed.Moments
import Mathlib.Tactic

/-! # Coherent matrix entries of the printed maps -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Printed
open Finset ParticleLoss.TwoMode ParticleLoss.Symmetric
open scoped ComplexConjugate
variable {M N K n r p j : ℕ}

theorem build_pair (n : ℕ) (bs : List Bool) (x y : Word) :
    pair (n+bs.length) (build n bs x) y =
      ((n+bs.length).descFactorial bs.length : ℂ) * pair n x (window y (bs.count true)) := by
  induction bs generalizing y with
  | nil =>
    have e : window y 0 = y := by funext i; simp [window]
    simp [build,e]
  | cons b bs ih =>
    have e : window (slice b y) (bs.count true) = window y ((b::bs).count true) := by
      funext i
      cases b <;> simp [window,slice,Nat.add_assoc,Nat.add_comm]
    rw [List.length_cons,← Nat.add_assoc, build, create_pair, ih,e,
      Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.cast_succ, mul_assoc]

theorem shifted_coherent (n r a : ℕ) (ha : a ≤ r) (z w : ℂ) (i : ℕ) (hi : i ≤ n) :
    window (coherent (n+r) z w) a i =
      z^a * w^(r-a) * (z^i * w^(n-i)) := by
  rw [window, coherent, show n+r-(a+i)=r-a+(n-i) by omega,pow_add,pow_add]
  ring

theorem window_pair (n r s a b : ℕ) (ha : a ≤ r) (hb : b ≤ s) (z w u v : ℂ) :
    pair n (window (coherent (n+r) z w) a) (window (coherent (n+s) u v) b) =
      (conj u*z+conj v*w)^n * (conj u)^b * (conj v)^(s-b) * z^a * w^(r-a) := by
  rw [pair,add_pow]
  simp only [Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  have lt := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [shifted_coherent n r a ha z w i lt,shifted_coherent n s b hb u v i lt]
  simp only [map_mul,map_pow,weight,mul_pow]
  ring

theorem coherent_entry (hj : 1 ≤ j) (s : Index j) (z w u v : ℂ) :
    pair (out j) (act j s (coherent (4*j) z w)) (coherent (out j) u v) =
      factor j * ((out j).descFactorial (j-1) : ℂ) *
        (conj u*z + conj v*w)^(3*j) *
        (conj u)^s.1.val * (conj v)^(j-1-s.1.val) * z^s.2.val * w^(j-s.2.val) := by
  have hpair := build_pair (3*j) (letters j s.1) (window (coherent (4*j) z w) s.2)
    (coherent (out j) u v)
  rw [degree_out hj s, letters_count s, letters_size s] at hpair
  have inner := window_pair (3*j) j (j-1) s.2 s.1 (by omega) (by omega) z w u v
  rw [show 3*j+j=4*j by omega,show 3*j+(j-1)=out j by unfold out;omega] at inner
  unfold act
  rw [pair_scale_left,hpair,inner]
  ring

end ParticleLoss.Printed
