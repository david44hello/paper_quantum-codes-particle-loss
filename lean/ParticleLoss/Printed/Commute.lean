/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Printed.Moments
import Mathlib.Tactic

/-! # Moving a slice through the creation operators -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Printed
open Finset ParticleLoss.TwoMode ParticleLoss.Symmetric
open scoped ComplexConjugate
variable {M N K n r p j : ℕ}

/-- A sum of windows of initial degree M, raised to degree n with at most
d creations. This records the order needed when taking a further slice. -/
inductive Raised (M : ℕ) : ℕ → ℕ → (Word → Word) → Prop where
  | base (n a : ℕ) (ha : a+n ≤ M) : Raised M n 0 (fun x => window x a)
  | up {n d A} (b : Bool) (h : Raised M n d A) :
      Raised M (n+1) (d+1) (fun x => create n b (A x))
  | add {n d A B} (a : Raised M n d A) (b : Raised M n d B) :
      Raised M n d (fun x i => A x i + B x i)
  | weaken {n d A} (a : Raised M n d A) : Raised M n (d+1) A

theorem commute (n : ℕ) (b c : Bool) (x : Word) :
    slice b (create (n+1) c x) =
      if b = c then (fun i => x i + create n c (slice b x) i)
      else create n c (slice b x) := by
  funext i
  cases b <;> cases c <;> cases i <;>
    simp [create,createX,createY,slice] <;> ring

theorem slice_raised {d : ℕ} {A : Word → Word} (h : Raised M n d A)
    (hd : d < n) (b : Bool) : Raised M (n-1) d (fun x => slice b (A x)) := by
  induction h with
  | base n a ha =>
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    simp_rw [slice_shift]
    exact Raised.base _ _ (by omega)
  | @up n d A c h ih =>
    obtain _|n := n
    · omega
    have sliced : Raised M n d (fun x => slice b (A x)) := ih (by omega)
    by_cases eq : b = c
    · simp only [commute,eq,↓reduceIte,Nat.add_sub_cancel]
      subst c
      exact Raised.add (.weaken h) (.up _ sliced)
    · simp only [commute,ite_eq_right eq,Nat.add_sub_cancel]
      exact Raised.up _ sliced
  | add _ _ ih ig => exact Raised.add (ih hd) (ig hd)
  | weaken _ ih => exact Raised.weaken (ih (by omega))

theorem build_raised (a n : ℕ) (ha : a+n ≤ M) (bs : List Bool) :
    Raised M (n+bs.length) bs.length (fun x => build n bs (window x a)) := by
  induction bs with
  | nil => exact Raised.base n a ha
  | cons b bs ih => exact Raised.up b ih

theorem unscaled_raised (hj : 1 ≤ j) (s : Index j) :
    Raised (4*j) (out j) (j-1) (fun x => build (3*j) (letters j s.1) (window x s.2)) := by
  have h := build_raised (M := 4*j) s.2 (3*j) (by omega) (letters j s.1)
  rwa [degree_out hj s,letters_size s] at h

end ParticleLoss.Printed
