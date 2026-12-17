/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Printed.Commute
public import ParticleLoss.Printed.Average
import Mathlib.Tactic

/-! # Normal ordering through the required marginal order -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Printed
open Finset ParticleLoss.TwoMode ParticleLoss.Symmetric
open scoped ComplexConjugate
variable {M N K n r p j : ℕ}

variable {A B : Word → Word} {d e : ℕ}

theorem window_raised (hb : Raised M n e B) (a : ℕ) (ha : a+n ≤ M)
    (bound : M+e ≤ n+p) : Normal M p (fun x => pair n (window x a) (B x)) := by
  induction hb generalizing a with
  | base n b h =>
    have low : M-(M-n) = n := by omega
    have term := Normal.entry (M := M) (p := p) (M-n) a b (by omega) (by omega) (by omega)
    simpa only [reduced,low] using term
  | @up n e B b _ ih =>
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    simp_rw [pair_create,slice_shift]
    exact Normal.mul _ (ih _ (by omega) (by omega))
  | add _ _ ih ig =>
    simp_rw [pair_add_right]
    exact Normal.add (ih a ha bound) (ig a ha bound)
  | weaken _ ih => exact ih a ha (by omega)

theorem pair_add_left (n : ℕ) (x y z : Word) :
    pair n (fun i => x i + y i) z = pair n x z + pair n y z := by
  simp only [pair,mul_add,add_mul,sum_add_distrib]

theorem raised_pair (ha : Raised M n d A) (hb : Raised M n e B)
    (hp : p < M) (bound : M+d+e ≤ n+p) :
    Normal M p (fun x => pair n (A x) (B x)) := by
  induction ha generalizing e B with
  | base n a h => exact window_raised hb a h (by omega)
  | @up n d A b _ ih =>
    have sliced : Raised M n e (fun x => slice b (B x)) := slice_raised hb (by omega) b
    simp_rw [create_pair]
    exact Normal.mul _ (ih sliced (by omega))
  | add _ _ ih ig =>
    simp_rw [pair_add_left]
    exact Normal.add (ih hb bound) (ig hb bound)
  | weaken _ ih => exact ih hb (by omega)

theorem normal_order (hj : 1 ≤ j) (s t : Index j) :
    Normal (4*j) (2*j-1) (fun x => pair (out j) (act j s x) (act j t x)) := by
  have h := raised_pair (unscaled_raised hj s) (unscaled_raised hj t)
    (p := 2*j-1) (by omega) (by unfold out; omega)
  unfold act
  simp_rw [pair_scale_left,pair_scale_right]
  convert Normal.mul (factor j * conj (factor j)) h using 1
  funext x
  ring

theorem gram_identity (hj : 1 ≤ j) {x : Word} (uniform : Uniform (4*j) (2*j-1) x)
    (s t : Index j) : pair (out j) (act j s x) (act j t x) = gram j s t :=
  moment_average (by omega) uniform (normal_order hj s t)

end ParticleLoss.Printed
