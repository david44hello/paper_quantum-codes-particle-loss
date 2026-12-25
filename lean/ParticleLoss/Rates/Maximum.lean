/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Rates.Model
public import ParticleLoss.Padding.Statements
public import ParticleLoss.Progression.Statements
public import ParticleLoss.Boson.Statements
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Rates
open Finset Nested Progression
open scoped ComplexConjugate

variable {q u m N t K : ℕ}

theorem bound (ht : 1 ≤ t) (hh : 2*t < N) (hq : N ≤ q)
    (kind : Kind) (h : realizable q N t kind K) :
    K * dim q t kind ≤ dim q (N-t) kind := by
  cases kind with
  | fermion =>
    obtain ⟨W,hW⟩ := h
    exact SquareFree.square_free_bound hq ht hh.le true hW
  | hardCore =>
    obtain ⟨W,hW⟩ := h
    exact SquareFree.square_free_bound hq ht hh.le false hW
  | boson =>
    obtain ⟨W,hW⟩ := h
    exact Boson.boson_bound (by omega) ht hh.le hW

theorem realize_all (ht : 1 ≤ t) (hh : 2*t < N) (huq : u ≤ q) (hk : 0 < K)
    (h : ∀ b, Maximum u N t b K) (kind : Kind) : realizable q N t kind K := by
  cases kind with
  | fermion =>
    obtain ⟨W,hW⟩ := (h true).1
    exact ⟨_,Padding.leave_vacant huq hk true hW⟩
  | hardCore =>
    obtain ⟨W,hW⟩ := (h false).1
    exact ⟨_,Padding.leave_vacant huq hk false hW⟩
  | boson =>
    obtain ⟨W,hW⟩ := (h false).1
    exact ⟨_,Padding.hard_core_boson (by omega) hk (Padding.leave_vacant huq hk false hW)⟩

theorem bounds_at_proof (ht : 1 ≤ t) (hh : 2*t < N) (hu : N ≤ u) (huq : u ≤ q)
    (P : Resolution u N) (kind : Kind) :
    ∃ K, optimum q N t kind K ∧ 0 < K ∧ 0 < u.choose t ∧ 0 < dim q t kind ∧
      u.choose (N-t) ≤ K * u.choose t ∧ K * dim q t kind ≤ dim q (N-t) kind := by
  classical
  obtain ⟨L,hL,htpos,heq,hmax,_⟩ := exact_of_resolution hu ht hh P
  have hl := realize_all ht hh huq hL hmax kind
  have he : 0 < dim q t kind := by
    cases kind <;> apply Nat.choose_pos <;> omega
  have hb (J : ℕ) (hJ : realizable q N t kind J) : J ≤ dim q (N-t) kind :=
    (Nat.le_mul_of_pos_right J he).trans (bound ht hh (hu.trans huq) kind hJ)
  let f := realizable q N t kind
  let K := Nat.findGreatest f (dim q (N-t) kind)
  have hK : f K := Nat.findGreatest_spec (hb L hl) hl
  have htop (J : ℕ) (hJ : f J) : J ≤ K := Nat.le_findGreatest (hb J hJ) hJ
  refine ⟨K,⟨hK,htop⟩,hL.trans_le (htop L hl),htpos,he,?_,bound ht hh (hu.trans huq) kind hK⟩
  rw [← heq]
  exact Nat.mul_le_mul_right _ (htop L hl)

end ParticleLoss.Rates
