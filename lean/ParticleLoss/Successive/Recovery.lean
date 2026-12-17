/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Successive.Trace
import Mathlib.Tactic

/-! # Prepending the extra loss to a recovery channel -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Successive
open Finset Matrix ParticleLoss.Nested ParticleLoss.Boson
open scoped ComplexConjugate
variable {q N s t K : ℕ}

variable {I A B E F J S : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F] [Fintype J]
variable [DecidableEq A] [DecidableEq B]
variable {small : Split I B E} {large : Split I A J} {D : A → Matrix F B ℂ}

omit [DecidableEq A] [DecidableEq B] in
/-- For each old recovery outcome, the sum over the extra and original
loss labels is the old decoded matrix element. -/
theorem decoded_trace (law : TraceLaw small large D)
    (R : Recovery K A S) (v w : I → ℂ) (z : S) (x y : Fin K) :
    (∑ f, ∑ e, decode (prepend D R) (small v) (z,f) x e *
      conj (decode (prepend D R) (small w) (z,f) y e)) =
      ∑ j, decode R (large v) z x j * conj (decode R (large w) z y j) := by
  have left := expand_pair (R z x) (R z y)
    (fun (p : F × E) a => ∑ b, D a p.1 b * small v b p.2)
    (fun (p : F × E) a => ∑ b, D a p.1 b * small w b p.2)
  simp only [Fintype.sum_prod_type] at left
  simp_rw [prepend_entry]
  rw [left]
  unfold TraceLaw at law
  simp_rw [law]
  exact (expand_pair (R z x) (R z y) (fun j a => large v a j) (fun j a => large w a j)).symm

theorem recovery [Fintype S] {W : Fin K → I → ℂ} {R : Recovery K A S}
    (law : TraceLaw small large D) (hd : ∑ a, (D a)ᴴ * D a = 1) (hr : Recovers large W R) :
    Recovers small W (prepend D R) := by
  refine ⟨prepend_tp hd hr.1,?_⟩
  intro k l x y
  rw [Fintype.sum_prod_type]
  simp_rw [decoded_trace law]
  exact hr.2 k l x y

theorem fewer [Fintype I] [DecidableEq J] {L : F → Matrix E J ℂ} {W : Fin K → I → ℂ}
    (regroup : Regroup small large D L)
    (hd : ∑ a, (D a)ᴴ * D a = 1) (hl : ∑ f, (L f)ᴴ * L f = 1)
    (h : Corrects large W) : Corrects small W := by
  obtain ⟨orth,S,inst,R,hr⟩ := h
  exact ⟨orth,S × F,inferInstance,prepend D R,recovery (trace_law regroup hl) hd hr⟩

end ParticleLoss.Successive
