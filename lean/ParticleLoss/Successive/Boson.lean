/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Successive.Recovery
public import ParticleLoss.Boson.Statements
import Mathlib.Tactic

/-! # Successive splits with repeated occupations -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Successive
open Finset Matrix ParticleLoss.Nested ParticleLoss.Boson
open scoped ComplexConjugate
variable {q N s t K : ℕ}

theorem scale_regroup (N : ℕ) (hs : s ≤ t) :
    scale (N.choose s) * scale ((N-s).choose (t-s)) =
      scale (N.choose t) * scale (t.choose s) := by
  rw [scale_mul, scale_mul, Nat.choose_mul hs]

theorem ways_regroup (A F E : Multiset (Fin q)) :
    ways (A+F+E) E * ways (A+F) F = ways (A+F+E) (F+E) * ways (F+E) E := by
  unfold ways
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [Multiset.count_add]
  rw [Nat.choose_mul (Nat.le_add_left (E.count i) (F.count i)), Nat.add_sub_cancel,
    Nat.add_sub_cancel]

theorem coeff_regroup (N : ℕ) (hs : s ≤ t) (A F E : Multiset (Fin q)) :
    coeff N s (A+F+E) E * coeff (N-s) (t-s) (A+F) F =
    coeff N t (A+F+E) (F+E) * coeff t s (F+E) E := by
  unfold coeff
  rw [mul_mul_mul_comm, mul_mul_mul_comm (Real.sqrt (ways (A+F+E) (F+E) : ℝ) : ℂ),
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _),
    ← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul, ← Nat.cast_mul,
    ways_regroup, scale_regroup N hs]

theorem boson_regroup (hs : s ≤ t) (ht : t ≤ N) :
    Regroup (Boson.splitLoss q N s) (Boson.splitLoss q N t)
      (Boson.cut q (N-s) (t-s) (N-t)) (Boson.cut q t s (t-s)) := by
  intro v A F E
  let B := Boson.join (show N-t+(t-s) = N-s by omega) A F
  let J := Boson.join (Nat.sub_add_cancel hs) F E
  let X := Boson.join (Nat.sub_add_cancel (hs.trans ht)) B E
  have hb : A.toMultiset + F.toMultiset = B.toMultiset := rfl
  have hj : F.toMultiset + E.toMultiset = J.toMultiset := rfl
  have hx : B.toMultiset + E.toMultiset = X.toMultiset := rfl
  have hx' : A.toMultiset + J.toMultiset = X.toMultiset :=
    (add_assoc A.toMultiset F.toMultiset E.toMultiset).symm
  rw [Boson.cut_apply (fun Y => Boson.splitLoss q N s v Y E) A F B hb,
    Boson.cut_apply (fun T => Boson.splitLoss q N t v A T) F E J hj]
  unfold Boson.splitLoss
  rw [Boson.cut_apply _ B E X hx, Boson.cut_apply _ A J X hx', mul_assoc, mul_assoc,
    ← hx, ← hb, ← hj, coeff_regroup N hs]

theorem boson_fewer (hs : s ≤ t) (ht : t ≤ N) {W : Fin K → Occ q N → ℂ}
    (h : Corrects (Boson.splitLoss q N t) W) : Corrects (Boson.splitLoss q N s) W := by
  exact fewer (boson_regroup hs ht) (Boson.cut_tp (by omega))
    (Boson.cut_tp (Nat.sub_add_cancel hs)) h

end ParticleLoss.Successive
