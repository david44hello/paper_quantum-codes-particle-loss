/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Boson.Dimension

@[expose] public section
noncomputable section

namespace ParticleLoss.Boson
open Finset Matrix ParticleLoss.Bound
open scoped ComplexConjugate

variable {q n m r N t K : ℕ}

/-- Dimension of an unrestricted sector. -/
theorem sector_card (q n : ℕ) : Fintype.card (Occ q n) = (q+n-1).choose n := by
  exact sector_card_proof q n

/-- Weight of all choices of r particles from a fixed occupation. -/
theorem column_count (B : Occ q n) (r : ℕ) :
    ∑ Z : Occ q r, ways B.toMultiset Z.toMultiset = n.choose r := by
  exact column_count_proof B r

/-- Weight of the extensions of a fixed occupation by r particles. -/
theorem row_count (hq : 1 ≤ q) (T : Occ q m) (r : ℕ) :
    ∑ Z : Occ q r, ways (Z.toMultiset + T.toMultiset) Z.toMultiset =
      (q+m+r-1).choose r := by
  exact row_count_proof hq T r

/-- Trace preservation for the split of n particles into r and m. -/
theorem cut_tp (hn : r + m = n) :
    ∑ Z, (cut q n m r Z)ᴴ * cut q n m r Z = 1 := by
  exact cut_tp_proof hn

/-- Further loss sends a uniform state to a uniform state. -/
theorem cut_uniform (hq : 1 ≤ q) (hn : r + m = n) :
    ∑ Z, cut q n m r Z * (cut q n m r Z)ᴴ =
      (ratio q n m r : ℂ) • (1 : Matrix (Occ q m) (Occ q m) ℂ) := by
  exact cut_uniform_proof hq hn

/-- The splitting formula in the occupation basis. -/
theorem split_coeff (v : Occ q N → ℂ) (Y : Occ q (N-t)) (T : Occ q t)
    (B : Occ q N) (hB : Y.toMultiset + T.toMultiset = B.toMultiset) :
    splitLoss q N t v Y T =
      v B * (Real.sqrt ((ways B.toMultiset T.toMultiset : ℝ) / N.choose t) : ℂ) := by
  exact split_coeff_proof v Y T B hB

theorem normalized_split (ht : t ≤ N) : Normalized (splitLoss q N t) := by
  exact normalized_split_proof ht

/-- Swapping two groups of t bosons preserves all amplitudes. -/
theorem swap_groups (hh : 2*t ≤ N) (v : Occ q N → ℂ) (Z : Occ q (N-2*t))
    (T S : Occ q t) :
    let M := cut q (N-t) t (N-2*t) Z * Matrix.of (splitLoss q N t v)
    M T S = M S T := by
  exact swap_groups_proof hh v Z T S

/-- The complementary channel is a further trace. -/
theorem further_split (hq : 1 ≤ q) (hh : 2*t ≤ N) :
    Further (splitLoss q N t) (cut q (N-t) t (N-2*t)) (ratio q (N-t) t (N-2*t)) := by
  exact further_split_proof hq hh

/-- Theorem 3 for unrestricted bosons. -/
theorem boson_bound (hq : 1 ≤ q) (ht : 1 ≤ t) (hh : 2*t ≤ N)
    {W : Fin K → Occ q N → ℂ} (h : Corrects (splitLoss q N t) W) :
    K * (q+t-1).choose t ≤ (q+(N-t)-1).choose (N-t) := by
  exact boson_bound_proof hq ht hh h

/-- The unrestricted one-loss bound. -/
theorem one_loss_bound (hq : 1 ≤ q) (hN : 2 ≤ N) {W : Fin K → Occ q N → ℂ}
    (h : Corrects (splitLoss q N 1) W) : K * q ≤ (q+N-2).choose (N-1) := by
  exact one_loss_bound_proof hq hN h

end ParticleLoss.Boson
