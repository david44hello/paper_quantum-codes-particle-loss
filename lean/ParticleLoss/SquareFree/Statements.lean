/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SquareFree.Optimal

@[expose] public section
noncomputable section

namespace ParticleLoss.SquareFree
open Finset Matrix Nested ParticleLoss.Bound
open scoped ComplexConjugate

variable {q n m r N t K : ℕ}

/-- The occupation split preserves norms, including t = 0. -/
theorem normalized_split (ht : t ≤ N) (fermion : Bool) :
    Normalized (splitLoss q N t fermion) := by
  exact normalized_split_proof ht fermion

/-- The cut matrices preserve trace for any sector split. -/
theorem cut_tp (hn : r + m = n) (fermion : Bool) :
    ∑ Z, (cut q n m r fermion Z)ᴴ * cut q n m r fermion Z = 1 := by
  exact cut_tp_proof hn fermion

/-- The uniform sector state maps to the uniform sector state
(Theorem 3). -/
theorem cut_uniform (hn : r + m = n) (fermion : Bool) :
    ∑ Z, cut q n m r fermion Z * (cut q n m r fermion Z)ᴴ =
      (ratio q n m r : ℂ) • (1 : Matrix (Sector q m) (Sector q m) ℂ) := by
  exact cut_uniform_proof hn fermion

/-- Swapping the two groups of t particles changes all entries by
one common sign. This statement includes repeated labels, where amplitudes vanish. -/
theorem swap_groups (hh : 2*t ≤ N) (fermion : Bool) (v : Sector q N → ℂ)
    (Z : Sector q (N-2*t)) (T S : Sector q t) :
    let M := cut q (N-t) t (N-2*t) fermion Z * Matrix.of (splitLoss q N t fermion v)
    M T S = (if fermion then (-1 : ℂ) ^ (t*t) else 1) * M S T := by
  exact swap_groups_proof hh fermion v Z T S

/-- Simulating the complementary channel by a further trace
(Theorem 3). -/
theorem further_split (hh : 2*t ≤ N) (fermion : Bool) :
    Further (splitLoss q N t fermion) (cut q (N-t) t (N-2*t) fermion)
      (ratio q (N-t) t (N-2*t)) := by
  exact further_split_proof hh fermion

/-- Theorem 3 for fermions and hard-core bosons. -/
theorem square_free_bound (hq : N ≤ q) (ht : 1 ≤ t) (hh : 2*t ≤ N)
    (fermion : Bool) {W : Fin K → Sector q N → ℂ}
    (h : Corrects (splitLoss q N t fermion) W) :
    K * q.choose t ≤ q.choose (N-t) := by
  exact square_free_bound_proof hq ht hh fermion h

/-- Theorems 3 and 4, combined. For either sector the given words
attain the largest possible code dimension. -/
theorem optimal_design (D : Design q N t K) {ω : Sector q N → ℂ}
    (hω : Phases D ω) (fermion : Bool) :
    Corrects (splitLoss q N t fermion) (word D ω) ∧
    ∀ L, ∀ W : Fin L → Sector q N → ℂ, Corrects (splitLoss q N t fermion) W → L ≤ K := by
  exact optimal_design_proof D hω fermion

end ParticleLoss.SquareFree
