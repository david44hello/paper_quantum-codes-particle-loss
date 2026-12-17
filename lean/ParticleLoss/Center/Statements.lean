/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Center.Rows

@[expose] public section
noncomputable section

namespace ParticleLoss.Center
open Finset Boson Directions
variable {q N n : ℕ} {G : Type} [AddCommGroup G]

theorem geometries (g : ℕ) : Geometry (Space 3 g) 3 ∧ Geometry (Space 2 g) 4 := by
  exact geometries_proof g

/-- Every occupied difference fixes the entire multiset, even for doubled pairs. -/
theorem stabilizer (h : Geometry G N) (e : Fin q ≃ G) (B : Occ q N)
    (hz : charge e B = 0) (i j : Fin q) (hi : i ∈ B.toMultiset) (hj : j ∈ B.toMultiset) :
    shift e (e j - e i) B = B := by
  exact stabilizer_proof h e B hz i j hi hj

theorem common_count (h : Geometry G N) (e : Fin q ≃ G) (B : Occ q N)
    (hz : charge e B = 0) (i j : Fin q) (hi : i ∈ B.toMultiset) (hj : j ∈ B.toMultiset) :
    B.toMultiset.count i = B.toMultiset.count j := by
  exact common_count_proof h e B hz i j hi hj

/-- A zero-sum parent determines a unique centered survivor independent of the
removed occurrence. -/
theorem same_row (h : Geometry G N) (e : Fin q ≃ G) (B : Occ q N)
    (hz : charge e B = 0) (i j : Fin q) (Y Z : Occ q (N-1))
    (hy : Y.toMultiset + {i} = B.toMultiset) (hz' : Z.toMultiset + {j} = B.toMultiset) :
    shift e (-(e i)) Y = shift e (-(e j)) Z := by
  exact same_row_proof h e B hz i j Y Z hy hz'

theorem shift_laws (h : Geometry G N) (e : Fin q ≃ G) (a : G)
    (B : Occ q N) (Y : Occ q (N-1)) :
    charge e (shift e a B) = charge e B ∧
    charge e (shift e a Y) = charge e Y - a := by
  exact shift_laws_proof h e a B Y

theorem survivor_coordinates (h : Geometry G N) (e : Fin q ≃ G) :
    Function.Bijective (label e N) ∧
    ∀ Y : Occ q (N-1), charge e (shift e (-(e (missing e Y))) Y) = 0 ∧
      ∀ i : Fin q, charge e Y + e i = 0 ↔ i = missing e Y := by
  exact survivor_coordinates_proof h e

theorem multiplicity [DecidableEq G] (h : Geometry G N) (e : Fin q ≃ G) :
    Fintype.card (Rows e N) * q = (q+N-2).choose (N-1) := by
  exact multiplicity_proof h e

end ParticleLoss.Center
