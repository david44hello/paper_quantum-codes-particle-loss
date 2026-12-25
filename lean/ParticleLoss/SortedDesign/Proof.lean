/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SortedDesign.Model
public import ParticleLoss.FourDesigns.Statements
public import ParticleLoss.Ten.Statements
import Mathlib.Tactic

/-! # Sorting incidence tests without changing coverage -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SortedDesign
open Finset ParticleLoss.Families ParticleLoss.FourDesigns ParticleLoss.Ten
variable {q K : ℕ}

def triple (u : Fin K → Fin q → ℕ) (x y z : Fin q) :=
  (univ.filter fun k => u k y = u k x ∧ u k z = u k x).card

def pair (u : Fin K → Fin q → ℕ) (x y : Fin q) :=
  (univ.filter fun k => u k y = u k x ∧ (cell u k x).card = 2).card

theorem swap_pair (u : Fin K → Fin q → ℕ) (x y : Fin q) :
    pair u x y = pair u y x := by
  unfold pair
  congr 1
  ext k
  simp only [mem_filter,mem_univ,true_and]
  by_cases h : u k x = u k y
  · have he : cell u k x = cell u k y := by rw [cell,cell,h]
    simp [h,he]
  · simp [h,Ne.symm h]

theorem swap_first (u : Fin K → Fin q → ℕ) (x y z : Fin q) :
    triple u x y z = triple u y x z := by
  unfold triple
  congr 1
  ext k
  simp only [mem_filter,mem_univ,true_and]
  grind

theorem swap_last (u : Fin K → Fin q → ℕ) (x y z : Fin q) :
    triple u x y z = triple u x z y := by
  unfold triple
  congr 1
  ext k
  simp only [mem_filter,mem_univ,true_and]
  exact and_comm

theorem ordered (u : Fin K → Fin q → ℕ) (h : Good u)
    (x y z : Fin q) (xy : x < y) (xz : x ≠ z) (yz : y ≠ z) :
    triple u x y z = 1 := by
  rcases lt_or_gt_of_ne yz with lt|gt
  · exact h.2.1 x y z xy lt
  rw [swap_last]
  rcases lt_or_gt_of_ne xz with lt|gt'
  · exact h.2.1 x z y lt gt
  rw [swap_first]
  exact h.2.1 z x y gt' xy

/-- Only increasing pairs and triples have to be tested. -/
theorem sorted (u : Fin K → Fin q → ℕ) (h : Good u) :
    Augmented (classes u) := by
  refine Ten.certify u h.1 ?_ ?_
  · intro x y z xy xz yz
    change triple u x y z = 1
    rcases lt_or_gt_of_ne xy with lt|gt
    · exact ordered u h x y z lt xz yz
    rw [swap_first]
    exact ordered u h y x z gt yz xz
  · intro x y xy
    change pair u x y = 1
    rcases lt_or_gt_of_ne xy with lt|gt
    · exact h.2.2 x y lt
    rw [swap_pair]
    exact h.2.2 y x gt

/-- A verified table supplies the optimal code and all its doublings. -/
theorem from_table (hq : 2 ≤ q) (he : Even q) (u : Fin K → Fin q → ℕ) (h : Good u) :
    Augmented (classes u) ∧ Attains 4 (quartic (classes u)) ∧ Optimal q 4 (K+1) ∧ Series q := by
  have ha := sorted u h
  have hw := (quartic_code hq ha).1
  exact ⟨ha,hw,optimal_of_attains (by omega) (by decide) hw,
    FourDesigns.iterate hq he ⟨K,_,ha⟩⟩

end ParticleLoss.SortedDesign
