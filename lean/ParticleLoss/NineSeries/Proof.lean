/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.NineSeries.Model
public import ParticleLoss.MixedLift.Statements
public import ParticleLoss.LineGlue.Statements
import Mathlib.Tactic

/-! # Affine augmented resolutions and the resulting codes -/
@[expose] public section
noncomputable section

namespace ParticleLoss.NineSeries
open Finset ParticleLoss.Starters ParticleLoss.Relabel ParticleLoss.Families
open ParticleLoss.NineGeometry ParticleLoss.LineGlue ParticleLoss.SortedDesign
open scoped ParticleLoss.Starters
variable {q : ℕ}

/-- Augmented resolution with the actual affine point and label types. -/
theorem resolve (g : ℕ) :
    ∃ A : Table (Option (Space g)) (Class (Space g) (Line (Space g))), Resolves A := by
  obtain ⟨T⟩ := MixedLift.atlas (Space g)
  exact LineGlue.assemble (lines _) nine (MixedLift.fills T)

theorem size (g : ℕ) : Fintype.card (Option (Space g)) = 9^g+1 := by
  rw [Fintype.card_option]
  change Fintype.card (Fin g → Nine) + 1 = _
  rw [Fintype.card_fun,Fintype.card_fin,card_nine]

theorem lower (g : ℕ) : 2 ≤ 9^g+1 := by
  have h : (0 : ℕ) < 9^g := by positivity
  omega

theorem parity (g : ℕ) : Even (9^g+1) :=
  ((show Odd (9 : ℕ) from ⟨4,rfl⟩).pow (n := g)).add_one

/-- The entire series including g = 0, with ordinary resolutions
and both square-free sectors at every positive doubling. -/
theorem family (g : ℕ) : Series (9^g+1) := by
  classical
  obtain ⟨A,hA⟩ := resolve g
  exact Relabel.series A hA (size g) (lower g) (parity g)

/-- Each order has a witnessing resolution with its actual quartic words
and recovery decoder. -/
theorem decoder_exists (g r : ℕ) :
    ∃ k, ∃ D : Blocks (modes g r) k,
      Augmented D ∧ Attains 4 (quartic D) ∧ Optimal (modes g r) 4 (k+1) ∧
      6*(k+1) = (modes g r+1)*(modes g r+2) := by
  obtain ⟨k,D,hd⟩ := (family g r).1
  have hq : 2 ≤ modes g r := (FourDesigns.even_scale (lower g) (parity g) r).1
  obtain ⟨ha,hk⟩ := quartic_code hq hd
  exact ⟨k,D,hd,ha,optimal_of_attains (by omega) (by decide) ha,hk⟩

/-- The first instance with mixed blocks has 1161 rows and 1162 logical labels. -/
theorem eighty_two : (∃ D : Blocks 82 1161, Augmented D ∧ Attains 4 (quartic D)) ∧
    Optimal 82 4 1162 := by
  obtain ⟨k,D,hd,ha,ho,hk⟩ := decoder_exists 2 0
  change 6*(k+1) = 83*84 at hk
  have he : k = 1161 := by omega
  subst k
  exact ⟨⟨D,hd,ha⟩,ho⟩

end ParticleLoss.NineSeries
