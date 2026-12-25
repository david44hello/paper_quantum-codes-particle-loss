/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Alternating.Model
public import ParticleLoss.FourFactors.Statements
public import ParticleLoss.AlignedSeeds.Statements
public import ParticleLoss.TriplingSeries.Statements
import Mathlib.Tactic

/-! # Alternating three-group constructions and their doublings -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Alternating
open ParticleLoss.Alignment ParticleLoss.FourDesigns ParticleLoss.Families
open ParticleLoss.TriplingSeries
variable {v : ℕ}

/-- Four-point tripling from any aligned seed of the required order. -/
theorem four_point {v : ℕ} (hv : 14 ≤ v) (hr : v % 12 = 2) (ha : Seed v) :
    Seed (3*v-8) := by
  let n := (v-14)/12
  have eq : v = 12*n+14 := by unfold n; omega
  rw [show 3*v-8 = 36*n+34 by omega]
  exact FourJoin.extend_seed (FourFactors.frame n) (eq ▸ ha)

/-- Both steps retain a four-point subsystem. -/
theorem step {v : ℕ} (hv : 14 ≤ v) (hr : v % 12 = 2) (ha : Seed v) :
    Seed (9*v-28) := by
  have hm := four_point hv hr ha
  have he : (3*v-8) % 12 = 10 := by omega
  rw [show 9*v-28 = 3*(3*v-8)-4 by omega]
  exact AlignedSeeds.two_point he hm

theorem parameters (g : ℕ) :
    2*evenStage g = 21*9^g+7 ∧ 14 ≤ evenStage g ∧ evenStage g % 12 = 2 ∧
      Seed (evenStage g) := by
  induction g with
  | zero => exact ⟨by decide,by decide,by decide,AlignedSeeds.fourteen⟩
  | succ g ih =>
    obtain ⟨he,hv,hr,ha⟩ := ih
    have next : evenStage (g+1) = 9*evenStage g-28 := by
      change (21*9^(g+1)+7)/2 = _
      rw [pow_succ]
      omega
    rw [next,pow_succ]
    exact ⟨by omega,by omega,by omega,step hv hr ha⟩

theorem odd_eq (g : ℕ) : oddStage g = 3*evenStage g-8 := by
  have he := (parameters g).1
  unfold oddStage
  omega

/-- Repeated tripling from the fourteen-point table. -/
theorem aligned (g : ℕ) : Seed (evenStage g) ∧ Seed (oddStage g) := by
  obtain ⟨_,hv,hr,ha⟩ := parameters g
  rw [odd_eq]
  exact ⟨ha,four_point hv hr ha⟩

theorem family_of (hv : 2 ≤ v) (he : Even v) (h : Seed v) : Family v := by
  obtain ⟨m,D,hd,_⟩ := h
  exact with_decoder hv (FourDesigns.iterate hv he ⟨m,D,hd⟩)

/-- All doublings of both stages have optimal unrestricted codes and decoders.
The ordinary resolution and square-free claims start at positive doublings. -/
theorem families (g : ℕ) : Family (evenStage g) ∧ Family (oddStage g) := by
  obtain ⟨ha,hb⟩ := aligned g
  obtain ⟨_,hv,hr,_⟩ := parameters g
  have ho := odd_eq g
  exact ⟨family_of (by omega) ⟨evenStage g/2,by omega⟩ ha,
    family_of (by omega) ⟨oddStage g/2,by omega⟩ hb⟩

/-- The first three new orders and their optimal unrestricted dimensions. -/
theorem examples : Optimal 34 4 210 ∧ Optimal 98 4 1650 ∧ Optimal 286 4 13776 := by
  exact ⟨((families 0).2.1 0).2.1,((families 1).1.1 0).2.1,
    ((families 1).2.1 0).2.1⟩

end ParticleLoss.Alternating
