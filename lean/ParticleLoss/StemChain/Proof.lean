/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.StemChain.Model
public import ParticleLoss.EvenFactors.Statements
public import ParticleLoss.AlignedSeeds.Statements
public import ParticleLoss.TriplingSeries.Statements
import Mathlib.Tactic

/-! # Iterating the order implication from two actual embedded systems -/
@[expose] public section
noncomputable section

namespace ParticleLoss.StemChain
open ParticleLoss.Subsystem ParticleLoss.FourDesigns ParticleLoss.TriplingSeries ParticleLoss.Families

/-- The larger output retains an embedded copy of the previous resolution. -/
theorem next_order {s v : ℕ} (hs : 2 ≤ s) (he : Even s) (k : ℕ)
    (hv : v = 2*s+12*k+6) (ha : Extension s v) :
    Extension v (3*v-2*s) := by
  let n : EvenJoin.Shape := ⟨k,s/2-1⟩
  have hs' : EvenJoin.stem n = s := by
    obtain ⟨a,ha⟩ := he
    change 2*(s/2-1)+2 = s
    omega
  have hv' : EvenJoin.width n + EvenJoin.stem n = v := by
    change 2*(s/2-1)+2 = s at hs'
    change 12*k+2*(s/2-1)+8+(2*(s/2-1)+2) = v
    omega
  have ho : 3*EvenJoin.width n + EvenJoin.stem n = 3*v-2*s := by omega
  have h := EvenJoin.grow (EvenFactors.frame n)
  rw [ho,hv',hs'] at h
  exact h ha

theorem start (s k : ℕ) : order s k 0 = s := by
  unfold order
  rw [pow_zero,mul_one]
  omega

theorem advance (s k j : ℕ) : order s k (j+1) = 2*order s k j+12*k+6 := by
  have hl : s+12*k+6 ≤ (s+12*k+6)*2^j := Nat.le_mul_of_pos_right _ (by positivity)
  unfold order
  rw [pow_succ,← mul_assoc]
  omega

theorem sizes {s : ℕ} (hs : 2 ≤ s) (he : Even s) (k j : ℕ) :
    2 ≤ order s k j ∧ Even (order s k j) := by
  cases j with
  | zero => rw [start]; exact ⟨hs,he⟩
  | succ j =>
    rw [advance]
    exact ⟨by omega,⟨order s k j+6*k+3,by omega⟩⟩

/-- The same k works for every pair of consecutive orders. -/
theorem iterate {s : ℕ} (hs : 2 ≤ s) (he : Even s) (k : ℕ)
    (ha : Extension s (2*s+12*k+6)) (j : ℕ) :
    Extension (order s k j) (order s k (j+1)) := by
  induction j with
  | zero =>
    rw [advance,start]
    exact ha
  | succ j ih =>
    obtain ⟨hl,hp⟩ := sizes hs he k j
    have h := next_order hl hp k (advance s k j) ih
    have eq : 3*order s k (j+1)-2*order s k j = order s k (j+1+1) := by
      rw [advance s k (j+1),advance s k j]
      omega
    rw [eq] at h
    exact h

/-- Unrestricted codes and decoders at every stage and doubling.
Ordinary and square-free conclusions begin at positive doublings. -/
theorem families {s : ℕ} (hs : 2 ≤ s) (he : Even s) (k : ℕ)
    (ha : Extension s (2*s+12*k+6)) (j : ℕ) : Family (order s k j) := by
  obtain ⟨ht,he'⟩ := sizes hs he k j
  obtain ⟨t,_,C,_,hc,_⟩ := StemChain.iterate hs he k ha j
  exact with_decoder ht (FourDesigns.iterate ht he' ⟨t,C,hc⟩)

/-- Any augmented order congruent to ten modulo twelve starts a chain. -/
theorem from_pair (k : ℕ) (ha : Aug (12*k+10)) (j : ℕ) :
    Family (order 2 k j) := by
  apply StemChain.families (by decide) (by decide) k _ j
  rw [show 2*2+12*k+6 = 12*k+10 by omega]
  exact Subsystem.pair (by omega) ha

/-- The four-point resolution embeds in the verified fourteen-point resolution. -/
theorem four_subsystem : Augmented (Ten.classes corner) ∧
    Within (Ten.classes corner) (Ten.classes AlignedSeeds.color) := by
  let e := Fin.castLEEmb (show 4 ≤ 14 by decide)
  let f := Fin.castLEEmb (show 4 ≤ 39 by decide)
  have cells : ∀ i x, (Ten.cell corner i x).map e =
      Ten.cell AlignedSeeds.color (f i) (e x) := by
    unfold e f
    decide +kernel
  refine ⟨?_,e,f,?_⟩
  · apply Ten.certify <;> decide +kernel
  · rintro i _ ⟨x,rfl⟩
    exact ⟨e x,cells i x⟩

/-- Two unconditional chains, starting at two and four. -/
theorem chains (j : ℕ) : Family (order 2 0 j) ∧ Family (order 4 0 j) := by
  have small : Extension 4 14 :=
    ⟨_,_,_,_,four_subsystem.1,AlignedSeeds.aligned_table.1,four_subsystem.2⟩
  exact ⟨from_pair 0 ⟨21,_,Ten.resolution⟩ j,
    StemChain.families (by decide) (by decide) 0 small j⟩

/-- The first two stages beyond the known three-group cases. -/
theorem examples : Optimal 58 4 590 ∧ Optimal 74 4 950 ∧
    Optimal 122 4 2542 ∧ Optimal 154 4 4030 := by
  exact ⟨((chains 3).1.1 0).2.1,((chains 3).2.1 0).2.1,
    ((chains 4).1.1 0).2.1,((chains 4).2.1 0).2.1⟩

end ParticleLoss.StemChain
