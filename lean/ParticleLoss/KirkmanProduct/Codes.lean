/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.KirkmanProduct.Cells
public import ParticleLoss.Directions.Statements
import Mathlib.Tactic

/-! # Product closure and the three optimal codes -/

@[expose] public section
noncomputable section

namespace ParticleLoss.KirkmanProduct
open Finset Families Kirkman
variable {m n K L : ℕ} {α β : Type} [DecidableEq α] [DecidableEq β]

theorem closure_proof (hm : ExistsAt m) (hn : ExistsAt n) (pos : 1 ≤ n) :
    ExistsAt (m*n) := by
  obtain ⟨k,D,d,fd⟩ := hm
  obtain ⟨l,E,e,fe⟩ := hn
  have nz : NeZero n := ⟨by omega⟩
  have count := (empty_class pos e fe).2.2
  have odd : Odd n := ⟨l,by omega⟩
  obtain ⟨u,hu⟩ := as_table d fd
  obtain ⟨v,hv⟩ := as_table e fe
  obtain ⟨s,hs⟩ := positions_proof hu
  exact ⟨_,_,certify (multiply_proof hu hv hs odd)⟩

theorem power_fifteen (a : ℕ) (ha : 1 ≤ a) : ExistsAt (15^a) := by
  have base : ExistsAt 15 := ⟨_,_,resolution⟩
  induction a,ha using Nat.le_induction with
  | base => simpa using base
  | succ a _ ih =>
    rw [pow_succ]
    exact closure_proof ih base (by decide)

theorem family (a b : ℕ) (ha : 1 ≤ a) : ExistsAt (15^a * 3^b) := by
  cases b with
  | zero => simpa using power_fifteen a ha
  | succ b =>
    obtain ⟨⟨D,d,fd,_⟩,_⟩ := Directions.ternary_codes (g := b+1) (by omega)
    exact closure_proof (power_fifteen a ha) ⟨_,D,d,fd⟩ (by exact Nat.succ_le_of_lt (by positivity))

theorem codes_proof (a b : ℕ) (ha : 1 ≤ a) :
    let q := 15^a * 3^b
    ∃ D : Blocks q ((q-1)/2), Uniform D 3 2 ∧ Full D ∧ Affine.Realized 3 D ∧
      Attains 3 (cubic (extend D)) ∧ Optimal q 3 ((q+1)/2) := by
  obtain ⟨k,D,d,fd⟩ := family a b ha
  have le : 15 ≤ 15^a := by simpa using Nat.pow_le_pow_right (by decide : 0 < 15) ha
  have hp : 3 ≤ 15^a * 3^b :=
    le_trans (by omega : 3 ≤ 15^a) (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨eq,rest⟩ := all_codes hp d fd
  subst k
  exact ⟨D,d,fd,rest⟩

end ParticleLoss.KirkmanProduct
