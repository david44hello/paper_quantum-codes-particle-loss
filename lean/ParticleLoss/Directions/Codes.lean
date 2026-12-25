/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Directions.Translate
public import ParticleLoss.Affine.Bridge
public import ParticleLoss.Families.Consequences
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Directions
open Finset Families
variable {q b g : ℕ} {G : Type} [AddCommGroup G]

def points (p g : ℕ) [NeZero p] : Fin (p^g) ≃ Space p g :=
  Fintype.equivOfCardEq (by simp [Space, ZMod.card])

/-- A resolvable triple system and the square-free and bosonic optima
at every positive power of three. No general existence premise. -/
theorem ternary_codes_proof (hg : 1 ≤ g) :
    let q := 3^g
    (∃ D : Blocks q ((q-1)/2), Uniform D 3 2 ∧ Full D ∧ Affine.Realized 3 D) ∧
      Optimal q 3 ((q+1)/2) := by
  let q := 3^g
  have hq : 3 ≤ q := by
    simpa [q] using (Nat.pow_le_pow_right (by decide : 0 < 3) hg)
  obtain ⟨m,D,d,fd,_⟩ := translate_proof (points 3 g) (by decide : 2 ≤ 3) (ternary_proof g)
  have uq : Uniform D 3 2 := d
  have hpos : 1 ≤ q := by omega
  obtain ⟨ud,_,cnt⟩ := empty_class hpos uq fd
  obtain ⟨att,he⟩ := cubic_code hpos ud cnt
  have rs := (Affine.realization (N := 3) hq (by decide) uq fd).1
  have hm : m = (q-1)/2 := by omega
  change (∃ D : Blocks q ((q-1)/2), Uniform D 3 2 ∧ Full D ∧ Affine.Realized 3 D) ∧
    Optimal q 3 ((q+1)/2)
  constructor
  · rw [← hm]
    exact ⟨D,uq,fd,rs⟩
  · rw [← he]
    exact optimal_of_attains hpos (by decide) att

/-- A resolvable quadruple system with both square-free optima and
the unrestricted optimum after adjoining the matching and constant words. -/
theorem binary_codes_proof (hg : 2 ≤ g) :
    let q := 2^g
    (∃ D : Blocks q (q.choose 3 / q), Uniform D 4 3 ∧ Full D ∧ Affine.Realized 4 D) ∧
      Optimal q 4 ((q+1)*(q+2)/6) := by
  let q := 2^g
  have hq : 4 ≤ q := Nat.pow_le_pow_right (by decide : 0 < 2) hg
  have htwo : 2 ≤ q := by omega
  have even : Even q := Even.pow_of_ne_zero (by decide : Even 2) (by omega : g ≠ 0)
  obtain ⟨m,D,d,fd,_⟩ := translate_proof (points 2 g) (by decide : 2 ≤ 4) (binary_proof g)
  have uq : Uniform D 4 3 := d
  obtain ⟨rs,count⟩ := Affine.realization (N := 4) hq (by decide) uq fd
  have hm : m = q.choose 3 / q := by
    change m*q = q.choose 3 at count
    rw [← count,Nat.mul_div_cancel _ (by omega : 0 < q)]
  obtain ⟨M,du,fu⟩ := matching_resolution htwo even
  obtain ⟨att,eq⟩ := quartic_code htwo (add_matchings uq fd du fu)
  change (∃ D : Blocks q (q.choose 3 / q), Uniform D 4 3 ∧ Full D ∧ Affine.Realized 4 D) ∧
    Optimal q 4 ((q+1)*(q+2)/6)
  constructor
  · rw [← hm]
    exact ⟨D,uq,fd,rs⟩
  · rw [← eq,Nat.mul_div_cancel_left _ (by decide : 0 < 6)]
    exact optimal_of_attains (by omega) (by decide) att

end ParticleLoss.Directions
