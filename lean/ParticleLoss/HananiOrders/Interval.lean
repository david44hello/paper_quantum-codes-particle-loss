/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiOrders.Basic
import Mathlib.Tactic

/-! # The recursive intervals including an empty fifth group -/
@[expose] public section
noncomputable section

namespace ParticleLoss.HananiOrders
open Finset Hanani HananiGlue GroupDesign KirkmanOrders
variable {n q t : ℕ}
theorem apply_interval {R : Type} [CommRing R] [Fintype R] [DecidableEq R]
    {a : Fin 4 → R} (ha : Transversal.slopes a) {t : ℕ} (ht : t ≤ Fintype.card R)
    (full : H (Fintype.card R)) (last : H t) : H (4*Fintype.card R+t) := by
  obtain ⟨S,_,hc⟩ := exists_subset_card_eq (s := (univ : Finset R)) (by simpa using ht : t ≤ _)
  have result := HananiGlue.recurse (Transversal.incidence S ha) (Transversal.size S a)
    (fun i => by
      cases i
      · rw [Transversal.small_group,hc]
        exact last
      · rw [Transversal.large_group]
        exact full)
  rw [(Transversal.counts S).1,hc] at result
  exact result

theorem residue_interval (hq : q % 6 = 1 ∨ q % 6 = 5) : Interval q := by
  have : NeZero q := ⟨by omega⟩
  let a := fun i : Fin 4 => (i.val : ZMod q)
  have pos (i j : Fin 4) (h : i < j) : IsUnit (a j - a i) := by
    have lt : i.val < j.val := h
    unfold a
    rw [← Nat.cast_sub (le_of_lt lt), ZMod.isUnit_iff_coprime]
    have cases : j.val-i.val = 1 ∨ j.val-i.val = 2 ∨ j.val-i.val = 3 := by omega
    rcases cases with e | e | e
    · rw [e]; exact Nat.coprime_one_left q
    · rw [e,Nat.prime_two.coprime_iff_not_dvd]; omega
    · rw [e,Nat.prime_three.coprime_iff_not_dvd]; omega
  have ha : Transversal.slopes a := by
    intro i j hn
    rcases lt_or_gt_of_ne hn with e | e
    · rw [← neg_sub]
      exact (pos i j e).neg
    · exact pos j i e
  intro t ht full last
  have h := apply_interval ha (t := t)
  rw [ZMod.card] at h
  exact h ht full last

theorem on_field (F : Type) [Field F] [Fintype F] (hq : 4 ≤ Fintype.card F) :
    Interval (Fintype.card F) := by
  classical
  let f : Fin 4 ↪ F := (Fin.castLEEmb hq).trans (Fintype.equivFin F).symm.toEmbedding
  have ha : Transversal.slopes f := fun _ _ hn => isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr (f.injective.ne hn))
  exact fun _ ht full last => apply_interval ha ht full last

theorem field_power {p r : ℕ} (hp : p.Prime) (hr : r ≠ 0) (hq : 4 ≤ p^r) :
    Interval (p^r) := by
  have : Fact p.Prime := ⟨hp⟩
  let : Fintype (GaloisField p r) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p r) = p^r := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p r hr]
  rw [← hc] at hq ⊢
  exact on_field _ hq

theorem interval_proof (hq : Usable q) : Interval q := by
  rcases hq with rfl | rfl | rfl | rfl | h
  · exact field_power (p := 2) (r := 2) (by decide) (by decide) (by decide)
  · exact field_power (p := 2) (r := 3) (by decide) (by decide) (by decide)
  · exact field_power (p := 3) (r := 2) (by decide) (by decide) (by decide)
  · exact field_power (p := 2) (r := 4) (by decide) (by decide) (by decide)
  · exact residue_interval h

end ParticleLoss.HananiOrders
