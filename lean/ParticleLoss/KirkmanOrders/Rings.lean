/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.KirkmanOrders.Model
public import ParticleLoss.Transversal.Statements
import Mathlib.Tactic

/-! # Intervals from residue rings and fields -/

@[expose] public section
noncomputable section

namespace ParticleLoss.KirkmanOrders
open Finset Families Kirkman GroupDesign
variable {n q p r : ℕ}

theorem modular_proof (hq : q % 6 = 1 ∨ q % 6 = 5) : Window q := by
  haveI : NeZero q := ⟨by omega⟩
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
  have h := Transversal.interval ha (t := t)
  rw [ZMod.card] at h
  exact h ht full last

theorem field_window (F : Type) [Field F] [Fintype F] (hq : 4 ≤ Fintype.card F) :
    Window (Fintype.card F) := by
  classical
  let f : Fin 4 ↪ F := (Fin.castLEEmb hq).trans (Fintype.equivFin F).symm.toEmbedding
  have ha : Transversal.slopes f := fun _ _ hn => isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr (f.injective.ne hn))
  exact fun _ ht full last => Transversal.interval ha ht full last

theorem prime_power_proof (hp : p.Prime) (hr : r ≠ 0) (hq : 4 ≤ p^r) :
    Window (p^r) := by
  haveI : Fact p.Prime := ⟨hp⟩
  letI : Fintype (GaloisField p r) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p r) = p^r := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p r hr]
  rw [← hc] at hq ⊢
  exact field_window _ hq

theorem window_proof (hq : Usable q) : Window q := by
  rcases hq with rfl | rfl | rfl | rfl | h
  · exact prime_power_proof (p := 2) (r := 2) (by decide) (by decide) (by decide)
  · exact prime_power_proof (p := 2) (r := 3) (by decide) (by decide) (by decide)
  · exact prime_power_proof (p := 3) (r := 2) (by decide) (by decide) (by decide)
  · exact prime_power_proof (p := 2) (r := 4) (by decide) (by decide) (by decide)
  · exact modular_proof h

end ParticleLoss.KirkmanOrders
