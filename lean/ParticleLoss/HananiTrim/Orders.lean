/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiTrim.Geometry
public import ParticleLoss.HananiOrders.Statements
import Mathlib.Tactic

/-! # Two smaller indices obtained by deletion -/
@[expose] public section
noncomputable section

namespace ParticleLoss.HananiTrim
open Finset Hanani HananiGlue GroupDesign
variable {R : Type} [CommRing R] [Fintype R] [DecidableEq R]
theorem counts_proof (keep : Bool) :
    Fintype.card (Site R keep) = 4*(Fintype.card R-1) + (allowed R keep none).card ∧
      ∀ i, (fiber (group (R := R) keep) i).card = (allowed R keep i).card := by
  have hc (i : Transversal.Group) :
      (fiber (group (R := R) keep) i).card = (allowed R keep i).card := by
    apply card_bij (fun p _ => p.val.2)
    · intro p hp
      have he : p.val.1 = i := (mem_filter.mp hp).2
      exact he ▸ p.property
    · intro p hp q hq he
      exact Subtype.ext (Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he)
    · intro b hb
      exact ⟨⟨(i,b),hb⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  refine ⟨?_,hc⟩
  have he : (univ : Finset (Site R keep)).card =
      ∑ i : Transversal.Group, (fiber (group (R := R) keep) i).card :=
    card_eq_sum_card_fiberwise (f := group keep) (fun _ _ => mem_univ _)
  have hs (i : Fin 4) : (allowed R keep (some i)).card = Fintype.card R - 1 := by
    simp [allowed,card_erase_of_mem]
  rw [card_univ,Fintype.sum_option] at he
  simpa only [hc,hs,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,add_comm] using he

theorem width {q : ℕ} [NeZero q] (keep : Bool)
    (unit : ∀ i j : Fin 4, i < j → Nat.Coprime (j.val-i.val) q)
    (h : H (q-1)) (extra : H (if keep = true then q else q-1)) :
    H (4*(q-1) + (if keep = true then q else q-1)) := by
  let a := fun i : Fin 4 => (i.val : ZMod q)
  have pos (u v : Fin 4) (lt : u < v) : IsUnit (a v - a u) := by
    unfold a
    rw [← Nat.cast_sub (show u.val ≤ v.val from le_of_lt lt), ZMod.isUnit_iff_coprime]
    exact unit u v lt
  have ha : Transversal.slopes a := by
    intro i j hn
    rcases lt_or_gt_of_ne hn with lt | lt
    · rw [← neg_sub]
      exact (pos i j lt).neg
    · exact pos j i lt
  obtain ⟨total,fibers⟩ := counts_proof (R := ZMod q) keep
  have last : (allowed (ZMod q) keep none).card = if keep = true then q else q-1 := by
    cases keep <;> simp [allowed,card_erase_of_mem,ZMod.card]
  have result := HananiGlue.recurse (incidence_proof keep ha) (sizes_proof keep ha) (fun i => by
    rw [fibers]
    cases i
    · rw [last]
      exact extra
    · simpa [allowed,card_erase_of_mem,ZMod.card] using h)
  rw [total,ZMod.card,last] at result
  exact result

theorem twenty_one_proof (h4 : H 4) (h5 : H 5) : H 21 :=
  width (q := 5) true (by decide) h4 h5

theorem thirty_proof (h6 : H 6) : H 30 :=
  width (q := 7) false (by decide) h6 h6

theorem reduction_proof : ExistenceInput ↔ ∀ i ∈ remaining, H i := by
  rw [HananiOrders.reduction]
  constructor
  · exact fun h i hi => h i (mem_of_mem_erase (mem_of_mem_erase hi))
  · intro h i hi
    by_cases e : i = 21
    · subst i
      exact twenty_one_proof (h 4 (by decide)) (h 5 (by decide))
    by_cases f : i = 30
    · subst i
      exact thirty_proof (h 6 (by decide))
    exact h i (mem_erase.mpr ⟨f,mem_erase.mpr ⟨e,hi⟩⟩)

end ParticleLoss.HananiTrim
