/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Transversal.Blocks
public import ParticleLoss.SmallGroups.Statements
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Counting retained points and applying the recursive construction -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Transversal
open Finset GroupDesign
variable {R : Type} [CommRing R] [Fintype R] [DecidableEq R]

theorem on_fiber (S : Finset R) (i : Group) (p : Points S) :
    p ∈ fiber (index S) i ↔ p.val.1 = i := by
  rw [fiber,mem_filter,and_iff_right (mem_univ _)]
  rfl

theorem small_group (S : Finset R) : (fiber (index S) none).card = S.card := by
  apply card_bij (fun p _ => p.val.2)
  · exact fun p hp => p.property ((on_fiber _ _ _).mp hp)
  · intro p hp q hq he
    exact Subtype.ext (Prod.ext (((on_fiber _ _ _).mp hp).trans ((on_fiber _ _ _).mp hq).symm) he)
  · exact fun b hb => ⟨⟨(none,b),fun _ => hb⟩,(on_fiber _ _ _).mpr rfl,rfl⟩

theorem large_group (S : Finset R) (i : Fin 4) :
    (fiber (index S) (some i)).card = Fintype.card R := by
  rw [← card_univ]
  apply card_bij (fun p _ => p.val.2)
  · exact fun _ _ => mem_univ _
  · intro p hp q hq he
    exact Subtype.ext (Prod.ext (((on_fiber _ _ _).mp hp).trans ((on_fiber _ _ _).mp hq).symm) he)
  · exact fun b _ => ⟨⟨(some i,b),by simp⟩,(on_fiber _ _ _).mpr rfl,rfl⟩

theorem counts_proof (S : Finset R) :
    Fintype.card (Points S) = 4*Fintype.card R+S.card ∧
    (fiber (index S) none).card = S.card ∧
    ∀ i, (fiber (index S) (some i)).card = Fintype.card R := by
  refine ⟨?_,small_group S,large_group S⟩
  have he : (univ : Finset (Points S)).card =
      ∑ i : Group, (fiber (index S) i).card :=
    card_eq_sum_card_fiberwise (f := index S) (fun _ _ => mem_univ _)
  rw [card_univ,Fintype.sum_option] at he
  simpa only [small_group,large_group,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,add_comm]
    using he

theorem interval_proof {a : Fin 4 → R} (ha : slopes a) {t : ℕ} (ht : t ≤ Fintype.card R)
    (full : K (Fintype.card R)) (last : K t) : K (4*Fintype.card R+t) := by
  obtain ⟨S,_,hc⟩ := exists_subset_card_eq (s := (univ : Finset R)) (by simpa using ht : t ≤ _)
  have result := SmallGroups.recurse (incidence_proof S ha) (size_proof S a) (fun i => by
    cases i
    · rw [small_group,hc]
      exact last
    · rw [large_group]
      exact full)
  rw [(counts_proof S).1,hc] at result
  exact result

end ParticleLoss.Transversal
