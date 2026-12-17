/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Thirteen.Unions
public import ParticleLoss.Thirteen.First
public import ParticleLoss.Thirteen.Second
import Mathlib.Tactic

/-! # The two grids each permit at most two further omissions -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Thirteen
open Finset Families Hanani
variable {K : ℕ} {D : Blocks 13 K} {r : Fin K}

/-- For any two almost parallel classes in such a resolution the other
four classes have distinct unions. Every completion of either grid
has at most two different unions of four disjoint remaining triples. -/
theorem thirteen_proof : ¬ Present 13 := by
  classical
  rintro ⟨m,F,c,h⟩
  have hm : m = 7 := by have := h.count; omega
  have six : (univ.erase c).card = 6 := by simp [hm]
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < (univ.erase c).card by omega)
  obtain ⟨t,p,grid⟩ := paired_proof h (mem_erase.mp ha).1 (mem_erase.mp hb).1 ne
  have arr : Arranged F a b t p := grid
  have keep : Retained (Remaining F a b p) (tiles t) [] :=
    fun y hy => Or.inl (available_tile h.sts arr y hy)
  have valid : check 18 (edges t) (tiles t) [] = true := by
    cases t
    · exact first_check
    · exact second_check
  obtain ⟨L,incl,hfew⟩ := checked (family_linear h.sts a b p) 18
    (available_pairs h.sts arr) keep valid
  let G := ((univ.erase c).erase a).erase b
  have four : G.card = 4 := by
    unfold G
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hb⟩), card_erase_of_mem ha,six]
  let U := (unions L 4 0).eraseDups
  have small : U.toFinset.card ≤ 2 := U.toFinset_card_le.trans (of_decide_eq_true hfew)
  have big : G.card ≤ U.toFinset.card := by
    apply card_le_card_of_injOn (fun k => vertices (covered F p k))
    · intro k hk
      obtain ⟨nb,hk⟩ := mem_erase.mp hk
      obtain ⟨na,hk⟩ := mem_erase.mp hk
      exact List.mem_toFinset.mpr (List.mem_eraseDups.mpr
        (full_class h (mem_erase.mp hk).1 na nb incl))
    · intro k hk l _ he
      have nk := (mem_erase.mp (mem_erase.mp (mem_erase.mp hk).2).2).1
      exact distinct_covered h p k l nk he
  omega

end ParticleLoss.Thirteen
