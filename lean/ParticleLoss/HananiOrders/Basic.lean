/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiOrders.Model
public import ParticleLoss.HananiGlue.Statements
public import ParticleLoss.Nineteen.Statements
public import ParticleLoss.KirkmanOrders.Statements
import Mathlib.Tactic

/-! # Initial Hanani resolutions and a double inflation -/
@[expose] public section
noncomputable section

namespace ParticleLoss.HananiOrders
open Finset Hanani HananiGlue GroupDesign KirkmanOrders
variable {n q t : ℕ}
theorem basic_proof : H 0 ∧ H 3 ∧ H 12 ∧ H 15 ∧ H 27 := by
  have h3 : H 3 := ⟨_,_,_,Nineteen.nineteen.1⟩
  refine ⟨HananiLocal.singleton,h3,?_,?_,?_⟩
  · have h := HananiGlue.recurse SmallGroups.four.1 (fun i => .inl (SmallGroups.four.2 i))
      (fun a => by
        have eq : (fiber (Prod.fst : Fin 4 × Fin 3 → Fin 4) a).card = 3 := by
          revert a
          decide +kernel
        rw [eq]
        exact h3)
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
    exact h
  · have h := HananiGlue.recurse SmallGroups.five.1 (fun i => .inl (SmallGroups.five.2 i))
      (fun a => by rw [SmallGroups.group_card]; exact h3)
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
    exact h
  · have h := HananiGlue.recurse Tetrahedra.translations.1
      (fun i => .inl (Tetrahedra.translations.2 i))
      (fun a => by rw [Tetrahedra.group_sizes.1]; exact h3)
    rw [Tetrahedra.card_v] at h
    exact h

theorem triple {X G I : Type} [Fintype X] [DecidableEq G] {g : X → G} {B : I → Finset X}
    (h : Design g B) (size : ∀ i, (B i).card = 4 ∨ (B i).card = 5)
    (hs : ∀ a, H ((fiber g a).card*3)) : H (Fintype.card X*3) := by
  have smallTiles (i : I) : Tile ↥(B i) := by
    rcases size i with he | he
    · exact tile_congr (Fintype.equivOfCardEq (by simp [he]))
        (show Tile (Fin 4) from ⟨_,SmallGroups.fourBlock,SmallGroups.four⟩)
    · exact tile_congr (Fintype.equivOfCardEq (by simp [he])) SmallGroups.five_tile
  obtain ⟨J,C,hd,hc⟩ := inflate h smallTiles
  have result := HananiGlue.recurse hd (fun i => .inl (hc i))
    (fun a => by rw [fiber_triple]; exact hs a)
  rw [Fintype.card_prod,Fintype.card_fin] at result
  exact result

theorem sixty_six_proof (h : H 6) : H 66 := by
  let a := fun i : Fin 4 => (i.val : ZMod 5)
  have ha : Transversal.slopes a := by
    intro i j hn
    have aux : ∀ i j : Fin 4, i < j → Nat.Coprime (j.val-i.val) 5 := by decide
    have pos (u v : Fin 4) (lt : u < v) : IsUnit (a v - a u) := by
      unfold a
      rw [← Nat.cast_sub (show u.val ≤ v.val from le_of_lt lt), ZMod.isUnit_iff_coprime]
      exact aux u v lt
    rcases lt_or_gt_of_ne hn with lt | lt
    · rw [← neg_sub]
      exact (pos i j lt).neg
    · exact pos j i lt
  let S : Finset (ZMod 5) := {0,1}
  have hs : S.card = 2 := by decide
  have result := triple (Transversal.incidence S ha) (Transversal.size S a) (fun i => by
    cases i
    · rw [Transversal.small_group,hs]
      exact h
    · rw [Transversal.large_group,ZMod.card]
      exact basic_proof.2.2.2.1)
  rw [(Transversal.counts S).1,hs,ZMod.card] at result
  exact result

end ParticleLoss.HananiOrders
