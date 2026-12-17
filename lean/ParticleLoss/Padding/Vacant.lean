/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Padding.Recovery
import Mathlib.Data.Finset.Preimage
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Padding
open Finset Nested
open scoped ComplexConjugate

variable {q u m N t K : ℕ} {I I' A A' E E' : Type}

theorem compatible_of_support {V : Split I A E} {V' : Split I' A' E'}
    {ι : I ↪ I'} {α : A ↪ A'} {ε : E ↪ E'}
    (inside : ∀ v a e, V' (push ι v) (α a) (ε e) = V v a e)
    (support : ∀ v a e, V' (push ι v) a e ≠ 0 → a ∈ Set.range α ∧ e ∈ Set.range ε) :
    Compatible ι α ε V V' := by
  intro v a e
  by_cases ha : a ∈ Set.range α
  · obtain ⟨a,rfl⟩ := ha
    rw [push_at]
    by_cases he : e ∈ Set.range ε
    · obtain ⟨e,rfl⟩ := he
      rw [inside, push_at]
    · rw [push_out _ _ he]
      exact of_not_not (fun h => he (support v _ _ h).2)
  · rw [push_out _ _ ha]
    exact of_not_not (fun h => ha (support v _ _ h).1)

theorem vacant_range (h : u ≤ q) (B : Sector u N) (T : Sector q m)
    (hT : T.val ⊆ (vacant h N B).val) : T ∈ Set.range (vacant h m) := by
  obtain ⟨X,_,hx⟩ := Finset.subset_map_iff.mp
    (show T.val ⊆ B.val.map (Fin.castLEEmb h) from hT)
  have hc := T.property
  rw [hx, card_map] at hc
  exact ⟨⟨X,hc⟩,Subtype.ext hx.symm⟩

theorem vacant_sign (h : u ≤ q) (fermion : Bool) (Y : Sector u (N-t)) (T : Sector u t) :
    sign (N := N) fermion (vacant h (N-t) Y) (vacant h t T) =
      sign (N := N) fermion Y T := by
  let f := Fin.castLEEmb h
  have hc : (((Y.val.map f) ×ˢ (T.val.map f)).filter fun p => p.2 < p.1).card =
      ((Y.val ×ˢ T.val).filter fun p => p.2 < p.1).card := by
    rw [← prodMap_map_product, filter_map, card_map]
    congr 1
  unfold sign
  rw [show (vacant h (N-t) Y).val = Y.val.map f from rfl,
    show (vacant h t T).val = T.val.map f from rfl, hc]

theorem vacant_inside (h : u ≤ q) (fermion : Bool) (v : Sector u N → ℂ)
    (Y : Sector u (N-t)) (T : Sector u t) :
    splitLoss q N t fermion (push (vacant h N) v) (vacant h (N-t) Y) (vacant h t T) =
    splitLoss u N t fermion v Y T := by
  have hu : (vacant h (N-t) Y).val ∪ (vacant h t T).val =
      (Y.val ∪ T.val).map (Fin.castLEEmb h) := (map_union _ _).symm
  have hc := (congrArg Finset.card hu).trans (Finset.card_map _)
  unfold splitLoss
  by_cases hs : (Y.val ∪ T.val).card = N
  · have he : (⟨_,hc.trans hs⟩ : Sector q N) = vacant h N ⟨_,hs⟩ := Subtype.ext hu
    rw [dite_eq_left (hc.trans hs), dite_eq_left hs, he, push_at, vacant_sign]
  · rw [dite_eq_right (fun he => hs (hc.symm.trans he)), dite_eq_right hs]

theorem vacant_compatible_proof (h : u ≤ q) (N t : ℕ) (fermion : Bool) :
    Compatible (vacant h N) (vacant h (N-t)) (vacant h t)
      (splitLoss u N t fermion) (splitLoss q N t fermion) := by
  apply compatible_of_support (vacant_inside h fermion)
  intro v Y T hv
  unfold splitLoss at hv
  split at hv
  next hc =>
    have hB : (⟨Y.val ∪ T.val,hc⟩ : Sector q N) ∈ Set.range (vacant h N) := by
      by_contra hout
      rw [push_out _ _ hout, zero_mul, zero_mul] at hv
      exact hv rfl
    obtain ⟨B,he⟩ := hB
    exact ⟨vacant_range h B Y (by rw [he]; exact subset_union_left),
      vacant_range h B T (by rw [he]; exact subset_union_right)⟩
  next => exact False.elim (hv rfl)

end ParticleLoss.Padding
