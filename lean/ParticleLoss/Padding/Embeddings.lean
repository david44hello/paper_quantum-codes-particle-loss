/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Padding.Vacant
public import ParticleLoss.Boson.Split
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Padding
open Finset Nested
open scoped ComplexConjugate

variable {q u m N t K : ℕ} {I I' A A' E E' : Type}

theorem uncapped_range (B : Boson.Occ q m) :
    B ∈ Set.range (uncapped q m) ↔ B.toMultiset.Nodup := by
  constructor
  · rintro ⟨C,rfl⟩
    exact C.val.nodup
  · intro hn
    exact ⟨⟨⟨B.toMultiset,hn⟩, B.prop⟩, Sym.ext rfl⟩

theorem binary_ways {Y T : Multiset (Fin q)} (h : (Y + T).Nodup) :
    Boson.ways (Y + T) T = 1 := by
  apply prod_eq_one
  intro i _
  have hi := Multiset.nodup_iff_count_le_one.mp h i
  rw [Multiset.count_add] at hi ⊢
  by_cases ht : T.count i = 0
  · simp [ht]
  · rw [show Y.count i + T.count i = T.count i by omega, Nat.choose_self]

theorem uncapped_inside (ht : t ≤ N) (v : Sector q N → ℂ) (Y : Sector q (N-t))
    (T : Sector q t) :
    Boson.splitLoss q N t (push (uncapped q N) v) (uncapped q (N-t) Y) (uncapped q t T) =
      splitLoss q N t false v Y T := by
  let B := Boson.join (Nat.sub_add_cancel ht) (uncapped q (N-t) Y) (uncapped q t T)
  have hB : B.toMultiset = Y.val.val + T.val.val := rfl
  unfold Boson.splitLoss splitLoss
  rw [Boson.cut_apply _ _ _ B rfl]
  have his : (Y.val ∪ T.val).card = N ↔ Disjoint Y.val T.val := by
    rw [← card_union_eq_card_add_card, Y.property, T.property, Nat.sub_add_cancel ht]
  by_cases hd : Disjoint Y.val T.val
  · have hc := his.mpr hd
    have he : B = uncapped q N ⟨Y.val ∪ T.val,hc⟩ := by
      apply Sym.ext
      change Y.val.val + T.val.val = (Y.val ∪ T.val).val
      rw [← Finset.disjUnion_eq_union _ _ hd]
      rfl
    have hn : (Y.val.val + T.val.val).Nodup :=
      Multiset.nodup_add.mpr ⟨Y.val.nodup,T.val.nodup,Finset.disjoint_val.mpr hd⟩
    have hw : Boson.ways B.toMultiset (uncapped q t T).toMultiset = 1 :=
      binary_ways hn
    unfold Boson.coeff
    rw [hw, he, push_at, dite_eq_left hc]
    simp [sign]
  · have hn : B ∉ Set.range (uncapped q N) := by
      rw [uncapped_range,hB]
      exact fun h => hd (Finset.disjoint_val.mp (Multiset.nodup_add.mp h).2.2)
    rw [push_out _ _ hn, zero_mul, dite_eq_right (mt his.mp hd)]

theorem uncapped_compatible_proof (q N t : ℕ) (ht : t ≤ N) :
    Compatible (uncapped q N) (uncapped q (N-t)) (uncapped q t)
      (splitLoss q N t false) (Boson.splitLoss q N t) := by
  apply compatible_of_support (uncapped_inside ht)
  intro v Y T h
  let B := Boson.join (Nat.sub_add_cancel ht) Y T
  have hb : B ∈ Set.range (uncapped q N) := by
    by_contra hout
    unfold Boson.splitLoss at h
    rw [Boson.cut_apply _ _ _ B rfl, push_out _ _ hout, zero_mul] at h
    exact h rfl
  have hd := Multiset.nodup_add.mp
    (show (Y.toMultiset + T.toMultiset).Nodup from (uncapped_range B).mp hb)
  exact ⟨(uncapped_range Y).mpr hd.1, (uncapped_range T).mpr hd.2.1⟩

theorem leave_vacant_proof (hu : u ≤ q) (hk : 0 < K) (fermion : Bool)
    {W : Fin K → Sector u N → ℂ} (h : Corrects (splitLoss u N t fermion) W) :
    Corrects (splitLoss q N t fermion) (pushCode (vacant hu N) W) := by
  exact transport_proof (vacant_compatible_proof hu N t fermion) hk h

theorem hard_core_boson_proof (ht : t ≤ N) (hk : 0 < K)
    {W : Fin K → Sector q N → ℂ} (h : Corrects (splitLoss q N t false) W) :
    Corrects (Boson.splitLoss q N t) (pushCode (uncapped q N) W) := by
  exact transport_proof (uncapped_compatible_proof q N t ht) hk h

end ParticleLoss.Padding
