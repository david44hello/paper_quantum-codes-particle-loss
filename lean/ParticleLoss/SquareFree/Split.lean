/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SquareFree.Cut
public import ParticleLoss.Bound.Symmetry
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.SquareFree
open Finset Matrix Nested ParticleLoss.Bound
open scoped ComplexConjugate

variable {q n m r N t K : ℕ}

theorem cut_apply (fermion : Bool) (v : Sector q n → ℂ) (Z : Sector q r) (T : Sector q m) :
    (∑ B, cut q n m r fermion Z T B * v B) =
      if h : (Z.val ∪ T.val).card = n then
        v ⟨Z.val ∪ T.val,h⟩ * parity fermion Z.val T.val * scale (n.choose m)
      else 0 := by
  by_cases hc : (Z.val ∪ T.val).card = n
  · let B : Sector q n := ⟨Z.val ∪ T.val,hc⟩
    rw [dite_eq_left hc, sum_eq_single B]
    · have hb : Z.val ∪ T.val = B.val := rfl
      simp only [cut, of_apply, ite_eq_left hb]
      change _ = v B * parity fermion Z.val T.val * scale (n.choose m)
      ring
    · intro C _ hn
      have hmis : Z.val ∪ T.val ≠ C.val := fun he => hn (Subtype.ext he.symm)
      rw [cut_miss fermion hmis, zero_mul]
    · simp
  · rw [dite_eq_right hc]
    apply sum_eq_zero
    intro B _
    have hmis : Z.val ∪ T.val ≠ B.val := fun he => hc ((congrArg Finset.card he).trans B.property)
    rw [cut_miss fermion hmis, zero_mul]

theorem normalized_split_proof (ht : t ≤ N) (fermion : Bool) :
    Normalized (splitLoss q N t fermion) := by
  intro v
  have h := vector_tp (cut_tp_proof (Nat.sub_add_cancel ht) (q := q) fermion) v
  simp_rw [cut_apply] at h
  exact h

theorem first_card (hh : 2*t ≤ N) (Z : Sector q (N-2*t)) (T S : Sector q t)
    (h : ((Z.val ∪ T.val) ∪ S.val).card = N) :
    (Z.val ∪ T.val).card = N-t := by
  have h₁ := card_union_le Z.val T.val
  have h₂ := card_union_le (Z.val ∪ T.val) S.val
  rw [Z.property, T.property] at h₁
  rw [h, S.property] at h₂
  omega

theorem triple_entry (hh : 2*t ≤ N) (fermion : Bool) (v : Sector q N → ℂ)
    (Z : Sector q (N-2*t)) (T S : Sector q t) :
    (cut q (N-t) t (N-2*t) fermion Z * Matrix.of (splitLoss q N t fermion v)) T S =
    if h : ((Z.val ∪ T.val) ∪ S.val).card = N then
      v ⟨(Z.val ∪ T.val) ∪ S.val,h⟩ *
        (parity fermion Z.val T.val * parity fermion (Z.val ∪ T.val) S.val) *
        scale (N.choose t) * scale ((N-t).choose t)
    else 0 := by
  rw [Matrix.mul_apply]
  change (∑ Y, cut q (N-t) t (N-2*t) fermion Z T Y *
      (fun B => splitLoss q N t fermion v B S) Y) = _
  rw [cut_apply fermion (fun B : Sector q (N-t) => splitLoss q N t fermion v B S)]
  by_cases hc : ((Z.val ∪ T.val) ∪ S.val).card = N
  · rw [dite_eq_left (first_card hh Z T S hc), dite_eq_left hc]
    simp only [splitLoss, dite_eq_left hc, sign, parity, crossings]
    ring
  · rw [dite_eq_right hc]
    split
    · simp only [splitLoss, dite_eq_right hc, zero_mul]
    · rfl

theorem swap_groups_proof (hh : 2*t ≤ N) (fermion : Bool) (v : Sector q N → ℂ)
    (Z : Sector q (N-2*t)) (T S : Sector q t) :
    let M := cut q (N-t) t (N-2*t) fermion Z * Matrix.of (splitLoss q N t fermion v)
    M T S = (if fermion then (-1 : ℂ) ^ (t*t) else 1) * M S T := by
  dsimp only
  rw [triple_entry hh, triple_entry hh]
  have he : (Z.val ∪ S.val) ∪ T.val = (Z.val ∪ T.val) ∪ S.val := by
    rw [union_assoc, union_comm S.val T.val, ← union_assoc]
  by_cases hc : ((Z.val ∪ T.val) ∪ S.val).card = N
  · have hc' : ((Z.val ∪ S.val) ∪ T.val).card = N := by rw [he, hc]
    have hzt := (join_disjoint (by omega : N-2*t+t=N-t) Z T).mp (first_card hh Z T S hc)
    have hzs := (join_disjoint (by omega : N-2*t+t=N-t) Z S).mp (first_card hh Z S T hc')
    have hts : Disjoint T.val S.val := by
      have hd : Disjoint (Z.val ∪ T.val) S.val := by
        rw [← card_union_eq_card_add_card, hc, first_card hh Z T S hc, S.property]
        omega
      exact hd.mono_left subset_union_right
    have hB : (⟨(Z.val ∪ S.val) ∪ T.val,hc'⟩ : Sector q N) =
        ⟨(Z.val ∪ T.val) ∪ S.val,hc⟩ := Subtype.ext he
    rw [dite_eq_left hc, dite_eq_left hc', hB,
      swap_parity fermion _ _ _ hzt hzs hts, T.property, S.property]
    ring
  · have hc' : ((Z.val ∪ S.val) ∪ T.val).card ≠ N := by rwa [he]
    rw [dite_eq_right hc, dite_eq_right hc', mul_zero]

theorem further_split_proof (hh : 2*t ≤ N) (fermion : Bool) :
    Further (splitLoss q N t fermion) (cut q (N-t) t (N-2*t) fermion)
      (ratio q (N-t) t (N-2*t)) := by
  have hn : N-2*t + t = N-t := by omega
  have hp := cut_tp_proof (q := q) hn fermion
  refine ⟨hp, cut_uniform_proof hn fermion, ?_⟩
  intro x
  exact simulate_swap hp _ (c := if fermion then (-1 : ℂ) ^ (t*t) else 1)
    (by cases fermion <;> simp [← mul_pow]) (swap_groups_proof hh fermion x)

end ParticleLoss.SquareFree
