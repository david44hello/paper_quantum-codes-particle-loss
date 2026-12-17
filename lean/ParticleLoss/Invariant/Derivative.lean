/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Invariant.Phases
public import ParticleLoss.Families.Recovery
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Invariant
open Finset Boson Center Equality
open scoped ComplexConjugate
variable {q N K : ℕ} {G : Type} [AddCommGroup G]

theorem peel (hN : 1 ≤ N) (B : Occ q N) :
    ∃ i : Fin q, ∃ Y : Occ q (N-1), Y.toMultiset + {i} = B.toMultiset := by
  obtain ⟨i,hi⟩ := Multiset.card_pos_iff_exists_mem.mp
    (show 0 < B.toMultiset.card by rw [Sym.card_coe]; exact hN)
  exact ⟨i,Sym.mk (B.toMultiset.erase i) (by
    rw [Multiset.card_erase_of_mem hi,Sym.card_coe,Nat.pred_eq_sub_one]),
    Multiset.add_singleton_eq_iff.mpr ⟨hi,rfl⟩⟩

variable {i j : Fin q} {Y Z : Occ q (N-1)} {B : Occ q N}

theorem weight_ne (hb : Y.toMultiset + {i} = B.toMultiset) :
    (Real.sqrt (B.toMultiset.count i : ℝ) : ℂ) ≠ 0 := by
  have hi : i ∈ B.toMultiset := by rw [← hb]; simp
  have hp := Multiset.count_pos.mpr hi
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast hp)).ne'

theorem charge_parent (e : Fin q ≃ G) (hb : Y.toMultiset + {i} = B.toMultiset) :
    charge e B = charge e Y + e i := by
  simp only [charge,← hb,Multiset.map_add,Multiset.map_singleton,
    Multiset.sum_add,Multiset.sum_singleton]

theorem move_parent (e : Fin q ≃ G) (a : G) (hb : Y.toMultiset + {i} = B.toMultiset) :
    (shift e a Y).toMultiset + {move e a i} = (shift e a B).toMultiset := by
  simp only [shift,Sym.coe_map,← hb,Multiset.map_add,Multiset.map_singleton]

theorem partial_entry (f : Form q N) (hb : Y.toMultiset + {i} = B.toMultiset) :
    deriv f i Y = (Real.sqrt (B.toMultiset.count i : ℝ) : ℂ) * f B :=
  annihilate_entry f i Y B hb

theorem deriv_inj (hN : 1 ≤ N) : Function.Injective (deriv (q := q) (N := N)) := by
  intro f g he
  funext B
  obtain ⟨i,Y,hb⟩ := peel hN B
  have eq := congrFun (congrFun he i) Y
  rw [partial_entry f hb,partial_entry g hb] at eq
  exact mul_left_cancel₀ (weight_ne hb) eq

theorem derivative_proof (h : Geometry G N) (e : Fin q ≃ G) (f : Form q N) :
    Fixed e f ↔ Intertwines e N (deriv f) := by
  have hN : 1 ≤ N := by have := geometry_size h; omega
  have entry (a : G) (Y : Occ q (N-1)) (i : Fin q) (B : Occ q N)
      (hb : Y.toMultiset + {i} = B.toMultiset) :
      deriv f (move e a i) (shift e a Y) =
        (Real.sqrt (B.toMultiset.count i : ℝ) : ℂ) * f (shift e a B) := by
    rw [partial_entry f (move_parent e a hb)]
    simp only [shift,Sym.coe_map,Multiset.count_map_eq_count' _ _ (move_inj e a)]
  rw [fixed_iff_proof,table_test h]
  constructor
  · rintro ⟨ht,hp⟩
    constructor
    · intro a i Y
      let B := Boson.join (Nat.sub_add_cancel hN) Y (mode i)
      have hb : Y.toMultiset + {i} = B.toMultiset := rfl
      rw [entry a Y i B hb,partial_entry f hb,ht]
    · intro i Y hne
      let B := Boson.join (Nat.sub_add_cancel hN) Y (mode i)
      have hb : Y.toMultiset + {i} = B.toMultiset := rfl
      have nz : charge e B ≠ 0 := by
        rw [charge_parent e hb]
        exact fun hzero => hne (eq_neg_of_add_eq_zero_left hzero)
      rw [partial_entry f hb,hp B nz,mul_zero]
  · rintro ⟨ht,hp⟩
    constructor
    · intro a B
      obtain ⟨i,Y,hb⟩ := peel hN B
      have eq := ht a i Y
      rw [entry a Y i B hb,partial_entry f hb] at eq
      exact mul_left_cancel₀ (weight_ne hb) eq
    · intro B hn
      obtain ⟨i,Y,hb⟩ := peel hN B
      have nz : charge e Y ≠ -(e i) := fun eq => hn (by
        rw [charge_parent e hb,eq,neg_add_cancel])
      have zero := hp i Y nz
      rw [partial_entry f hb] at zero
      exact (mul_eq_zero.mp zero).resolve_left (weight_ne hb)

/-- The scalar obtained by dividing a derivative entry by its nonzero
weight agrees for every way of removing one label from a fixed parent. -/
theorem inverse_value (h : Geometry G N) (e : Fin q ≃ G) (U : Table q N)
    (hu : Intertwines e N U) (B : Occ q N) :
    ∃ c : ℂ, ∀ j (Z : Occ q (N-1)), Z.toMultiset + {j} = B.toMultiset →
      U j Z = (Real.sqrt (B.toMultiset.count j : ℝ) : ℂ) * c := by
  obtain ⟨ht,hp⟩ := (table_test h e U).mp hu
  by_cases hz : charge e B = 0
  · obtain ⟨i,Y,hy⟩ := peel (by have := geometry_size h; omega) B
    refine ⟨U i Y / (Real.sqrt (B.toMultiset.count i : ℝ) : ℂ),?_⟩
    intro j Z hs
    have hi : i ∈ B.toMultiset := by rw [← hy]; simp
    have hj : j ∈ B.toMultiset := by rw [← hs]; simp
    have moveY := congrArg (shift e (e j)) (same_row h e B hz i j Y Z hy hs)
    rw [shift_add,shift_add,add_neg_cancel,shift_zero,← sub_eq_add_neg] at moveY
    have eq := ht (e j - e i) i Y
    rw [move_diff,moveY] at eq
    rw [← common_count h e B hz i j hi hj, mul_div_cancel₀ _ (weight_ne hy)]
    exact eq
  · refine ⟨0,fun j Z hs => ?_⟩
    rw [mul_zero]
    exact hp j Z (fun eq => hz (by rw [charge_parent e hs,eq,neg_add_cancel]))

/-- Differentiation identifies the invariant space with the full space
of equivariant maps, including the repeated-occupation cases. -/
theorem inverse_derivative_proof (h : Geometry G N) (e : Fin q ≃ G) (U : Table q N)
    (hu : Intertwines e N U) :
    ∃! f : Form q N, Fixed e f ∧ deriv f = U := by
  have hN : 1 ≤ N := by have := geometry_size h; omega
  choose f hf using inverse_value h e U hu
  have eq : deriv f = U := by
    funext i Y
    let B := Boson.join (Nat.sub_add_cancel hN) Y (mode i)
    have hb : Y.toMultiset + {i} = B.toMultiset := rfl
    rw [partial_entry f hb, hf B i Y hb]
  exact ⟨f,⟨(derivative_proof h e f).mpr (eq.symm ▸ hu),eq⟩,
    fun g hg => deriv_inj hN (hg.2.trans eq.symm)⟩

end ParticleLoss.Invariant
