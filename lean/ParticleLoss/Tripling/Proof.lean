/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Tripling.Model
public import ParticleLoss.StemGlue.Statements
import Mathlib.Tactic

/-! # Filling the three groups and extracting the orders -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Tripling
open Finset ParticleLoss.Relabel ParticleLoss.StemGlue ParticleLoss.FourDesigns
open ParticleLoss.SortedDesign ParticleLoss.Families
variable {X : Type} [Fintype X] {n : ℕ}

theorem belongs (i j : Group) (x : X) :
    Sum.inr (j,x) ∈ piece X i ↔ i = j := by
  rw [piece,inr_mem_disjSum,mem_map]
  refine ⟨?_,?_⟩
  · rintro ⟨a,_,ha⟩
    exact (Prod.mk.inj (show (i,a) = (j,x) from ha)).1
  · rintro rfl
    exact ⟨x,mem_univ _,rfl⟩

/-- The pieces intersect exactly in the two common points. -/
theorem shared (X : Type) [Fintype X] : Shared (stem X) (piece X) := by
  refine ⟨by simp [stem],?_,?_⟩
  · intro i x hx
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    exact inl_mem_disjSum.mpr (mem_univ _)
  · rintro (a | ⟨i,x⟩) hx
    · exact (hx (mem_map.mpr ⟨a,mem_univ _,rfl⟩)).elim
    · exact ⟨i,(belongs _ _ _).mpr rfl,fun j hj => (belongs j i x).mp hj⟩

/-- Partial rows are indexed by a residual factor and the shift of its edges. -/
theorem row_count (n : ℕ) :
    6*(Fintype.card (Partial n)+2) = (width n+3)*(width n+4) := by
  simp only [Partial,Fintype.card_prod,Fintype.card_fin,width]
  ring

/-- For each completed frame the smaller input gives the augmented system. -/
theorem resolve {n : ℕ} (hf : FrameAt n) (ha : Aug (12*n+10)) :
    ∃ A : Table (Point (Position n)) (Option (Rows Group (Partial n) (FullRow n))),
      Resolves A := by
  obtain ⟨H,hH⟩ := hf
  have hx (i : Group) : (piece (Position n) i).card = width n + 2 := by
    rw [piece,card_disjSum,card_map,card_univ,card_univ,Fintype.card_fin,
      Fintype.card_fin,add_comm]
  exact StemGlue.assemble (shared _) hx (row_count n) ha hH

/-- The three-group step also supplies the entire doubling series. -/
theorem tripling {n : ℕ} (hf : FrameAt n) (ha : Aug (12*n+10)) :
    Series (36*n+26) := by
  obtain ⟨A,hA⟩ := resolve hf ha
  have hc : Fintype.card (Point (Position n)) = 36*n+26 := by
    change Fintype.card (Fin 2 ⊕ (Fin 3 × Fin (12*n+8))) = _
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    omega
  exact Relabel.series A hA hc (by omega) ⟨18*n+13,by omega⟩

/-- With all these frames, the only remaining augmented orders are
10 modulo 12, or 2 and 14 modulo 36 above two. -/
theorem reduce (hf : ∀ n, FrameAt n)
    (ha : ∀ v : ℕ, 2 < v → v % 12 = 10 ∨ v % 36 = 2 ∨ v % 36 = 14 → Aug v) :
    AugmentedInput := by
  intro v hv hres
  by_cases h : v % 36 = 26
  · let n := v / 36
    have eq : v = 36*n+26 := by unfold n; omega
    have hs : Aug (12*n+10) := ha _ (by omega) (.inl (by omega))
    rw [eq]
    change Aug (36*n+26)
    simpa only [pow_zero,mul_one] using (tripling (hf n) hs 0).1
  · exact ha v hv (by omega)

end ParticleLoss.Tripling
