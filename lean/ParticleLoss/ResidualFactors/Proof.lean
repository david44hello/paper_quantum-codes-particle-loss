/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.ResidualFactors.Model
public import ParticleLoss.RowDistances.Statements
public import ParticleLoss.CycleColors.Statements
import Mathlib.Tactic

/-! # Enumerating the factors and filling the frame -/
@[expose] public section
noncomputable section

namespace ParticleLoss.ResidualFactors
open Finset ParticleLoss.Tripling ParticleLoss.ShiftParity ParticleLoss.RowPattern
open ParticleLoss.RowPositions
open ParticleLoss.RowDistances
open ParticleLoss.CycleColors
open scoped ParticleLoss.ShiftParity
variable {n : ℕ}

theorem odd_parity (i : Fin 3) (k : Batch n) :
    parity (pos (n := n) (oddStep i k)) = 1 :=
  Fin.ext ((pos_parity _).trans (step_bounds i k).2.2.2)

/-- Each label gives a fixed-point-free involution on its group. -/
theorem matching {n : ℕ} (i : Fin 3) (a : Label n) : Matching (mate i a) := by
  rcases a with _ | ⟨k,c⟩ | k
  · exact half_turn n
  · obtain ⟨hd,hb,he⟩ := (step_bounds i k).1
    exact CycleColors.matching _ hd hb he _ (odd_parity i k) c
  · apply vertical
    have he := parity_add (n := n) (-pos (oddStep i k)) (pos (oddStep i k))
    rw [neg_add_cancel,odd_parity] at he
    have eq : parity (0 : Position n) = 1+1 := by
      apply Fin.ext
      norm_num [parity,Fin.val_add]
    exact add_right_cancel (he.symm.trans eq)

/-- Each residual edge is in one of the indicated matchings. -/
theorem covers {n : ℕ} (i : Fin 3) (d : ℕ) (h : Remaining n i d) (x : Position n) :
    ∃ a : Label n, mate i a x = x + pos d := by
  rcases h with rfl | ⟨k,rfl⟩ | ⟨k,rfl⟩
  · exact ⟨.inl (),rfl⟩
  · obtain ⟨c,hc⟩ := (CycleColors.cover (evenStep k) (pos (oddStep i k)) x).1
    exact ⟨.inr (.inl (k,c)),hc⟩
  · by_cases hx : parity x = 0
    · obtain ⟨c,hc⟩ := (CycleColors.cover (evenStep k) (pos (oddStep i k)) x).2
      rw [partner,ite_eq_left hx] at hc
      exact ⟨.inr (.inl (k,c)),hc⟩
    · exact ⟨.inr (.inr k),by simp [mate,partner,hx]⟩

/-- Enumerate a matching by exactly half as many labels as points. -/
theorem enumerate {n : ℕ} (m : Position n → Position n) (h : Matching m) :
    ∃ e, Listed m e := by
  let A (x : Position n) : Edge n := {x,m x}
  let E := univ.image A
  have eq {B : Edge n} (hb : B ∈ E) {x} (hx : x ∈ B) : B = A x := by
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    rcases mem_insert.mp hx with rfl|hy
    · rfl
    · have hy' := mem_singleton.mp hy
      rw [hy']
      unfold A
      rw [h.1 y,pair_comm]
  have hp : (E : Set (Edge n)).PairwiseDisjoint id := by
    intro B hb C hc ne
    exact disjoint_left.mpr (fun _ hx hy => ne ((eq hb hx).trans (eq hc hy).symm))
  have all : E.biUnion id = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_biUnion.mpr ⟨A x,mem_image_of_mem _ (mem_univ _),mem_insert_self _ _⟩
  have size (B : Edge n) (hb : B ∈ E) : B.card = 2 := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hb
    exact card_pair (h.2 x).symm
  have total := congrArg Finset.card all
  rw [card_biUnion hp,card_univ] at total
  have he : Fintype.card (Place n) = Fintype.card ↥E := by
    change Fintype.card (Fin (6*n+4)) = _
    rw [Fintype.card_fin,Fintype.card_coe]
    have count : E.card * 2 = width n :=
      (sum_const_nat (s := E) (f := fun B => (id B).card) size).symm.trans
        (total.trans (Fintype.card_fin _))
    unfold width at count
    omega
  let e : Place n ≃ ↥E := Fintype.equivOfCardEq he
  refine ⟨fun k => (e k).val,fun k => (size _ (e k).property).le,?_⟩
  intro x
  let B : ↥E := ⟨A x,mem_image_of_mem _ (mem_univ x)⟩
  exact ⟨e.symm B,by simp [B,A]⟩

/-- The three-group frame exists at every required width. -/
theorem frame (n : ℕ) : FrameAt n := by
  have hc : Fintype.card (Factor n) = Fintype.card (Label n) := by
    simp only [Factor,Label,Batch,Fintype.card_fin,Fintype.card_sum,
      Fintype.card_prod,Fintype.card_unit]
    omega
  let f : Factor n ≃ Label n := Fintype.equivOfCardEq hc
  choose R hr using fun i (k : Factor n) => enumerate _ (matching i (f k))
  apply RowDistances.finish R (fun i k => (hr i k).1)
  · intro i k x
    obtain ⟨l,hl,_⟩ := (hr i k).2 x
    exact ⟨l,hl⟩
  · intro i d hd x
    obtain ⟨a,ha⟩ := covers i d hd x
    obtain ⟨k,rfl⟩ := f.surjective a
    obtain ⟨l,hx,hy⟩ := (hr i k).2 x
    rw [ha] at hy
    exact ⟨k,l,hx,hy⟩

end ParticleLoss.ResidualFactors
