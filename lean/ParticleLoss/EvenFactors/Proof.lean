/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.EvenFactors.Colors
import Mathlib.Tactic

/-! # The two early batches and the steps through the diameter -/
@[expose] public section
noncomputable section

namespace ParticleLoss.EvenFactors
open Finset ParticleLoss.EvenJoin ParticleLoss.EvenPattern ParticleLoss.EvenPositions
variable {n : Shape}

theorem odd_parity (i : Fin 3) (k : Batch n) :
    parity (pos (n := n) (oddStep i k)) = 1 :=
  Fin.ext ((pos_parity _).trans (step_bounds (n := n) i k).2.2.2)

theorem extra_parity (n : Shape) (j : ℕ) :
    parity (pos (n := n) (extra n j+1)) = 1 :=
  Fin.ext ((pos_parity _).trans (by unfold extra; omega))

theorem negative (u : Position n) (hu : parity u = 1) :
    Matching (partner (-u)) := by
  apply vertical
  have he := parity_add (-u) u
  rw [neg_add_cancel,hu] at he
  have eq : parity (0 : Position n) = 1+1 := by
    apply Fin.ext
    norm_num [parity,Fin.val_add]
  exact add_right_cancel (he.symm.trans eq)

/-- Each label gives a fixed-point-free involution on its group. -/
theorem matching {n : Shape} (i : Fin 3) (a : Label n) : Matching (mate i a) := by
  rcases a with ⟨k,c⟩|k|⟨k,c⟩|k|k
  · obtain ⟨hd,hb,he⟩ := (step_bounds (n := n) i k).1
    exact matched_color _ hd hb he _ (odd_parity (n := n) i k) c
  · exact negative _ (odd_parity (n := n) i k)
  · have hk : k.val < (n.h+1)/2 := k.isLt
    exact matched_color (extra n k.val) (by unfold extra; omega)
      (by unfold diameter extra; omega) (by unfold extra; omega)
      _ (extra_parity n k.val) c
  · exact negative _ (extra_parity n _)
  · exact half_turn n

theorem at_diameter (n : Shape) (x : Position n) :
    partner (pos (diameter n)) x = x+pos (diameter n) := by
  have hu : pos (n := n) (diameter n) + pos (diameter n) = 0 := by
    rw [← pos_add,show diameter n + diameter n = width n by unfold diameter width; omega]
    exact Fin.ext (by simp [pos])
  unfold partner
  split
  · rfl
  · rw [sub_eq_iff_eq_add,add_assoc,hu,add_zero]

/-- Matchings for the high steps include every edge up to the diameter. -/
theorem high_steps {n : Shape} (i : Fin 3) (d : ℕ)
    (hd : 6*n.k+4 ≤ d) (hu : d ≤ diameter n) (x : Position n) :
    ∃ a : Label n, mate i a x = x + pos d := by
  let j := (d-(6*n.k+4))/2
  have bounds : 6*n.k+4+2*j ≤ d ∧ d ≤ 6*n.k+4+2*j+1 := by unfold j; omega
  have lim : d ≤ 6*n.k+n.h+4 := hu
  by_cases h : d = extra n j
  · by_cases ht : d = diameter n
    · have last : 0 < 1-n.h%2 := by unfold extra at h; unfold diameter at ht; omega
      exact ⟨.inr (.inr (.inr (.inr ⟨0,last⟩))),by rw [ht]; rfl⟩
    have hj : j < (n.h+1)/2 := by unfold extra at h; unfold diameter at ht; omega
    obtain ⟨c,hc⟩ := (cover (extra n j) (pos (extra n j+1)) x).1
    exact ⟨.inr (.inr (.inl (⟨j,hj⟩,c))),by rw [h]; exact hc⟩
  have eq : d = extra n j+1 := by unfold extra at h ⊢; omega
  have hj : j < (n.h+1)/2 := by unfold extra at eq; omega
  obtain ⟨c,hc⟩ := (cover (extra n j) (pos (extra n j+1)) x).2
  by_cases ht : d = diameter n
  · have hh := at_diameter n x
    rw [← ht,eq] at hh
    exact ⟨.inr (.inr (.inl (⟨j,hj⟩,c))),by rw [eq]; exact hc.trans hh⟩
  by_cases hx : parity x = 0
  · rw [partner,ite_eq_left hx] at hc
    exact ⟨.inr (.inr (.inl (⟨j,hj⟩,c))),by rw [eq]; exact hc⟩
  · have hneg : j < n.h/2 := by unfold extra at eq; unfold diameter at ht; omega
    exact ⟨.inr (.inr (.inr (.inl ⟨j,hneg⟩))),by rw [eq]; simp [mate,partner,hx]⟩

/-- Each residual edge is in one of the indicated matchings. -/
theorem covers {n : Shape} (i : Fin 3) (d : ℕ) (h : Remaining n i d) (x : Position n) :
    ∃ a : Label n, mate i a x = x + pos d := by
  rcases h with ⟨hd,hu⟩|⟨k,rfl⟩|⟨k,rfl⟩
  · exact high_steps i _ hd hu x
  · obtain ⟨c,hc⟩ := (cover (evenStep k) (pos (oddStep i k)) x).1
    exact ⟨.inl (k,c),hc⟩
  · by_cases hx : parity x = 0
    · obtain ⟨c,hc⟩ := (cover (evenStep k) (pos (oddStep i k)) x).2
      rw [partner,ite_eq_left hx] at hc
      exact ⟨.inl (k,c),hc⟩
    · exact ⟨.inr (.inl k),by simp [mate,partner,hx]⟩

/-- Enumerate a matching by exactly half as many labels as points. -/
theorem enumerate {n : Shape} (m : Position n → Position n) (h : Matching m) :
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
    change Fintype.card (Fin (6*n.k+n.h+4)) = _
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
theorem frame (n : Shape) : FrameAt n := by
  have hc : Fintype.card (Factor n) = Fintype.card (Label n) := by
    change Fintype.card (Fin (4*n.k+2*n.h+5)) =
      Fintype.card ((Fin (n.k+1) × Fin 3) ⊕ Fin (n.k+1) ⊕
        (Fin ((n.h+1)/2) × Fin 3) ⊕ Fin (n.h/2) ⊕ Fin (1-n.h%2))
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    omega
  let f : Factor n ≃ Label n := Fintype.equivOfCardEq hc
  choose R hr using fun i (k : Factor n) => enumerate _ (matching i (f k))
  apply EvenPositions.finish R (fun i k => (hr i k).1)
  · intro i k x
    obtain ⟨l,hl,_⟩ := (hr i k).2 x
    exact ⟨l,hl⟩
  · intro i d hd x
    obtain ⟨a,ha⟩ := covers i d hd x
    obtain ⟨k,rfl⟩ := f.surjective a
    obtain ⟨l,hx,hy⟩ := (hr i k).2 x
    rw [ha] at hy
    exact ⟨k,l,hx,hy⟩

end ParticleLoss.EvenFactors
