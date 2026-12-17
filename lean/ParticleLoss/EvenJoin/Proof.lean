/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.EvenJoin.Rows
import Mathlib.Tactic

/-! # Global counts and the retained embedded resolution -/
@[expose] public section
noncomputable section

namespace ParticleLoss.EvenJoin
open Finset ParticleLoss.Relabel ParticleLoss.Subsystem ParticleLoss.SlotCount
open ParticleLoss.StemGlue

variable {n : Shape} {t : ℕ}

theorem cover (D : Copy n t) (H : Pattern n) {b q : ℕ} (hi : Once D b q)
    (he : Covers H external b q) :
    Covers (combine D H) (fun _ => True) b q := by
  intro A ha _
  by_cases h : Inside (piece n) A
  · obtain ⟨i,hs⟩ := h
    rw [← placed] at hs
    obtain ⟨B,_,rfl⟩ := subset_map_iff.mp hs
    rw [card_map] at ha
    obtain ⟨⟨k,C⟩,hb,hc,hs⟩ := (hi B ha).exists
    exact ⟨row i k,C.map (place i),.inl ⟨i,k,C,hb,rfl,rfl⟩,
      (card_map _).trans hc,map_subset_map.mpr hs⟩
  · obtain ⟨k,B,hb,hc,hs⟩ := he A ha h
    exact ⟨.inr k,B,.inr ⟨k,hb,rfl⟩,hc,hs⟩

/-- Coverage on each copy and across the groups supplies global coverage. -/
theorem covers {n : Shape} {t : ℕ} (D : Copy n t) (H : Pattern n)
    (h : Ready D) (hh : CoversAll H active external) :
    CoversAll (combine D H) (fun _ => univ) (fun _ => True) := by
  refine ⟨?_,fun _ _ _ => subset_univ _,fun a x _ => partition D H h hh a x,
    cover D H h.1.quads hh.quads,cover D H h.1.pairs hh.pairs⟩
  rintro a B (⟨i,k,C,hb,_,rfl⟩|⟨k,hb,_⟩)
  · rw [card_map]
    exact h.1.size k C hb
  · exact hh.size k B hb

theorem ground_card (n : Shape) : Fintype.card (Ground n) = 3*width n+stem n := by
  simp [Ground,Position,add_comm]

theorem piece_card (i : Fin 3) :
    (piece n i).card = width n + stem n := by
  rw [piece,card_disjSum,card_map,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin,add_comm]

theorem row_count (n : Shape) :
    6*Fintype.card (Partial n) + (stem n+1)*(stem n+2) =
      (width n+stem n+1)*(width n+stem n+2) := by
  change 6*Fintype.card (Fin (4*n.k+2*n.h+5) × Fin (6*n.k+n.h+4)) + _ = _
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  unfold stem width
  ring

theorem budget (n : Shape) (t : ℕ) (ht : 6*(t+1) = (stem n+1)*(stem n+2)) :
    Fintype.card (Slot (fun _ : Fin t ⊕ Index n => (univ : Finset (Ground n)))) ≤
      Nat.card {_p : Target (Ground n) // True} := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial)),
    SlotCount.count,Fintype.card_sigma]
  simp only [Fintype.card_coe,card_univ,sum_const,smul_eq_mul,ground_card]
  apply le_of_eq
  let z := 3*width n+2*n.h
  have hz : 3*width n+stem n = z+2 := by unfold z stem; omega
  have hc : Fintype.card (Fin t ⊕ Index n) =
      t + (3*((4*n.k+2*n.h+5)*(6*n.k+n.h+4)) + width n * width n) := by
    change Fintype.card (Fin t ⊕ (Fin 3 × (Fin (4*n.k+2*n.h+5) × Fin (6*n.k+n.h+4)) ⊕
      Fin (width n) × Fin (width n))) = _
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,
      Fintype.card_prod]
    simp only [Fintype.card_fin]
  have hn : 6*Fintype.card (Fin t ⊕ Index n) = (z+1)*(z+6) := by
    rw [hc,mul_add]
    have h : 6*t+6 = (stem n+1)*(stem n+2) := by omega
    refine Nat.add_right_cancel (show 6*t + 6*(3*((4*n.k+2*n.h+5)*(6*n.k+n.h+4)) +
      width n*width n) + 6 = (z+1)*(z+6) + 6 from ?_)
    rw [add_right_comm, h]
    unfold z width stem
    ring
  rw [hz]
  change _ = FrameCount.weight (z+2)
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6)
  rw [FrameCount.polynomial,← mul_assoc,hn]
  ring

/-- The frame and exact number of shared rows force all global incidences. -/
theorem resolves {n : Shape} {t : ℕ} (D : Copy n t) (H : Pattern n)
    (ht : 6*(t+1) = (stem n+1)*(stem n+2))
    (h : Ready D) (hh : CoversAll H active external) :
    Resolves (combine D H) ∧ Within D (combine D H) := by
  have hc := covers D H h hh
  obtain ⟨hq,hp⟩ := SlotCount.incidence _ _ _ hc (budget n t ht)
  let f : (Fin t ⊕ Partial n) ↪ Fin t ⊕ Index n :=
    ⟨row 0,by rintro (a|a) (b|b) <;> simp [row]⟩
  exact ⟨⟨hc.size,partition D H h hh,fun A ha => (hq A ha).2 trivial,
    fun A ha => (hp A ha).2 trivial⟩,place 0,f,fun k C hb => .inl ⟨0,k,C,hb,rfl,rfl⟩⟩

/-- Given the frame, the larger resolution contains the entire previous one. -/
theorem grow {n : Shape} (hf : FrameAt n) (ha : Extension (stem n) (width n + stem n)) :
    Extension (width n + stem n) (3*width n + stem n) := by
  obtain ⟨H,hh⟩ := hf
  have hs : 2 ≤ stem n := by unfold stem; omega
  have hc : width n + stem n = Fintype.card (Position n) + stem n := by
    change _ = Fintype.card (Fin (width n)) + _
    rw [Fintype.card_fin]
  obtain ⟨t,ht,D,hd⟩ := Subsystem.prepare ha hs hc (row_count n)
  obtain ⟨hw,hi⟩ := resolves D H ht hd hh
  apply of_within D _ hd.1 hw hi _ (ground_card n)
  rw [Fintype.card_sum,Fintype.card_fin,add_comm,hc]

end ParticleLoss.EvenJoin
