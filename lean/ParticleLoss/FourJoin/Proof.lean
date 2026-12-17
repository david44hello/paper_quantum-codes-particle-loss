/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FourJoin.Rows
import Mathlib.Tactic

/-! # Counting all targets after assembly -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FourJoin
open Finset ParticleLoss.Relabel ParticleLoss.Alignment ParticleLoss.SlotCount
open ParticleLoss.StemGlue
variable {n : ℕ}

theorem cover (D : Copy n) (H : Pattern n) {b t : ℕ} (hi : Once D b t)
    (he : Covers H external b t) :
    Covers (combine D H) (fun _ => True) b t := by
  intro A ha _
  by_cases h : Inside (piece (Position n)) A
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
theorem covers {n : ℕ} (D : Copy n) (H : Pattern n)
    (h : Prepared D) (hh : CoversAll H active external) :
    CoversAll (combine D H) (fun _ => univ) (fun _ => True) := by
  refine ⟨?_,fun _ _ _ => subset_univ _,fun a x _ => partition D H h hh a x,
    cover D H h.1.quads hh.quads,cover D H h.1.pairs hh.pairs⟩
  rintro a B (⟨i,k,C,hb,_,rfl⟩|⟨k,hb,_⟩)
  · rw [card_map]
    exact h.1.size k C hb
  · exact hh.size k B hb

theorem ground_card (n : ℕ) : Fintype.card (Ground n) = 3*width n+4 := by
  simp [Ground,Position,add_comm]

theorem piece_card (i : Fin 3) :
    (piece (Position n) i).card = width n + 4 := by
  rw [piece,card_disjSum,card_map,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin,add_comm]

theorem budget (n : ℕ) :
    Fintype.card (Slot (fun _ : Fin 4 ⊕ Index n => (univ : Finset (Ground n)))) ≤
      Nat.card {p : Target (Ground n) // True} := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial)),
    SlotCount.count,Fintype.card_sigma]
  simp only [Fintype.card_coe,card_univ,sum_const,smul_eq_mul,ground_card]
  apply le_of_eq
  change Fintype.card (Fin 4 ⊕ Index n) * (3*width n+4) = FrameCount.weight (3*width n+2+2)
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6)
  rw [FrameCount.polynomial]
  have he : Fintype.card (Fin 4 ⊕ Index n) =
      4 + (3*((4*n+7)*(6*n+5)) + width n * width n) := by
    change Fintype.card (Fin 4 ⊕ (Fin 3 × (Fin (4*n+7) × Fin (6*n+5)) ⊕
      Fin (width n) × Fin (width n))) = _
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,
      Fintype.card_prod]
    simp only [Fintype.card_fin]
  rw [he]
  unfold width
  ring

/-- Counting all positions of the complete table forces unique incidences. -/
theorem resolves {n : ℕ} (D : Copy n) (H : Pattern n)
    (h : Prepared D) (hh : CoversAll H active external) :
    Resolves (combine D H) ∧ Aligned (combine D H) := by
  have hc := covers D H h hh
  obtain ⟨hq,hp⟩ := SlotCount.incidence _ _ _ hc (budget n)
  refine ⟨⟨hc.size,partition D H h hh,fun A ha => (hq A ha).2 trivial,
    fun A ha => (hp A ha).2 trivial⟩,?_⟩
  let f : (Fin 4 ⊕ Partial n) ↪ Fin 4 ⊕ Index n :=
    ⟨row 0,by rintro (a|a) (b|b) <;> simp [row]⟩
  have hal : Aligned D := ⟨firstFour _,firstFour _,by simp [firstFour],by simp [firstFour],h.2⟩
  exact Alignment.embed (place 0) f D _ hal (fun k C hb => .inl ⟨0,k,C,hb,rfl,rfl⟩)

/-- The step with a four-point stem, given the specified frame. -/
theorem extend_seed {n : ℕ} (hf : FrameAt n) (ha : Seed (12*n+14)) :
    Seed (36*n+34) := by
  obtain ⟨H,hh⟩ := hf
  have hv : 12*n+14 = Fintype.card (Position n)+4 := by
    change 12*n+14 = Fintype.card (Fin (width n))+4
    rw [Fintype.card_fin,width]
  have hr : 6*(Fintype.card (Partial n)+5) = (12*n+14+1)*(12*n+14+2) := by
    change 6*(Fintype.card (Fin (4*n+7) × Fin (6*n+5))+5) = _
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    ring
  obtain ⟨D,hd⟩ := Alignment.prepare ha hv hr
  obtain ⟨ha,hs⟩ := resolves D H hd hh
  exact seed_of _ ha hs (by rw [ground_card,width]; omega)

end ParticleLoss.FourJoin
