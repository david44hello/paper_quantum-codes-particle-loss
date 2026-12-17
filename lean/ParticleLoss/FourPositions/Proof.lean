/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FourPositions.Coverage
import Mathlib.Tactic

/-! # The four special sums and the residual graph -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FourPositions
open Finset ParticleLoss.FourJoin ParticleLoss.FourPattern
open ParticleLoss.ShiftParity (total)
variable {n : ℕ}

theorem sum_first (n : ℕ) :
    total (special (n := n) 0) = pos (14*n+4) := by
  change pos (n := n) (5*n+2) + pos (9*n+5) + pos (12*n+7) = _
  rw [← pos_add,← pos_add,show 5*n+2+(9*n+5)+(12*n+7) = 14*n+4+width n by unfold width; omega,
    pos_cycle]

theorem sum_second (n : ℕ) :
    total (special (n := n) 1) = pos (14*n+5) := by
  change pos (n := n) (9*n+5) + pos (12*n+7) + pos (5*n+3) = _
  rw [← pos_add,← pos_add,show 9*n+5+(12*n+7)+(5*n+3) = 14*n+5+width n by unfold width; omega,
    pos_cycle]

theorem sum_third (n : ℕ) :
    total (special (n := n) 2) = pos (14*n+6) := by
  change pos (n := n) (12*n+8) + pos (7*n+4) + pos (7*n+4) = _
  rw [← pos_add,← pos_add,show 12*n+8+(7*n+4)+(7*n+4) = 14*n+6+width n by unfold width; omega,
    pos_cycle]

theorem sum_fourth (n : ℕ) :
    total (special (n := n) 3) = pos (14*n+7) := by
  change pos (n := n) (6*n+3) + pos (4*n+2) + pos (4*n+2) = _
  rw [← pos_add,← pos_add,show 6*n+3+(4*n+2)+(4*n+2) = 14*n+7 by omega]

def base (n : ℕ) (i : Fin 3) := if i = 0 then 14*n+8 else if i = 1 then 18*n+10 else 22*n+12

theorem sum_interval (R : Residual n) (i : Fin 3) (k : Double n) (a : ℕ) :
    total (vector (setup R) i k (pos a)) = pos (base n i + a) := by
  fin_cases i <;> norm_num [total,vector,setup,companion,base,← pos_add] <;> congr 1 <;> omega

/-- The four special sums and three consecutive intervals cover the residues. -/
theorem sums {n : ℕ} (R : Residual n) (z : Position n) :
    (∃ a, total (special a) = z) ∨
    (∃ i k, ∃ x ∈ doubleEdge k, total (vector (setup R) i k x) = z) := by
  let t := z-pos (14*n+4)
  have eq : pos (14*n+4+t.val) = z := by rw [pos_add,val_pos]; exact add_sub_cancel _ _
  by_cases ht : t.val = 0
  · exact .inl ⟨0,by rw [sum_first,← eq,ht,Nat.add_zero]⟩
  by_cases hu : t.val = 1
  · exact .inl ⟨1,by rw [sum_second,← eq,hu]⟩
  by_cases hv : t.val = 2
  · exact .inl ⟨2,by rw [sum_third,← eq,hv]⟩
  by_cases hw : t.val = 3
  · exact .inl ⟨3,by rw [sum_fourth,← eq,hw]⟩
  have hb : t.val < 12*n+10 := t.isLt
  have he : ∃ i : Fin 3, ∃ a < 4*n+2, base n i + a = 14*n+4+t.val := by
    by_cases h1 : t.val < 4*n+6
    · exact ⟨0,t.val-4,by omega,by norm_num [base]; omega⟩
    by_cases h2 : t.val < 8*n+8
    · exact ⟨1,t.val-(4*n+6),by omega,by norm_num [base]; omega⟩
    · exact ⟨2,t.val-(8*n+8),by omega,by norm_num [base]; omega⟩
  obtain ⟨i,a,ha,hpos⟩ := he
  obtain ⟨k,hk⟩ := beginning (n := n) a ha
  exact .inr ⟨i,k,pos a,hk,by rw [sum_interval,hpos,eq]⟩

/-- The only remaining obligations concern factors and the repeated edges. -/
theorem sufficient {n : ℕ} (R : Residual n) (hf : ∀ i f k, (R i f k).card ≤ 2)
    (hp : ∀ i f x, ∃ k, x ∈ R i f k)
    (he : ∀ i x y, x ≠ y → (∃ k, Takes (doubleEdge k) x y) ∨
      (∃ u k, Takes (oddEdge i u k) x y) ∨ (∃ f k, x ∈ R i f k ∧ y ∈ R i f k)) :
    FrameAt n := by
  exact build (setup R) ⟨fun _ _ => card_le_two,fun _ _ _ => card_le_two,hf,opposite,full,hp,
    sums R,he⟩

/-- The remaining non-diameter steps have the indicated sizes and parities. -/
theorem step_bounds {n : ℕ} (i : Fin 3) (k : Batch n) :
    (0 < evenStep k ∧ evenStep k < diameter n ∧ evenStep k % 2 = 0) ∧
    (0 < oddStep i k ∧ oddStep i k < diameter n ∧ oddStep i k % 2 = 1) := by
  unfold evenStep diameter oddStep
  split_ifs <;> omega

/-- Up to swapping the endpoints, any edge has a positive distance up to the diameter. -/
theorem orient {n : ℕ} (x y : Position n) (hne : x ≠ y) :
    ∃ d, 0 < d ∧ d ≤ diameter n ∧ (y = x + pos d ∨ x = y + pos d) := by
  let a := y-x
  have ha : a ≠ 0 := sub_ne_zero.mpr hne.symm
  have hp : 0 < a.val := Fin.pos_of_ne_zero ha
  have hl : a.val < 12*n+10 := a.isLt
  have he : y = x + pos a.val := by rw [val_pos]; exact (add_sub_cancel x y).symm
  unfold diameter
  by_cases h : a.val ≤ 6*n+5
  · exact ⟨a.val,hp,h,.inl he⟩
  · refine ⟨width n - a.val,by unfold width; omega,by unfold width; omega,.inr ?_⟩
    rw [he,add_assoc,← pos_add,Nat.add_sub_of_le a.isLt.le]
    have hz : pos (n := n) (width n) = 0 := Fin.ext (by simp [pos])
    rw [hz,add_zero]

theorem translate_pair (a b d : ℕ) (he : a+d = b) (x : Position n) :
    Takes {pos a,pos b} x (x+pos d) := by
  subst b
  refine ⟨x-pos a,mem_image.mpr ⟨pos a,by simp,add_sub_cancel _ _⟩,
    mem_image.mpr ⟨pos (a+d),by simp,?_⟩⟩
  rw [pos_add]
  abel

theorem symmetric {A : Edge n} {x y : Position n} (h : Takes A x y) : Takes A y x := by
  obtain ⟨z,hx,hy⟩ := h
  exact ⟨z,hy,hx⟩

theorem double_used {d : ℕ} (hd : 0 < d) (h : d = 2*n+1 ∨ (d % 2 = 0 ∧ d ≤ 4*n))
    (x : Position n) : ∃ k, Takes (doubleEdge k) x (x+pos d) := by
  rcases h with rfl | ⟨he,hle⟩
  · refine ⟨⟨2*n,by omega⟩,?_⟩
    simp only [doubleEdge, ↓reduceIte]
    exact translate_pair _ _ _ (by omega) x
  · let a := 2*n-d/2
    have ha : a < 2*n := by unfold a; omega
    refine ⟨⟨a,by omega⟩,?_⟩
    simp only [doubleEdge,ha.ne,↓reduceIte]
    exact translate_pair _ _ _ (by unfold a; omega) x

theorem odd_used (i : Fin 3) {d : ℕ} (he : d % 2 = 1)
    (hb : high n i-low n i-4*n ≤ d ∧ d ≤ high n i-low n i)
    (hne : d ≠ high n i-low n i-2*n) (x : Position n) :
    ∃ u k, Takes (oddEdge i u k) x (x+pos d) := by
  have hp : (high n i-low n i) % 2 = 1 := by fin_cases i <;> norm_num [high,low] <;> omega
  let j := (high n i-low n i-d)/2
  obtain ⟨u,k,hk⟩ := index_of (n := n) j (by unfold j; omega) (by unfold j; omega)
  refine ⟨u,k,?_⟩
  rw [oddEdge,hk]
  exact translate_pair _ _ _ (by unfold j; omega) x

/-- All non-residual distances come from translates of the explicit edges. -/
theorem used {n : ℕ} (i : Fin 3) (d : ℕ) (hd : 0 < d) (hb : d ≤ diameter n)
    (hn : ¬ Remaining n i d) (x : Position n) :
    (∃ k, Takes (doubleEdge k) x (x+pos d)) ∨
      (∃ u k, Takes (oddEdge i u k) x (x+pos d)) := by
  have hl : d < 6*n+5 := lt_of_le_of_ne hb (fun e => hn (.inl e))
  have ht : d < 6*n+4 := lt_of_le_of_ne (by omega) (fun e => hn (.inr (.inl e)))
  by_cases h : d = 2*n+1 ∨ (d % 2 = 0 ∧ d ≤ 4*n)
  · exact .inl (double_used hd h x)
  have he : d % 2 = 1 := by
    by_contra hz
    exact hn (.inr (.inr (.inl ⟨⟨(d-(4*n+2))/2,by omega⟩,by simp only [evenStep]; omega⟩)))
  right
  by_cases hi : i = 0
  · have hl : 2*n+1 < d := by
      by_contra hz
      have hlt : d/2 < n := by omega
      exact hn (.inr (.inr (.inr ⟨⟨d/2,by omega⟩,by simp [oddStep,hi,hlt.ne]; omega⟩)))
    have hm : d ≠ 4*n+3 := fun e =>
      hn (.inr (.inr (.inr ⟨⟨n,by omega⟩,by simp [oddStep,hi,e]⟩)))
    exact odd_used i he (by simp [low,high,hi]; omega) (by simp [low,high,hi]; omega) x
  · have hl : d < 4*n+3 := by
      by_contra hz
      exact hn (.inr (.inr (.inr ⟨⟨(d-(4*n+3))/2,by omega⟩,by simp [oddStep,hi]; omega⟩)))
    apply odd_used i he _ _ x <;> fin_cases i <;> norm_num [low,high] at * <;> omega

/-- The explicit frame follows given only a resolution of the residual graph. -/
theorem finish {n : ℕ} (R : Residual n) (hf : ∀ i f k, (R i f k).card ≤ 2)
    (hp : ∀ i f x, ∃ k, x ∈ R i f k)
    (he : ∀ i d, Remaining n i d → ∀ x, Matched R i x (x+pos d)) :
    FrameAt n := by
  apply FourPositions.sufficient R hf hp
  intro i x y hne
  obtain ⟨d,hd,hb,h⟩ := orient x y hne
  by_cases hr : Remaining n i d
  · right; right
    rcases h with rfl | rfl
    · exact he i d hr x
    · obtain ⟨f,k,hx,hy⟩ := he i d hr y
      exact ⟨f,k,hy,hx⟩
  rcases h with rfl | rfl
  · rcases used i d hd hb hr x with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · rcases used i d hd hb hr y with ⟨k,hk⟩ | ⟨u,k,hk⟩
    · exact .inl ⟨k,symmetric hk⟩
    · exact .inr (.inl ⟨u,k,symmetric hk⟩)

end ParticleLoss.FourPositions
