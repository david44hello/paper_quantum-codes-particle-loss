/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.EvenPositions.Coverage
import Mathlib.Tactic

/-! # Stem sums fill the gap and only the listed steps remain -/
@[expose] public section
noncomputable section

namespace ParticleLoss.EvenPositions
open Finset ParticleLoss.EvenJoin ParticleLoss.EvenPattern
open ParticleLoss.ShiftParity (total)
variable {n : Shape}

def base (n : Shape) (i : Fin 3) :=
  if i = 0 then 14*n.k+6+stem n
  else if i = 1 then 18*n.k+8+2*stem n
  else 22*n.k+10+2*stem n

theorem sum_interval (R : Residual n) (i : Fin 3) (k : Double n) (a : ℕ) :
    total (vector (setup R) i k (pos a)) = pos (base n i + a) := by
  fin_cases i <;> norm_num [total,vector,setup,companion,base,← pos_add] <;> congr 1 <;> omega

theorem sum_special (a : Fin (stem n)) :
    total (special (n := n) a) = pos (18*n.k+8+stem n+a.val) := by
  have ha := a.isLt
  change pos (n := n) (4*n.k+2+a.val) + pos (4*n.k+1+stem n-a.val) +
    pos (10*n.k+5+a.val) = _
  rw [← pos_add,← pos_add]
  congr 1
  omega

/-- The consecutive stem sums and three consecutive intervals cover the residues. -/
theorem sums {n : Shape} (R : Residual n) (z : Position n) :
    (∃ a, total (special a) = z) ∨
    (∃ i k, ∃ x ∈ doubleEdge k, total (vector (setup R) i k x) = z) := by
  let t := z-pos (14*n.k+6+stem n)
  have eq : pos (14*n.k+6+stem n+t.val) = z := by rw [pos_add,val_pos]; exact add_sub_cancel _ _
  have hb : t.val < 12*n.k+6+stem n := by
    have ht : t.val < width n := t.isLt
    unfold width at ht
    unfold stem
    omega
  by_cases hs : 4*n.k+2 ≤ t.val ∧ t.val < 4*n.k+2+stem n
  · refine .inl ⟨⟨t.val-(4*n.k+2),by omega⟩,?_⟩
    rw [sum_special]
    refine Eq.trans (congrArg (pos (n := n)) ?_) eq
    change 18*n.k+8+stem n+(t.val-(4*n.k+2)) = _
    omega
  have he : ∃ i : Fin 3, ∃ a < 4*n.k+2, base n i + a = 14*n.k+6+stem n+t.val := by
    by_cases h1 : t.val < 4*n.k+2
    · exact ⟨0,t.val,h1,by simp [base]⟩
    by_cases h2 : t.val < 8*n.k+4+stem n
    · exact ⟨1,t.val-(4*n.k+2+stem n),by omega,by norm_num [base]; omega⟩
    · exact ⟨2,t.val-(8*n.k+4+stem n),by omega,by norm_num [base]; omega⟩
  obtain ⟨i,a,ha,hpos⟩ := he
  obtain ⟨k,hk⟩ := beginning (n := n) a ha
  exact .inr ⟨i,k,pos a,hk,by rw [sum_interval,hpos,eq]⟩

/-- The only remaining obligations concern factors and the repeated edges. -/
theorem sufficient {n : Shape} (R : Residual n) (hf : ∀ i f k, (R i f k).card ≤ 2)
    (hp : ∀ i f x, ∃ k, x ∈ R i f k)
    (he : ∀ i x y, x ≠ y → (∃ k, Takes (doubleEdge k) x y) ∨
      (∃ u k, Takes (oddEdge i u k) x y) ∨ (∃ f k, x ∈ R i f k ∧ y ∈ R i f k)) :
    FrameAt n := by
  exact build (setup R) ⟨fun _ _ => card_le_two,fun _ _ _ => card_le_two,hf,opposite,full,hp,
    sums R,he⟩

/-- The remaining non-diameter steps have the indicated sizes and parities. -/
theorem step_bounds {n : Shape} (i : Fin 3) (k : Batch n) :
    (0 < evenStep k ∧ evenStep k < diameter n ∧ evenStep k % 2 = 0) ∧
    (0 < oddStep i k ∧ oddStep i k < diameter n ∧ oddStep i k % 2 = 1) := by
  unfold evenStep diameter oddStep
  split_ifs <;> omega

/-- Up to swapping the endpoints, any edge has a positive distance up to the diameter. -/
theorem orient {n : Shape} (x y : Position n) (hne : x ≠ y) :
    ∃ d, 0 < d ∧ d ≤ diameter n ∧ (y = x + pos d ∨ x = y + pos d) := by
  let a := y-x
  have ha : a ≠ 0 := sub_ne_zero.mpr hne.symm
  have hp : 0 < a.val := Fin.pos_of_ne_zero ha
  have hl : a.val < 12*n.k+2*n.h+8 := a.isLt
  have he : y = x + pos a.val := by rw [val_pos]; exact (add_sub_cancel x y).symm
  unfold diameter
  by_cases h : a.val ≤ 6*n.k+n.h+4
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

theorem double_used {d : ℕ} (hd : 0 < d) (h : d = 2*n.k+1 ∨ (d % 2 = 0 ∧ d ≤ 4*n.k))
    (x : Position n) : ∃ k, Takes (doubleEdge k) x (x+pos d) := by
  rcases h with rfl | ⟨he,hle⟩
  · refine ⟨⟨2*n.k,by omega⟩,?_⟩
    simp only [doubleEdge, ↓reduceIte]
    exact translate_pair _ _ _ (by omega) x
  · let a := 2*n.k-d/2
    have ha : a < 2*n.k := by unfold a; omega
    refine ⟨⟨a,by omega⟩,?_⟩
    simp only [doubleEdge,ha.ne,↓reduceIte]
    exact translate_pair _ _ _ (by unfold a; omega) x

theorem odd_used (i : Fin 3) {d : ℕ} (he : d % 2 = 1)
    (hb : high n i-low n i-4*n.k ≤ d ∧ d ≤ high n i-low n i)
    (hne : (high n i-low n i-d)/2 ≠ omitted n i) (x : Position n) :
    ∃ u k, Takes (oddEdge i u k) x (x+pos d) := by
  have hp : (high n i-low n i) % 2 = 1 := by fin_cases i <;> norm_num [high,low] <;> omega
  let j := (high n i-low n i-d)/2
  obtain ⟨u,k,hk⟩ := index_of n i j (by unfold j; omega) hne
  refine ⟨u,k,?_⟩
  rw [oddEdge,hk]
  exact translate_pair _ _ _ (by unfold j; omega) x

/-- All non-residual distances come from translates of the explicit edges. -/
theorem used {n : Shape} (i : Fin 3) (d : ℕ) (hd : 0 < d) (hb : d ≤ diameter n)
    (hn : ¬ Remaining n i d) (x : Position n) :
    (∃ k, Takes (doubleEdge k) x (x+pos d)) ∨
      (∃ u k, Takes (oddEdge i u k) x (x+pos d)) := by
  have ht : d < 6*n.k+4 := by
    by_contra! h
    exact hn (.inl ⟨h,hb⟩)
  by_cases h : d = 2*n.k+1 ∨ (d % 2 = 0 ∧ d ≤ 4*n.k)
  · exact .inl (double_used hd h x)
  have he : d % 2 = 1 := by
    by_contra hz
    exact hn (.inr (.inl ⟨⟨(d-(4*n.k+2))/2,by omega⟩,by simp only [evenStep]; omega⟩))
  right
  by_cases hi : i = 0
  · have hl : 2*n.k+1 < d := by
      by_contra hz
      have hlt : d/2 < n.k := by omega
      exact hn (.inr (.inr ⟨⟨d/2,by omega⟩,by simp [oddStep,hi,hlt]; omega⟩))
    have hm : d ≠ 6*n.k+3 := by
      intro hd'
      exact hn (.inr (.inr ⟨⟨n.k,by omega⟩,by simp [oddStep,hd']; omega⟩))
    exact odd_used i he (by simp [low,high,hi]; omega) (by simp [low,high,omitted,hi]; omega) x
  · have hl : d < 4*n.k+3 := by
      by_contra hz
      exact hn (.inr (.inr ⟨⟨(d-(4*n.k+3))/2,by omega⟩,by simp [oddStep,hi]; omega⟩))
    apply odd_used i he _ _ x <;> fin_cases i <;> norm_num [low,high,omitted] at * <;> omega

/-- The explicit frame follows given only a resolution of the residual graph. -/
theorem finish {n : Shape} (R : Residual n) (hf : ∀ i f k, (R i f k).card ≤ 2)
    (hp : ∀ i f x, ∃ k, x ∈ R i f k)
    (he : ∀ i d, Remaining n i d → ∀ x, Matched R i x (x+pos d)) :
    FrameAt n := by
  apply EvenPositions.sufficient R hf hp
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

end ParticleLoss.EvenPositions
