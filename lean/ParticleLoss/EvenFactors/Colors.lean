/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.EvenFactors.Model
public import ParticleLoss.EvenPositions.Statements
import Mathlib.Tactic

/-! # Three colors from a cyclic direction and an odd matching -/
@[expose] public section
noncomputable section

namespace ParticleLoss.EvenFactors
open Finset ParticleLoss.EvenJoin ParticleLoss.EvenPattern ParticleLoss.EvenPositions
variable {n : Shape}

theorem pos_ne {d : ℕ} (hd : 0 < d) (hb : d < width n) : pos (n := n) d ≠ 0 := by
  intro eq
  have e : d % width n = 0 := congrArg Fin.val eq
  rw [Nat.mod_eq_of_lt hb] at e
  omega

/-- Translation by a half turn is a perfect matching. -/
theorem half_turn (n : Shape) :
    Matching (fun x : Position n => x + pos (diameter n)) := by
  constructor
  · intro x
    have he : diameter n + diameter n = width n := by unfold width diameter; omega
    have hz : pos (n := n) (width n) = 0 := Fin.ext (by simp [pos])
    change x + pos (diameter n) + pos (diameter n) = x
    rw [add_assoc,← pos_add,he,hz,add_zero]
  · intro x h
    exact pos_ne (n := n) (d := diameter n) (by unfold diameter; omega)
      (by unfold diameter width; omega) (add_left_cancel (h.trans (add_zero x).symm))

theorem parity_sub (x y : Position n) : parity (x-y) = parity x - parity y := by
  rw [eq_sub_iff_add_eq,← parity_add,sub_add_cancel]

theorem flip {u : Position n} (hu : parity u = 1) (x : Position n) :
    parity (partner u x) ≠ parity x := by
  unfold partner
  split
  · rw [parity_add,hu]
    exact (show ∀ z : Fin 2, z+1 ≠ z by decide) _
  · rw [parity_sub,hu]
    exact (show ∀ z : Fin 2, z-1 ≠ z by decide) _

theorem flip_zero {u : Position n} (hu : parity u = 1) (x : Position n) :
    parity (partner u x) = 0 ↔ parity x ≠ 0 :=
  (show ∀ a b : Fin 2, a ≠ b → (a = 0 ↔ b ≠ 0) by decide) _ _ (flip hu x)

/-- Any odd translation gives one matching from even to odd vertices. -/
theorem vertical {n : Shape} (u : Position n) (hu : parity u = 1) :
    Matching (partner u) := by
  constructor
  · intro x
    rw [partner]
    simp only [flip_zero hu]
    by_cases hx : parity x = 0 <;> simp [partner,hx]
  · intro x h
    exact flip hu x (congrArg parity h)

theorem same_bottom {u : Position n} (hu : parity u = 1) (x : Position n) :
    bottom u (partner u x) = bottom u x := by
  rw [bottom]
  simp only [flip_zero hu]
  by_cases hx : parity x = 0 <;> simp [bottom,partner,hx]

theorem even_parity {d : ℕ} (he : d % 2 = 0) :
    parity (pos (n := n) d) = 0 := Fin.ext ((pos_parity _).trans he)

theorem forward {d : ℕ} (he : d % 2 = 0) (u x : Position n) :
    bottom u (x+pos d) = bottom u x + pos d := by
  unfold bottom
  rw [parity_add,even_parity he,add_zero]
  split <;> abel

theorem backward {d : ℕ} (he : d % 2 = 0) (u x : Position n) :
    bottom u (x-pos d) = bottom u x - pos d := by
  rw [eq_sub_iff_add_eq,← forward he,sub_add_cancel]

/-- Two consecutive forward steps have different colors. -/
theorem proper {n : Shape} (d : ℕ) (hd : 0 < d) (hb : d < diameter n) (x : Position n) :
    color d x ≠ color d (x+pos d) := by
  have hl : d+d < width n := by unfold diameter at hb; unfold width; omega
  have hv : (pos (n := n) d).val = d := Nat.mod_eq_of_lt (by omega)
  have ha : (x+pos d).val = if width n ≤ x.val+d then x.val+d-width n else x.val+d := by
    rw [Fin.val_add_eq_ite,hv]
  have hx : x.val < width n := x.isLt
  have hq : (x.val+d)/d = x.val/d + 1 := Nat.add_div_right _ hd
  have value (z : Position n) :
      (color d z).val = if z.val+d < width n then z.val/d % 2 else 2 := by
    unfold color
    split <;> rfl
  intro h
  have eq := congrArg Fin.val h
  rw [value,value,ha] at eq
  split_ifs at eq <;> omega

theorem different (d : ℕ) (hd : 0 < d) (hb : d < diameter n) (he : d % 2 = 0)
    (u x : Position n) : shade d u x ≠ shade d u (x+pos d) := by
  unfold shade
  rw [forward he]
  exact proper d hd hb _

theorem parallel (d : ℕ) (he : d % 2 = 0) (u : Position n) (hu : parity u = 1)
    (x : Position n) :
    shade d u (partner u x) = shade d u x ∧
    shade d u (partner u x - pos d) = shade d u (x-pos d) := by
  simp only [shade,backward he,same_bottom hu,and_self]

/-- Each color class of an even distance paired with an odd translation
is a perfect matching. -/
theorem matched_color {n : Shape} (d : ℕ) (hd : 0 < d) (hb : d < diameter n) (he : d % 2 = 0)
    (u : Position n) (hu : parity u = 1) (c : Fin 3) : Matching (move d u c) := by
  have hp := vertical u hu
  have ne : pos (n := n) d ≠ 0 :=
    pos_ne hd (by unfold diameter at hb; unfold width; omega)
  constructor
  · intro x
    by_cases hx : shade d u x = c
    · have hn : shade d u (x+pos d) ≠ c := by rw [← hx]; exact (different d hd hb he u x).symm
      have step : move d u c x = x+pos d := by simp [move,hx]
      rw [step]
      simp [move,hn,hx]
    by_cases hy : shade d u (x-pos d) = c
    · have step : move d u c x = x-pos d := by simp [move,hx,hy]
      rw [step]
      simp [move,hy]
    obtain ⟨h1,h2⟩ := parallel d he u hu x
    have step : move d u c x = partner u x := by simp [move,hx,hy]
    rw [step]
    simp [move,h1,h2,hx,hy,hp.1 x]
  · intro x
    unfold move
    split_ifs
    · exact fun h => ne (add_left_cancel (h.trans (add_zero x).symm))
    · exact fun h => ne (sub_eq_self.mp h)
    · exact hp.2 x

/-- The three matchings include every forward edge and every vertical edge. -/
theorem cover {n : Shape} (d : ℕ) (u : Position n) (x : Position n) :
    (∃ c, move d u c x = x+pos d) ∧ (∃ c, move d u c x = partner u x) := by
  refine ⟨⟨shade d u x,by simp [move]⟩,?_⟩
  have miss : ∀ a b : Fin 3, ∃ c : Fin 3, a ≠ c ∧ b ≠ c := by decide
  obtain ⟨c,h1,h2⟩ := miss (shade d u x) (shade d u (x-pos d))
  exact ⟨c,by simp [move,h1,h2]⟩

end ParticleLoss.EvenFactors
