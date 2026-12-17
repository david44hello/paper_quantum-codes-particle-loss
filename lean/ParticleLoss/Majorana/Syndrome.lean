/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Majorana.Support
import Mathlib.Tactic

/-! # Disjoint single-error supports and their phases -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Majorana
open Finset Nested
open scoped ComplexConjugate

def site : Fault → Option Mode := Option.map Prod.fst

def toggle : Option Mode → Occupation → Occupation
  | none, B => B
  | some i, B => if i ∈ B then B.erase i else insert i B

theorem toggle_twice (s : Option Mode) (B : Occupation) : toggle s (toggle s B) = B := by
  cases s with
  | none => rfl
  | some i =>
    by_cases h : i ∈ B
    · simp [toggle,h,insert_erase h]
    · simp [toggle,h]

/-- The parity and three check bits recover the position of a flip. -/
def bitAt (B : Occupation) (j : ℕ) : ℕ :=
  (B.filter fun i => i.val / 2^j % 2 = 1).card % 2

def syndrome (B : Occupation) : Option Mode :=
  if B.card % 2 = 0 then none else
    some ⟨(bitAt B 0 + 2 * bitAt B 1 + 4 * bitAt B 2) % 8,Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 1200000 in
theorem identify : ∀ s k b, syndrome (toggle s (side k b)) = s := by
  decide +kernel

theorem separate {s t : Option Mode} {k l : Fin 8} {b d : Bool}
    (eq : toggle s (side k b) = toggle t (side l d)) : s = t ∧ k = l ∧ b = d := by
  have he : s = t := by rw [← identify s k b,eq,identify]
  subst t
  have h := congrArg (toggle s) eq
  rw [toggle_twice,toggle_twice] at h
  exact ⟨rfl,sides_unique k l b d h⟩

def phaseAt : Fault → Occupation → ℂ
  | none, _ => 1
  | some (i,false), B => sign i B
  | some (i,true), B => Complex.I * (if i ∈ B then -sign i B else sign i B)

theorem sign_toggle (i : Mode) (B : Occupation) : sign i (toggle (some i) B) = sign i B := by
  have he : (toggle (some i) B).filter (fun j => j < i) = B.filter fun j => j < i := by
    ext j
    by_cases eq : j = i
    · simp [eq]
    · by_cases h : i ∈ B <;> simp [toggle,h,eq]
  rw [sign,sign,he]

theorem value (e : Fault) (v : State) (B : Occupation) :
    error e v (toggle (site e) B) = phaseAt e B * v B := by
  cases e with
  | none => simp [error,phaseAt,site,toggle]
  | some p =>
    obtain ⟨i,b⟩ := p
    change error (some (i,b)) v (toggle (some i) B) = _
    have sg := sign_toggle i B
    cases b <;> by_cases h : i ∈ B <;>
      simp [toggle,h,error,phaseAt,lower,raise] at sg ⊢ <;>
      simp only [sg,true_or] <;> ring

theorem limited {e : Fault} {k : Fin 8} {B : Occupation}
    (h : error e (basis k) B ≠ 0) : ∃ b, B = toggle (site e) (side k b) := by
  have hx : basis k (toggle (site e) B) ≠ 0 := by
    intro hz
    have he := value e (basis k) (toggle (site e) B)
    rw [toggle_twice,hz,mul_zero] at he
    exact h he
  unfold basis at hx
  split at hx
  · rename_i ha
    have eq : ∃ b, toggle (site e) B = side k b := by
      rcases ha with ha|ha
      · exact ⟨false,ha⟩
      · exact ⟨true,ha⟩
    obtain ⟨b,hb⟩ := eq
    exact ⟨b,by rw [← hb,toggle_twice]⟩
  · contradiction

end ParticleLoss.Majorana
