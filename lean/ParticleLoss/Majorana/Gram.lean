/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Majorana.Syndrome
import Mathlib.Tactic

/-! # Orthogonality of all seventeen copies -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Majorana
open Finset Nested
open scoped ComplexConjugate

theorem sign_sq (i : Mode) (B : Occupation) : sign i B * conj (sign i B) = 1 := by
  simp [sign, ← mul_pow]

def localPhase (i : Mode) (b : Bool) (B : Occupation) : ℂ :=
  if b then (if i ∈ B then -Complex.I else Complex.I) else 1

theorem factor (i : Mode) (b : Bool) (B : Occupation) :
    phaseAt (some (i,b)) B = localPhase i b B * sign i B := by
  cases b <;> by_cases h : i ∈ B <;> simp [localPhase,phaseAt,h]

theorem pair_phase (i : Mode) (b d : Bool) (B : Occupation) :
    phaseAt (some (i,b)) B * conj (phaseAt (some (i,d)) B) =
      localPhase i b B * conj (localPhase i d B) := by
  rw [factor,factor,map_mul,mul_mul_mul_comm,sign_sq,mul_one]

theorem phases_add (e f : Fault) (h : site e = site f) (B : Occupation) :
    phaseAt e B * conj (phaseAt f B) + phaseAt e Bᶜ * conj (phaseAt f Bᶜ) =
      if e = f then 2 else 0 := by
  cases e with
  | none =>
    cases f
    · norm_num [phaseAt]
    · simp [site] at h
  | some p =>
    cases f with
    | none => simp [site] at h
    | some q =>
      obtain ⟨i,b⟩ := p
      obtain ⟨j,d⟩ := q
      have he : i = j := Option.some.inj h
      subst j
      rw [pair_phase,pair_phase]
      cases b <;> cases d <;> by_cases hx : i ∈ B <;>
        norm_num [localPhase,hx,Complex.I_mul_I]

def dot (u v : State) : ℂ := ∑ B, u B * conj (v B)

theorem distinct_images (k l : Fin 8) (e f : Fault) (h : ¬ (k = l ∧ site e = site f)) :
    dot (error e (basis k)) (error f (basis l)) = 0 := by
  apply sum_eq_zero
  intro B _
  by_cases he : error e (basis k) B = 0
  · rw [he,zero_mul]
  by_cases hf : error f (basis l) B = 0
  · rw [hf,map_zero,mul_zero]
  obtain ⟨b,hb⟩ := limited he
  obtain ⟨d,hd⟩ := limited hf
  obtain ⟨eq,ek,_⟩ := separate (hb.symm.trans hd)
  exact (h ⟨ek,eq⟩).elim

theorem same_site (k : Fin 8) (e f : Fault) (eq : site e = site f) :
    dot (error e (basis k)) (error f (basis k)) = if e = f then 1 else 0 := by
  let x := fun b => toggle (site e) (side k b)
  have ne : x false ≠ x true := fun h => Bool.false_ne_true (separate h).2.2
  have entry (b) : error e (basis k) (x b) * conj (error f (basis k) (x b)) =
      phaseAt e (side k b) * conj (phaseAt f (side k b)) * (scale 2 * scale 2) := by
    unfold x
    rw [value, eq, value, at_side,ite_eq_left rfl,map_mul,conj_scale]
    ring
  unfold dot
  rw [← sum_subset (subset_univ {x false,x true}),sum_pair ne,entry,entry,← add_mul]
  · rw [show side k true = (side k false)ᶜ from rfl,phases_add e f eq,scale_sq]
    split <;> norm_num
  intro B _ hb
  have h : error e (basis k) B = 0 := by
    by_contra hn
    obtain ⟨b,rfl⟩ := limited hn
    exact hb (by cases b <;> simp [x])
  rw [h,zero_mul]

theorem error_gram_proof (k l : Fin 8) (e f : Fault) :
    (∑ B, error e (basis k) B * conj (error f (basis l) B)) =
      if k = l ∧ e = f then 1 else 0 := by
  change dot (error e (basis k)) (error f (basis l)) = _
  by_cases h : k = l ∧ site e = site f
  · obtain ⟨rfl,eq⟩ := h
    simpa using same_site k e f eq
  · rw [distinct_images k l e f h,ite_eq_right]
    exact fun h' => h ⟨h'.1,congrArg site h'.2⟩

end ParticleLoss.Majorana
