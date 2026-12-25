/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module
public import ParticleLoss.TwoMode.Creation
import Mathlib.Tactic

/-! # The Gram blocks for the two creation operators -/
@[expose] public section
noncomputable section
namespace ParticleLoss.TwoMode
open Finset
open scoped ComplexConjugate

variable {p : ℕ} {r : ℝ} {f : Word}

def vectorX (p : ℕ) (f : Word) (a : ℕ) := createX (p+3) (window f a)
def vectorY (f : Word) (a : ℕ) := createY (window f a)

def normX (p : ℕ) (r : ℝ) (a : ℕ) : ℝ :=
  ((p:ℝ)+4) * diagNorm p r a + diagNorm p r (a+1)
def normY (p : ℕ) (r : ℝ) (a : ℕ) : ℝ :=
  diagNorm p r a + ((p:ℝ)+4) * diagNorm p r (a+1)
def crossXY (p : ℕ) (r : ℝ) (a : ℕ) : ℝ :=
  ((p:ℝ)+3) * diagNorm p r (a+1)

theorem gramXX (h : UniformWindows p r f) (a b : ℕ) (ha : a < p) (hb : b < p) :
    form (p+3) (vectorX p f a) (vectorX p f b) =
      if a = b then (normX p r a : ℂ) else 0 := by
  unfold vectorX
  rw [form_xx (p+2), window_split (p+2), h a ha.le b hb.le,
    h (a+1) ha (b+1) hb]
  by_cases e : a = b
  · subst b
    simp [normX]
    ring
  · simp [e]

theorem gramYY (h : UniformWindows p r f) (a b : ℕ) (ha : a < p) (hb : b < p) :
    form (p+3) (vectorY f a) (vectorY f b) =
      if a = b then (normY p r a : ℂ) else 0 := by
  unfold vectorY
  rw [form_yy (p+2), slice_window, slice_window, window_split (p+2),
    h a ha.le b hb.le, h (a+1) ha (b+1) hb]
  by_cases e : a = b
  · subst b
    simp [normY]
    ring
  · simp [e]

theorem gramXY (h : UniformWindows p r f) (a b : ℕ) (ha : a < p) (hb : b < p) :
    form (p+3) (vectorX p f a) (vectorY f b) =
      if a+1 = b then (crossXY p r a : ℂ) else 0 := by
  unfold vectorX vectorY
  rw [form_xy (p+2), slice_window, h (a+1) ha b hb.le]
  by_cases e : a+1 = b
  · simp only [e, ↓reduceIte, crossXY]
    push_cast
    ring
  · simp [e]

theorem gramYX (h : UniformWindows p r f) (a b : ℕ) (ha : a < p) (hb : b < p) :
    form (p+3) (vectorY f b) (vectorX p f a) =
      if a+1 = b then (crossXY p r a : ℂ) else 0 := by
  rw [← form_conj, gramXY h a b ha hb]
  split <;> simp

theorem diagNorm_pos (hr : 0 < r) {a : ℕ} (ha : a ≤ p) : 0 < diagNorm p r a :=
  div_pos hr (by exact_mod_cast Nat.choose_pos ha)

theorem normX_pos (hr : 0 < r) {a : ℕ} (ha : a < p) : 0 < normX p r a :=
  add_pos (mul_pos (by positivity) (diagNorm_pos hr ha.le)) (diagNorm_pos hr ha)

theorem normY_pos (hr : 0 < r) {a : ℕ} (ha : a < p) : 0 < normY p r a :=
  add_pos (diagNorm_pos hr ha.le) (mul_pos (by positivity) (diagNorm_pos hr ha))

theorem diagNorm_ratio {a : ℕ} (ha : a < p) (r : ℝ) :
    diagNorm p r a * ((a:ℝ)+1) = diagNorm p r (a+1) * ((p:ℝ)-a) := by
  have ratio : (p.choose (a+1):ℝ) * ((a:ℝ)+1) = (p.choose a:ℝ) * ((p:ℝ)-a) := by
    rw [← Nat.cast_sub ha.le]
    exact_mod_cast Nat.choose_succ_right_eq p a
  have h0 : 0 < (p.choose a:ℝ) := by exact_mod_cast Nat.choose_pos ha.le
  have h1 : 0 < (p.choose (a+1):ℝ) := by exact_mod_cast Nat.choose_pos ha
  unfold diagNorm
  field_simp
  linear_combination r * ratio

theorem diagNorm_convex (hr : 0 < r) {a : ℕ} (ha : a+1 < p) :
    diagNorm p r (a+1)^2 ≤ diagNorm p r a * diagNorm p r (a+2) := by
  have first := diagNorm_ratio (show a < p by omega) r
  have second := diagNorm_ratio ha r
  have pos1 := diagNorm_pos hr ha.le
  have pos2 := diagNorm_pos hr ha
  have cmp : diagNorm p r (a+1) * ((a:ℝ)+1) ≤ diagNorm p r (a+2) * ((p:ℝ)-a) := by
    rw [Nat.cast_add, Nat.cast_one] at second
    linarith only [second, pos1, pos2]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < a+1 by positivity)
  calc
    _ = diagNorm p r (a+1) * (diagNorm p r (a+1) * ((a:ℝ)+1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left cmp pos1.le
    _ = _ := by linear_combination -diagNorm p r (a+2) * first

/-- All nontrivial blocks consist of X_a and Y_(a+1). -/
theorem gram_det (hr : 0 < r) {a : ℕ} (ha : a+1 < p) :
    crossXY p r a ^ 2 < normX p r a * normY p r (a+1) := by
  have p0 := diagNorm_pos hr (show a ≤ p by omega)
  have p1 := diagNorm_pos hr ha.le
  have p2 := diagNorm_pos hr ha
  have x : ((p:ℝ)+3) * diagNorm p r a < normX p r a := by
    unfold normX
    linarith only [p0,p1]
  have y : ((p:ℝ)+3) * diagNorm p r (a+2) < normY p r (a+1) := by
    unfold normY
    linarith only [p1,p2]
  unfold crossXY
  rw [mul_pow]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (diagNorm_convex hr ha) (sq_nonneg ((p:ℝ)+3))
    _ = (((p:ℝ)+3) * diagNorm p r a) * (((p:ℝ)+3) * diagNorm p r (a+2)) := by ring
    _ < _ := mul_lt_mul x y.le (by positivity) (normX_pos hr (by omega)).le

end ParticleLoss.TwoMode
