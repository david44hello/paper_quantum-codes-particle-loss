/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module
public import ParticleLoss.TwoMode.Balance
import Mathlib.Tactic

/-! # Signed reversal of the centered projector -/
@[expose] public section
noncomputable section
namespace ParticleLoss.TwoMode
open Finset
open scoped ComplexConjugate
variable {N K n : ℕ} {C : Encoder K} {G : Gram}

theorem pair_scale_left (n : ℕ) (x y : Word) (a : ℂ) :
    pair n (fun i => a * x i) y = a * pair n x y := by
  simp only [pair, mul_sum]
  apply sum_congr rfl
  intros
  ring

/-- Keeping one copy of the centered kernel on the right makes the
recurrence cancel it when we split the next pairing. -/
theorem centered_gram (orth : Orthonormal N C) (a b : ℕ) (ha : a ≤ N) (hb : b ≤ N) :
    pair N (centered N C a) (centered N C b) =
      (1 - (K:ℂ)/(N+1)) * projector C a b - (K:ℂ)/(N+1) * centered N C a b := by
  have proj : pair N (projector C a) (projector C b) = projector C a b := by
    change pair N (kernel C a) (kernel C b) = _
    rw [kernel_row]
    simp [orth.2, projector]
  have symm : conj (projector C b a) = projector C a b := kernel_conj C b a
  have row (i : ℕ) : centered N C i =
      fun j => projector C i j - (K:ℂ)/(N+1) * delta N i j :=
    funext (centered_eq N C i)
  rw [row a, row b, pair_sub, proj, pair_scale_right, pair_scale_left, pair_scale_left,
    pair_scale_right, pair_delta _ hb, delta_pair _ ha, pair_delta _ hb, symm]
  simp only [map_div₀, map_add, map_natCast, map_one]
  ring

def window (f : Word) (a : ℕ) : Word := fun i => f (a+i)

theorem slice_window (f : Word) (a : ℕ) : slice true (window f a) = window f (a+1) := by
  funext i
  change f (a+(i+1)) = f (a+1+i)
  rw [show a+(i+1) = a+1+i by omega]

theorem window_split (n : ℕ) (f : Word) (a b : ℕ) :
    pair (n+1) (window f a) (window f b) =
      pair n (window f a) (window f b) + pair n (window f (a+1)) (window f (b+1)) := by
  rw [pair_split, slice_window, slice_window]
  rfl

/-- A square array constant along each antidiagonal is described by
a single sequence. Use its top row followed by its right column. -/
theorem window_of_shift (A : ℕ → Word)
    (shift : ∀ a < N, ∀ i < N, A (a+1) i = A a (i+1)) :
    ∃ f : Word, ∀ a ≤ N, ∀ i ≤ N, window f a i = A a i := by
  refine ⟨fun s => A (s-N) (min s N), ?_⟩
  intro a ha
  induction a with
  | zero =>
    intro i hi
    simp [window, Nat.sub_eq_zero_of_le hi, min_eq_left hi]
  | succ a ih =>
    intro i hi
    rcases hi.eq_or_lt with eq | lt
    · subst i
      simp [window]
    · rw [shift a (by omega) i lt, ← ih (by omega) (i+1) (by omega)]
      unfold window
      rw [show a+1+i = a+(i+1) by omega]

private theorem sign_sq (i : ℕ) : (-1 : ℂ)^i * (-1)^i = 1 := by
  rw [← mul_pow]
  simp

theorem reversed_gram (A : ℕ → Word) (f : Word)
    (rev : ∀ a ≤ N, ∀ i ≤ N, window f a i = (-1)^i * A a (N-i))
    (a b : ℕ) (ha : a ≤ N) (hb : b ≤ N) :
    pair N (window f a) (window f b) = pair N (A a) (A b) := by
  unfold pair
  conv_rhs => rw [← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have le : i ≤ N := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [rev a ha i le, rev b hb i le, map_mul, map_pow, map_neg, map_one,
    show N+1-1-i = N-i by omega, show weight N (N-i) = weight N i by
      simp [weight, Nat.choose_symm le]]
  linear_combination weight N i * A a (N-i) * conj (A b (N-i)) * sign_sq i

theorem hankel_gram (hN : 3 ≤ N) (eq : 2*K = N)
    (orth : Orthonormal N C) (h : Flat N C G) :
    ∃ f : Word, ∀ a ≤ N, ∀ b ≤ N,
      pair N (window f a) (window f b) = pair N (centered N C a) (centered N C b) := by
  let A : ℕ → Word := fun a i => (-1)^i * centered N C a (N-i)
  have shift : ∀ a < N, ∀ i < N, A (a+1) i = A a (i+1) := by
    intro a ha i hi
    have recu := centered_recurrence hN eq orth h a ha (N-(i+1)) (by omega)
    rw [show N-(i+1)+1 = N-i by omega] at recu
    unfold A
    rw [pow_succ]
    linear_combination (-1:ℂ)^i * recu
  obtain ⟨f, hf⟩ := window_of_shift A shift
  exact ⟨f, fun a ha b hb => reversed_gram (centered N C) f hf a b ha hb⟩

/-- The common positive numerator is kept real to compare Gram determinants. -/
def diagNorm (p : ℕ) (r : ℝ) (a : ℕ) : ℝ := r / (p.choose a : ℝ)

def UniformWindows (p : ℕ) (r : ℝ) (f : Word) : Prop :=
  ∀ a ≤ p, ∀ b ≤ p, pair (p+2) (window f a) (window f b) =
    if a = b then (diagNorm p r a : ℂ) else 0

theorem perfect_windows (hN : 3 ≤ n+2) (eq : 2*K = n+2)
    (orth : Orthonormal (n+2) C) (h : Flat (n+2) C G) :
    ∃ r : ℝ, 0 < r ∧ ∃ f : Word, UniformWindows (n+1) r f := by
  obtain ⟨f,hf⟩ := hankel_gram hN eq orth h
  refine ⟨(1 - (K:ℝ)/((↑(n+2:ℕ):ℝ)+1))/2, ?_, f, ?_⟩
  · have lt : (K:ℝ) < (↑(n+2:ℕ):ℝ)+1 := by exact_mod_cast (show K < n+2+1 by omega)
    exact div_pos (sub_pos.mpr ((div_lt_one (by positivity)).mpr lt)) (by norm_num)
  intro a ha b hb
  have recu := centered_recurrence hN eq orth h a (by omega) b (by omega)
  have unif := uniform_survivor eq h (balance hN eq orth h) a b ha hb
  rw [window_split (n+2), hf a (by omega) b (by omega),
    hf (a+1) (by omega) (b+1) (by omega), centered_gram orth a b (by omega) (by omega),
    centered_gram orth (a+1) (b+1) (by omega) (by omega), sub_add_sub_comm, ← mul_add,
    ← mul_add, recu, ← survivor_eq, unif, mul_zero, sub_zero]
  by_cases e : a = b
  · subst b
    simp only [delta, ↓reduceIte, diagNorm, weight, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  · simp [delta, e]

end ParticleLoss.TwoMode
