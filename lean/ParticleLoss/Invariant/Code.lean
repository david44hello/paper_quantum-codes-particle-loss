/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Invariant.Gram
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Invariant
open Finset Boson Center Equality
open scoped ComplexConjugate
variable {q N K : ℕ} {G : Type} [AddCommGroup G]

theorem realize_pattern (h : Geometry G N) (e : Fin q ≃ G) (u : Rows e N → ℂ) :
    ∃ f : Form q N, Fixed e f ∧ Pattern e N u (deriv f) := by
  let U : Table q N := fun j Y =>
    let p := (coord h e).symm Y
    if p.2 = j then u p.1 else 0
  have pattern : Pattern e N u U := by
    intro Z i j
    change U j ((coord h e) (Z,i)) = _
    simp [U]
  obtain ⟨f,hf,eq⟩ := (inverse_derivative_proof h e U (pattern_table h e pattern)).exists
  exact ⟨f,hf, by rw [eq]; exact pattern⟩

theorem unique_pattern (h : Geometry G N) (e : Fin q ≃ G) {u : Rows e N → ℂ}
    {f g : Form q N} (hf : Pattern e N u (deriv f)) (hg : Pattern e N u (deriv g)) :
    f = g := by
  apply deriv_inj (by have := geometry_size h; omega)
  funext j Y
  obtain ⟨⟨Z,i⟩,rfl⟩ := (coord h e).surjective Y
  exact (hf Z i j).trans (hg Z i j).symm

theorem encode_partial (hn : 1 ≤ N) (W : Fin K → Form q N) (x : Fin K → ℂ)
    (i : Fin q) (Y : Occ q (N-1)) :
    deriv (encode W x) i Y = ∑ k, x k * deriv (W k) i Y := by
  let B := Boson.join (Nat.sub_add_cancel hn) Y (mode i)
  have hb : Y.toMultiset + {i} = B.toMultiset := rfl
  simp only [partial_entry _ hb, encode, mul_sum]
  apply sum_congr rfl
  intros
  ring

def deltaRow {e : Fin q ≃ G} (b : Fin K ≃ Rows e N) (c : ℂ) (k : Fin K) (Z : Rows e N) : ℂ :=
  if b.symm Z = k then c else 0

variable {e : Fin q ≃ G} {b : Fin K ≃ Rows e N}
variable {W : Fin K → Form q N} {c : ℂ}

theorem span_pattern (h : Geometry G N)
    (hw : ∀ k, Pattern e N (deltaRow b c k) (deriv (W k))) (x : Fin K → ℂ) :
    Pattern e N (fun Z => x (b.symm Z) * c) (deriv (encode W x)) := by
  intro Z i j
  rw [encode_partial (by have := geometry_size h; omega)]
  unfold Pattern at hw
  by_cases eq : i = j
  · simp [hw,deltaRow,eq,mul_ite]
  · simp [hw,eq]

theorem full_span (h : Geometry G N) (hc : c ≠ 0)
    (hw : ∀ k, Pattern e N (deltaRow b c k) (deriv (W k))) (f : Form q N) :
    Fixed e f ↔ ∃ x, encode W x = f := by
  constructor
  · intro hf
    obtain ⟨u,hu⟩ := ((tables_proof h e _).mp ((derivative_proof h e _).mp hf)).exists
    let x := fun k => u (b k) / c
    have hx : (fun Z => x (b.symm Z) * c) = u := by
      funext Z
      simp [x,hc]
    have step := span_pattern h hw x
    rw [hx] at step
    exact ⟨x,unique_pattern h e step hu⟩
  · rintro ⟨x,rfl⟩
    exact (derivative_proof h e _).mpr (pattern_table h e (span_pattern h hw x))

theorem row_code (h : Geometry G N)
    (hw : ∀ k, Pattern e N (deltaRow b ((Real.sqrt (N:ℝ) : ℂ) * scale q) k) (deriv (W k))) :
    ∃ r : Fin K × Occ q 1 ≃ Occ q (N-1), Families.Labelled W r := by
  let em : Fin q ≃ Occ q 1 := Equiv.ofBijective mode (mode_bijective q)
  let r := (Equiv.prodCongr b em.symm).trans (coord h e)
  refine ⟨r, ?_⟩
  intro k Y T
  obtain ⟨i,rfl⟩ := em.surjective T
  obtain ⟨⟨Z,j⟩,rfl⟩ := (coord h e).surjective Y
  have hr : r (k, em i) = (coord h e) (b k,i) := by simp [r]
  classical
  rw [hr]
  simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  have hn : 0 < N := by have := geometry_size h; omega
  have nz : (Real.sqrt (N:ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  apply mul_left_cancel₀ nz
  change deriv (W k) i (label e N (Z,j)) = _
  rw [hw k Z j i,deltaRow]
  have eq : b.symm Z = k ↔ Z = b k := b.symm_apply_eq
  by_cases hj : j = i <;> by_cases hk : Z = b k <;> simp [eq,hj,hk]

/-- An orthonormal basis of the entire invariant space, a bijective
survivor decoder and an upper bound against all competing encoders. -/
theorem code_proof (h : Geometry G N) (e : Fin q ≃ G) :
    ∃ K, ∃ W : Fin K → Form q N, (∀ k, Fixed e (W k)) ∧
      (∀ f : Form q N, Fixed e f ↔ ∃ x, encode W x = f) ∧
      K*q = (q+N-2).choose (N-1) ∧ Corrects (splitLoss q N 1) W ∧
      (∃ b : Fin K × Occ q 1 ≃ Occ q (N-1),
        ∀ k Y T, splitLoss q N 1 (W k) Y T = if Y = b (k,T) then scale q else 0) ∧
      ∀ J, ∀ V : Fin J → Form q N, Corrects (splitLoss q N 1) V → J ≤ K := by
  classical
  let b := (Fintype.equivFin (Rows e N)).symm
  let c := (Real.sqrt (N:ℝ) : ℂ) * scale q
  have hn : 2 ≤ N := geometry_size h
  have hq : 1 ≤ q := Nat.zero_lt_of_lt (e.symm 0).isLt
  have nz : c ≠ 0 := by
    unfold c scale
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)))
  choose W fixed pat using fun k => realize_pattern h e (deltaRow b c k)
  obtain ⟨r,hr⟩ := row_code h pat
  have count := Center.multiplicity h e
  refine ⟨_, W,fixed,full_span h nz pat,count,?_,⟨r,hr⟩,?_⟩
  · exact ⟨Families.orthogonal (by omega) hq hr, Occ q 1, inferInstance,
      Families.decoder N r, Families.recover hq hr⟩
  · intro J V hv
    have le := one_loss_bound hq hn hv
    rw [← count] at le
    exact Nat.le_of_mul_le_mul_right le hq

end ParticleLoss.Invariant
