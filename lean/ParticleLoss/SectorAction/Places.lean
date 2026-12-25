/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SectorAction.Model
public import ParticleLoss.Power.Statements
import Mathlib.Tactic

/-! # Permutation of positions and the symmetric action -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SectorAction
open Finset Matrix ParticleLoss.Raw ParticleLoss.Tensor ParticleLoss.Covariance
open ParticleLoss.Nested ParticleLoss.Power
open scoped ComplexConjugate ComplexOrder
variable {q n N t : ℕ} {X : Modes q}

theorem enumerate {α : Type} (l : List α) (h : l.length = n) :
    ∃ Y : Fin n → α, List.ofFn Y = l := by
  subst n
  exact ⟨l.get,List.ofFn_get _⟩

theorem permute (Y Z : Tuple q n) (h : (List.ofFn Y).Perm (List.ofFn Z)) :
    ∃ σ : Equiv.Perm (Fin n), Y = Z ∘ σ := by
  have h' : Relation.Comp (fun x l => x = List.map Z l) (fun l t => l.Perm t)
      (List.ofFn Y) (List.finRange n) := by
    rw [List.eq_map_comp_perm]
    simpa only [List.ofFn_eq_map (f := Z)] using h
  obtain ⟨l,he,hp⟩ := h'
  obtain ⟨p,rfl⟩ := enumerate (n := n) l (hp.length_eq.trans List.length_finRange)
  have hi := List.nodup_ofFn.mp (hp.symm.nodup (List.nodup_finRange n))
  refine ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi), List.ofFn_injective ?_⟩
  rw [List.map_ofFn] at he
  exact he

def permTuple (σ : Equiv.Perm (Fin n)) (q : ℕ) : Equiv.Perm (Tuple q n) where
  toFun Y := Y ∘ σ
  invFun Y := Y ∘ σ.symm
  left_inv Y := by funext i; simp
  right_inv Y := by funext i; simp

theorem perm_entry (X : Modes q) (Y Z : Tuple q n) (σ : Equiv.Perm (Fin n)) :
    tensor X n (Y ∘ σ) (Z ∘ σ) = tensor X n Y Z :=
  Equiv.prod_comp σ (fun i => X (Y i) (Z i))

theorem perm_sym (X : Modes q) (v : Boson.Occ q n → ℂ) (Y Z : Tuple q n)
    (hp : (List.ofFn Y).Perm (List.ofFn Z)) :
    transform X (symmetric v) Y = transform X (symmetric v) Z := by
  obtain ⟨σ,rfl⟩ := permute Y Z hp
  unfold transform mulVec dotProduct
  rw [← Equiv.sum_comp (permTuple σ q)]
  refine sum_congr rfl fun W _ => ?_
  exact congrArg₂ (· * ·) (perm_entry X Z W σ) (symmetric_perm v (σ.ofFn_comp_perm W))

theorem descend {α β : Type} (p : α → β) (f : α → ℂ)
    (h : ∀ y z, p y = p z → f y = f z) : ∃ g : β → ℂ, ∀ y, g (p y) = f y := by
  classical
  refine ⟨fun b => if hb : ∃ y, p y = b then f hb.choose else 0, fun y => ?_⟩
  have hy : ∃ z, p z = p y := ⟨y,rfl⟩
  simp only [dite_eq_left hy]
  exact h _ _ hy.choose_spec

def occ (Y : Tuple q n) : Boson.Occ q n := Sym.mk (List.ofFn Y) (by simp)

def factor (B : Boson.Occ q n) : ℂ :=
  scale n.factorial * (Real.sqrt (Ordered.multiplicity B.toMultiset : ℝ) : ℂ)

theorem factor_ne (B : Boson.Occ q n) : factor B ≠ 0 := by
  have hm : 0 < Ordered.multiplicity B.toMultiset := prod_pos fun _ _ => Nat.factorial_pos _
  have hf := Nat.factorial_pos n
  unfold factor scale
  exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)))
    (Complex.ofReal_ne_zero.mpr (by positivity))

theorem sym_at (v : Boson.Occ q n → ℂ) (Y : Tuple q n) :
    symmetric v (List.ofFn Y) = factor (occ Y) * v (occ Y) :=
  unfold_symmetric _ _ List.length_ofFn

/-- Identical mode changes preserve the symmetric sector. -/
theorem symmetric_stable (X : Modes q) (n : ℕ) :
    Stable (symmetric (q := q) (N := n)) n X := by
  intro v
  obtain ⟨g,hg⟩ := descend (occ (q := q) (n := n)) (transform X (symmetric v))
    (fun Y Z h => perm_sym X v Y Z (Multiset.coe_eq_coe.mp (congrArg Sym.toMultiset h)))
  refine ⟨fun B => (factor B)⁻¹ * g B, fun Y => ?_⟩
  rw [sym_at, mul_inv_cancel_left₀ (factor_ne _)]
  exact (hg Y).symm

end ParticleLoss.SectorAction
