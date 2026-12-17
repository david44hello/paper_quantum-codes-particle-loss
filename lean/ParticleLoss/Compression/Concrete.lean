/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Compression.Scalar
import Mathlib.Tactic

/-! # One-body operators for exterior and symmetric powers -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Compression
open Finset ParticleLoss.Nested ParticleLoss.Boson
open scoped ComplexConjugate
variable {q N K : ℕ} {I A E : Type}

open Matrix

theorem scalar_identity [Fintype A] [Fintype E] [Fintype I] [DecidableEq I] [DecidableEq E]
    (N : ℕ) (V : Split I A E) {W : Fin K → I → ℂ} (ho : Orth W)
    (L : A → Matrix E I ℂ) (tp : ∑ a, (L a)ᴴ * L a = 1)
    (split : ∀ x a e, V x a e = ∑ i, L a e i * x i) :
    Scalar (compression N V W (fun i j => if i = j then 1 else 0)) := by
  refine ⟨N,?_⟩
  intro k l
  simp only [compression,ite_mul,zero_mul,one_mul,sum_ite_eq,mem_univ,↓reduceIte,
    product_entry, marginal, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [split]
  rw [Successive.cut_pair tp,ho]
  by_cases e : k = l <;> simp [e,eq_comm]

theorem exterior_product (hN : 1 ≤ N) (W : Fin K → Sector q N → ℂ)
    (i j : Fin q) (k l : Fin K) :
    product N (Nested.splitLoss q N 1 true) W ⟨{i},card_singleton _⟩ ⟨{j},card_singleton _⟩ k l =
      Holes.pairing (Holes.removeMode j (Holes.extend (W l)))
        (Holes.removeMode i (Holes.extend (W k))) := by
  rw [product_entry]
  exact (Holes.particle_pair hN (W l) (W k) j i).symm

theorem symmetric_product (W : Fin K → Occ q N → ℂ) (i j : Fin q) (k l : Fin K) :
    product N (Boson.splitLoss q N 1) W (Equality.mode i) (Equality.mode j) k l =
      ∑ Y, conj (Equality.annihilate (W k) i Y) * Equality.annihilate (W l) j Y :=
  rfl

theorem exterior_generators (hN : 1 ≤ N) {W : Fin K → Sector q N → ℂ} (ho : Orth W) :
    Generators N (Nested.splitLoss q N 1 true) W ↔
      ∃ G, Common (Nested.splitLoss q N 1 true) W G := by
  rw [← products_iff hN]
  apply scalar_products
  apply scalar_identity N _ ho (SquareFree.cut q N 1 (N-1) true)
    (SquareFree.cut_tp (Nat.sub_add_cancel hN) true)
  intro x a e
  rw [SquareFree.cut_apply]
  rfl

theorem symmetric_generators (hN : 1 ≤ N) {W : Fin K → Occ q N → ℂ} (ho : Orth W) :
    Generators N (Boson.splitLoss q N 1) W ↔ ∃ G, Common (Boson.splitLoss q N 1) W G := by
  rw [← products_iff hN]
  apply scalar_products
  exact scalar_identity N _ ho (Boson.cut q N 1 (N-1))
    (Boson.cut_tp (Nat.sub_add_cancel hN)) (fun _ _ _ => rfl)

end ParticleLoss.Compression
