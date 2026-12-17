/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.OrderedRows.Model
public import ParticleLoss.CellWord.Statements
import Mathlib.Tactic

/-! # Exact coverage of strict successors by a countdown on gaps -/
@[expose] public section
noncomputable section

namespace ParticleLoss.OrderedRows
open ParticleLoss.RowWitness
variable {q m : ℕ}

private theorem scan_iff {n : ℕ} (p : Fin n → Bool) (k : ℕ) (hk : k ≤ n) :
    scan p k hk = true ↔ ∀ i : Fin n, i.val < k → p i = true := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan, Bool.and_eq_true, ih (Nat.le_of_succ_le hk)]
    constructor
    · rintro ⟨last,rest⟩ i hi
      by_cases he : i.val = k
      · have eq : i = (⟨k,hk⟩ : Fin n) := Fin.ext he
        rw [eq]
        exact last
      · exact rest i (by omega)
    · intro h
      exact ⟨h ⟨k,hk⟩ (Nat.lt_succ_self k),fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

theorem allAfter_iff_proof (x : Fin q) (p : Fin q → Bool) :
    allAfter x p = true ↔ ∀ y, x < y → p y = true := by
  unfold allAfter
  rw [scan_iff]
  constructor
  · intro h y hxy
    let j : Fin (q - x.val - 1) := ⟨y.val - x.val - 1,by omega⟩
    have eq : later x j = y := by
      apply Fin.ext
      change x.val + 1 + (y.val - x.val - 1) = y.val
      omega
    rw [← eq]
    exact h j j.isLt
  · intro h j _
    apply h (later x j)
    change x.val < x.val + 1 + j.val
    omega

theorem pairs_proof (u : Colors q m) (row : Fin q → Fin q → Fin m)
    (hc : ∀ i x, CellWord.check u i x = true)
    (x : Fin q) (h : pairTest u row x = true) :
    ∀ y, x < y → PairAt u x y (row x y) := by
  unfold pairTest at h
  rw [allAfter_iff_proof] at h
  exact fun y hxy => CellWord.pair u hc x y (row x y) (h y hxy)

theorem triples_proof (u : Colors q m) (row : Fin q → Fin q → Fin q → Fin m)
    (x : Fin q) :
    tripleTest u row x = true ↔
      ∀ y z, x < y → y < z → TripleAt u x y z (row x y z) := by
  simp only [tripleTest, allAfter_iff_proof, Bool.and_eq_true, beq_iff_eq, TripleAt]
  exact ⟨fun h y z hxy hyz => h y hxy z hyz,fun h y hxy z hyz => h y z hxy hyz⟩

theorem tested_proof (u : Colors q m) (pairRow : Fin q → Fin q → Fin m)
    (tripleRow : Fin q → Fin q → Fin q → Fin m)
    (hc : ∀ i x, CellWord.check u i x = true)
    (hp : ∀ x, pairTest u pairRow x = true)
    (ht : ∀ x, tripleTest u tripleRow x = true) : Tested u := by
  exact ⟨CellWord.sizes u hc,
    fun x y h => ⟨pairRow x y,pairs_proof u pairRow hc x (hp x) y h⟩,
    fun x y z h g => ⟨tripleRow x y z,(triples_proof u tripleRow x).mp (ht x) y z h g⟩⟩

end ParticleLoss.OrderedRows
