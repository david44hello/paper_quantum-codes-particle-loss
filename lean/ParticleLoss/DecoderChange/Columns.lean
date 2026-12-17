/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.DecoderChange.Model
public import ParticleLoss.Binary.Statements
import Mathlib.Tactic

/-! # Physical columns and the weighted trace condition -/
@[expose] public section
noncomputable section

namespace ParticleLoss.DecoderChange
open Finset Matrix ParticleLoss.Binary ParticleLoss.Boson
open scoped ComplexConjugate
variable {n K r : ℕ} {S : Type} [Fintype S]

theorem index_onto {i : ℕ} (hi : i < n+1) : ∃ Y : Occ 2 n, index Y = i := by
  obtain ⟨Y,hY⟩ := (count_bijective n).2 ⟨i,hi⟩
  exact ⟨Y,congrArg Fin.val hY⟩

/-- Canonical finite-support representative of a physical vector. -/
theorem word (v : H n) :
    (∀ i, n < i → rawWord v i = 0) ∧ physical n (rawWord v) = v := by
  constructor
  · intro i hi
    refine sum_eq_zero fun Y _ => ite_eq_right ?_
    exact (index_le Y).trans_lt hi |>.ne
  · funext Y
    rw [physical_entry,rawWord,sum_eq_single Y]
    · rw [ite_eq_left rfl,mul_div_cancel₀ _ (root_ne (index_le Y))]
    · exact fun Z _ e => ite_eq_right (fun h => e (index_inj h))
    · simp

/-- The two decoder conversions are inverse on every physical entry. -/
theorem columns (R : Recovery K (Occ 2 n) S) (a : Fin (Fintype.card S)) (x : Fin K) (Y : Occ 2 n) :
    decoder n (rawDecoder R) a x Y = R ((Fintype.equivFin S).symm a) x Y := by
  rw [decoder,rawDecoder,sum_eq_single Y]
  · rw [ite_eq_left rfl,mul_div_cancel_left₀ _ (root_ne (index_le Y))]
  · exact fun Z _ e => ite_eq_right (fun h => e (index_inj h))
  · simp

theorem tp_at (R : TwoMode.Recovery K r) (Y Z : Occ 2 n) :
    ((∑ a, ∑ x, decoder n R a x Y * conj (decoder n R a x Z)) = if Y = Z then 1 else 0)
    ↔ (∑ a, ∑ x, R a x (index Y) * conj (R a x (index Z))) =
      if index Y = index Z then TwoMode.weight n (index Y) else 0 := by
  have hn := mul_ne_zero (root_ne (index_le Y)) (root_ne (index_le Z))
  simp only [decoder,map_div₀,root_real,div_mul_div_comm,← Finset.sum_div]
  rw [div_eq_iff hn]
  by_cases e : Y = Z
  · subst Z; simp only [ite_true,one_mul,root_sq]
  · simp only [ite_eq_right e,ite_eq_right (index_inj.ne e),zero_mul]

/-- Weighted trace preservation is exactly ordinary trace preservation. -/
theorem tp (R : TwoMode.Recovery K r) :
    TP (decoder n R) ↔
    ∀ i < n+1, ∀ j < n+1, (∑ a, ∑ x, R a x i * conj (R a x j)) =
      if i = j then TwoMode.weight n i else 0 := by
  constructor
  · intro h i hi j hj
    obtain ⟨Y,rfl⟩ := index_onto hi
    obtain ⟨Z,rfl⟩ := index_onto hj
    exact (tp_at R Y Z).mp (h Y Z)
  · intro h Y Z
    exact (tp_at R Y Z).mpr (h (index Y) (countIndex Y).isLt (index Z) (countIndex Z).isLt)

/-- No loss label enters the decoder conversion. -/
theorem amplitude (C : TwoMode.Encoder K) (R : TwoMode.Recovery K r)
    (a : Fin r) (b : Bool) (x k : Fin K) :
    decode (decoder n R) (Boson.splitLoss 2 (n+1) 1 (encodeWord n C k)) a x (bit b) =
      TwoMode.amplitude (n+1) C R a b x k := by
  rw [decode,TwoMode.amplitude,← sum_index]
  refine sum_congr rfl fun Y _ => ?_
  rw [encodeWord,one_loss,physical_entry,decoder,← mul_assoc,div_mul_cancel₀ _ (root_ne (index_le Y))]

end ParticleLoss.DecoderChange
