/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Affine.Channels
import Mathlib.Tactic

/-! # Transfer of a full resolution to the two square-free sectors -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Affine
open Finset ParticleLoss.Nested ParticleLoss.Families
open scoped ComplexConjugate
variable {q N K L : ℕ}

variable {D : Blocks q K}

theorem label_unique (h : Uniform D N (N-1)) (B : Sector q N) (k l : Fin K)
    (hk : D k B.val) (hl : D l B.val) : k = l := by
  obtain ⟨Y,ys,hc⟩ := exists_subset_card_eq (show N-1 ≤ B.val.card by rw [B.property]; omega)
  have eq : (k,B.val) = (l,B.val) :=
    (h.steiner Y hc).unique ⟨hk,B.property,ys⟩ ⟨hl,B.property,ys⟩
  exact congrArg Prod.fst eq

theorem label_exists (h : Uniform D N (N-1)) :
    ∃ tag : Sector q N → Option (Fin K), ∀ k B, tag B = some k ↔ D k B.val := by
  classical
  refine ⟨fun B => if ht : ∃ k, D k B.val then some ht.choose else none, ?_⟩
  intro k B
  dsimp only
  split
  next ht =>
    rw [Option.some.injEq]
    exact ⟨fun eq => eq ▸ ht.choose_spec,fun hk => label_unique h B _ k ht.choose_spec hk⟩
  next ht =>
    exact iff_of_false (by simp) fun hk => ht ⟨k,hk⟩

theorem design_exists (hq : N ≤ q) (hn : 2 ≤ N) (h : Uniform D N (N-1))
    (full : Full D) : ∃ E : Design q N 1 K, Linked D E := by
  obtain ⟨tag,ht⟩ := label_exists h
  refine ⟨⟨hq,le_rfl,hn,tag,?_,?_⟩,ht⟩
  · intro k T
    obtain ⟨i,hi⟩ := card_eq_one.mp T.property
    obtain ⟨B,hb,mem⟩ := full k i
    let X : Sector q N := ⟨B,h.size k B hb⟩
    refine ⟨X,⟨(ht k X).mpr hb, by rw [hi]; exact singleton_subset_iff.mpr mem⟩,?_⟩
    rintro C ⟨hc,hs⟩
    rw [hi] at hs
    exact Subtype.ext (h.packing k _ _ ((ht k C).mp hc) hb i (singleton_subset_iff.mp hs) mem)
  · intro Y
    obtain ⟨⟨k,B⟩,⟨hb,hc,ys⟩,hu⟩ := h.steiner Y.val Y.property
    let X : Sector q N := ⟨B,hc⟩
    refine ⟨(k,X),⟨(ht k X).mpr hb,ys⟩,?_⟩
    rintro ⟨l,C⟩ ⟨hl,hs⟩
    have eq : (l,C.val) = (k,B) := hu (l,C.val) ⟨(ht l C).mp hl,C.property,hs⟩
    exact Prod.ext (Prod.mk.inj eq).1 (Subtype.ext (Prod.mk.inj eq).2)

theorem phase_one (E : Design q N 1 K) : Phases E (fun _ => 1) := by
  intro B _
  simp

theorem realization {D : Blocks q K} (hq : N ≤ q) (hn : 2 ≤ N)
    (h : Uniform D N (N-1)) (full : Full D) : Realized N D ∧ K*q = q.choose (N-1) := by
  obtain ⟨E,link⟩ := design_exists hq hn h full
  refine ⟨⟨E,link,SquareFree.optimal_design E (phase_one E)⟩,?_⟩
  simpa using (dimension E).2.2

theorem kirkman_codes (input : KirkmanInput) (hq : 3 ≤ q) (hr : q % 6 = 3) :
    ∃ D : Blocks q ((q-1)/2), Uniform D 3 2 ∧ Full D ∧ Realized 3 D := by
  obtain ⟨m,D,d,full⟩ := input q hq hr
  have count := (empty_class (by omega) d full).2.2
  have eq : m = (q-1)/2 := by omega
  rw [← eq]
  exact ⟨D,d,full,(realization hq (by decide) d full).1⟩

theorem quadruple_codes (input : QuadrupleInput) (hr : q % 12 = 4 ∨ q % 12 = 8) :
    ∃ D : Blocks q (q.choose 3 / q), Uniform D 4 3 ∧ Full D ∧ Realized 4 D := by
  obtain ⟨m,D,d,full⟩ := input q hr
  obtain ⟨realized,count⟩ := realization (N := 4) (by omega : 4 ≤ q) (by decide) d full
  have eq : m = q.choose 3 / q := by
    change m*q = q.choose 3 at count
    rw [← count, Nat.mul_div_cancel _ (by omega : 0 < q)]
  rw [← eq]
  exact ⟨D,d,full,realized⟩

end ParticleLoss.Affine
