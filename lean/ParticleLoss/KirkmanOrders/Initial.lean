/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.KirkmanOrders.Rings
public import ParticleLoss.FieldStarter.Statements
public import ParticleLoss.Tetrahedra.Statements
public import ParticleLoss.KirkmanProduct.Statements
import Mathlib.Tactic

/-! # Supplying the initial orders and the two gaps -/

@[expose] public section
noncomputable section

namespace ParticleLoss.KirkmanOrders
open Finset Families Kirkman GroupDesign
variable {n q p r : ℕ}

theorem field_case_proof (hp : p.Prime) (hr : r ≠ 0) (hs : p^r = 3*n+1)
    (he : Even n) : K n := by
  classical
  have prime : Fact p.Prime := ⟨hp⟩
  let fieldType := GaloisField p r
  let cardInst : Fintype fieldType := Fintype.ofFinite _
  have hc : Fintype.card fieldType = 3*n+1 := by
    rw [← Nat.card_eq_fintype_card]
    exact (GaloisField.card p r hr).trans hs
  obtain ⟨k,hk⟩ := he
  have res : Fintype.card fieldType % 6 = 1 := by omega
  obtain ⟨h,_,_,d,fd,_⟩ := FieldStarter.codes fieldType res
  unfold K
  rw [show 6*n+3 = 2*Fintype.card fieldType+1 by omega]
  exact ⟨_,_,d,fd⟩

theorem product_proof (hn : K n) : K (3*n+1) := by
  unfold K at hn ⊢
  rw [show 6*(3*n+1)+3 = (6*n+3)*3 by omega]
  exact KirkmanProduct.closure hn (show ExistsAt 3 from SmallGroups.base.1) (by decide)

/-- The prime field cases do not require a separate choice of field. -/
theorem prime_order (h : Nat.Prime (3*n+1)) (he : Even n) : K n :=
  field_case_proof (r := 1) h (by decide) (pow_one _) he

theorem initial_proof (hn : n < 16 ∨ n = 26 ∨ n = 27) : K n := by
  obtain ⟨h0,h1,h2,h3⟩ := SmallGroups.base
  have h4 : K 4 := product_proof h1
  rcases hn with small | rfl | rfl
  · interval_cases n
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact SmallGroups.thirty_three
    · exact prime_order (by decide) (by decide)
    · exact product_proof h2
    · exact field_case_proof (p := 5) (r := 2) (by decide) (by decide) (by decide) (by decide)
    · exact Tetrahedra.capped.1
    · exact product_proof h3
    · exact Tetrahedra.capped.2
    · exact prime_order (by decide) (by decide)
    · exact product_proof h4
    · exact prime_order (by decide) (by decide)
    · exact SmallGroups.ninety_three
  · exact prime_order (by decide) (by decide)
  · exact Tetrahedra.tripled

end ParticleLoss.KirkmanOrders
