/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiFrame.Model
public import Mathlib.Data.Fin.VecNotation

/-! # A Kirkman frame with six groups of six points -/

@[expose] public section
noncomputable section

namespace ParticleLoss.SixFrame
open Finset Starter HananiFrame
variable {X G : Type} [Fintype X]

abbrev Colors (X : Type) := X → Point X → ℕ

def cell (u : Colors X) (i : X) (x : Point X) :=
  univ.filter fun y => u i y = u i x

def rows (u : Colors X) : Rows X :=
  fun i B => ∃ x, u i x ≠ 0 ∧ B = cell u i x

structure Test (g : X → G) (u : Colors X) : Prop where
  size : ∀ i x, u i x ≠ 0 → (cell u i x).card = 3
  support : ∀ i x, u i x ≠ 0 ↔ outside g i x
  distinct : ∀ i b c x y, u i (some (b,x)) ≠ 0 → u i (some (b,x)) = u i (some (c,y)) →
    g x = g y → (b,x) = (c,y)
  cross : ∀ b c x y, g x ≠ g y →
    ∃! i, u i (some (b,x)) ≠ 0 ∧ u i (some (b,x)) = u i (some (c,y))

abbrev Index := Fin 6 × Fin 3

/-- Color of a point in one of the five ordinary groups, relative to an
ordinary hole. Group difference zero is the missing group. -/
def ordinary (b : Bool) (d : Fin 5) (t : Fin 3) : ℕ :=
  if b then
    (![![0,0,0],![9,5,8],![6,3,4],![10,8,2],![10,2,8]] d) t
  else
    (![![0,0,0],![1,4,10],![9,7,5],![3,7,1],![9,6,7]] d) t

/-- Reindexed from Chang and Lo Faro, Intersection Numbers of Kirkman
Triple Systems, J. Combin. Theory A 86 (1999), Lemma 4.7, p. 358,
doi:10.1006/jcta.1998.2948. Group 5 is the special group. Within it,
the true copy gives the three fixed points. The code below is checked
by finite incidence tests. -/
def colors (i : Index) : Point Index → ℕ
  | none => 0
  | some (b,(k,x)) =>
    let t : Fin 3 := ⟨(x.val+3-i.2.val)%3,Nat.mod_lt _ (by decide)⟩
    if i.1 = 5 then
      if k = 5 then 0
      else if b then
        (![1+k.val,1+(k.val+3)%5,6+(k.val+3)%5] t)
      else
        (![6+k.val,1+(k.val+1)%5,6+(k.val+4)%5] t)
    else if k = 5 then
      if b then 4+x.val else ![3,1,2] t
    else ordinary b ⟨(k.val+5-i.1.val)%5,Nat.mod_lt _ (by decide)⟩ t

end ParticleLoss.SixFrame
