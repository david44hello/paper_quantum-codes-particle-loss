/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Hanani.Model
public import ParticleLoss.Kirkman.Model

/-! # A near resolution on nineteen modes

The partition data encode the rows of square H1 on p. 833 of
Colbourn, Kaski, Östergård, Pike and Pottonen, Discrete Mathematics
311 (2011), 827–834, DOI 10.1016/j.disc.2011.02.005. Points a through s
are indexed from zero. Each row numbers its triples from one, with
zero used for all omitted points. The incidence tests are internal.
-/

@[expose] public section
noncomputable section

namespace ParticleLoss.Nineteen
open Finset Families Hanani
variable {q K : ℕ}

def system (u : Fin K → Fin q → ℕ) : Blocks q K :=
  fun k B => ∃ x, u k x ≠ 0 ∧ B = Kirkman.cell u k x

def data : Fin 10 → Fin 19 → ℕ :=
  ![![1,1,1,5,0,6,3,2,4,6,2,6,3,4,5,5,3,4,2],
    ![2,4,3,5,6,2,2,5,6,3,1,1,4,3,1,4,0,5,6],
    ![3,6,2,0,5,4,6,3,3,6,5,1,5,4,2,1,2,1,4],
    ![5,4,6,3,6,2,1,0,2,5,5,6,3,3,4,1,2,4,1],
    ![3,4,5,1,2,2,0,6,1,1,5,3,3,6,2,6,4,5,4],
    ![5,6,1,6,2,6,4,3,4,2,4,3,1,5,5,2,3,0,1],
    ![3,1,5,2,6,5,6,5,4,0,1,2,4,1,4,3,3,6,2],
    ![6,2,4,4,1,3,4,5,2,5,3,2,5,1,0,3,1,6,6],
    ![0,2,3,5,2,1,4,2,3,6,5,4,1,4,6,3,5,1,6],
    ![1,0,0,1,1,0,2,2,0,3,0,0,0,0,2,0,3,3,0]]

end ParticleLoss.Nineteen
