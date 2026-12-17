/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Successive.Square

/-!
# Correction at smaller loss counts

Theorems `boson_fewer` and `square_fewer` cover every pair of counts
s ≤ t ≤ N. They use `trace_law` on arbitrary input cross terms, then
`recovery` to compose the further trace with the given recovery. The
lost occupation is inaccessible throughout.
-/
