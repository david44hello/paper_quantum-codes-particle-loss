# Perfect Quantum Codes Against Particle Loss from Nested Designs

Dave Goel · Version v2 · December 17, 2026 (first version: December 11, 2026)

[Read the paper (v2)](paper/Goel_particle_loss_v2_6d7f37f9.pdf) · [LaTeX source (v2)](paper/Goel_particle_loss_v2.tex) · [Lean 4 formalization](lean/)

What is the largest quantum code that can survive a prescribed number of particle losses without a record of the affected modes? For fixed particle and loss counts with fewer than half the particles lost, we determine the maximum dimension for fermions and hard-core bosons at every sufficiently large mode count in an explicit arithmetic progression. Nested Steiner systems give a decoder that uses the entire surviving space. As the mode count grows, the maximum dimensions for fermions, hard-core bosons and unrestricted bosons agree to leading order. We also construct optimal one-loss codes for infinite families of three and four bosons. For bosons in two modes, a code correcting one loss can have dimension equal to half the particle count exactly at two, four and six particles. These results are verified in Lean.

## Formalization

The results of this paper are formalized in Lean 4, with one cited existence theorem for designs taken as an explicit hypothesis (zero custom axioms; checked with `lake comparator` using `nanoda 0.4.19`). Footnote 2 on page 1 of the paper states the exact scope. Start with `lean/WHAT_TO_READ.md`.

## Figures

Figure 1 on page 2 compares the known bounds and cases of equality with the results proved here. Figure 2 on page 6 illustrates recovery after one loss for three particles in nine modes.

## Versions

- v2 (December 17, 2026, tag `v2`): adds the Lean 4 formalization; the mathematical text is unchanged.
- v1 (December 11, 2026, tag [`v0.90`](https://github.com/david44hello/paper_quantum-codes-particle-loss/tree/v0.90)): first public version, files `paper/Goel_particle_loss_v0.90.pdf` and `paper/Goel_particle_loss_v0.90.tex`.

## Rights

Paper (PDF and LaTeX source): Copyright © 2026 Dave Goel. All rights reserved.
Lean code in `lean/`: Apache License 2.0 (see `LICENSE` and `LICENSE-APACHE`).
