# Perfect Quantum Codes Against Particle Loss from Nested Designs

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v4  
**Permanent record:** https://mathpreprints.org/JWXPO.FMVYJ  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25531797  
**Hexagon Math:** https://hexagonmath.org/2612.01338  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.25109689  
**Cryptographic Timestamps:** https://github.com/david44hello/paper_quantum-codes-particle-loss/tree/main/timestamps  
**Palomar entry:** https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000185&version=1  
**Blog and proof news:** https://mathpreprints.org/u/davegoel/lean/repo/paper_quantum-codes-particle-loss/

[Read the paper (v4)](paper/Goel_particle_loss_v4.pdf) · [LaTeX source (v4)](paper/Goel_particle_loss_v4.tex) · [Lean 4 formalization](lean/)

## Summary

What is the largest quantum code that can survive a prescribed number of particle losses without a record of the affected modes? For fixed particle and loss counts with fewer than half the particles lost, we determine the maximum dimension for fermions and hard-core bosons at every sufficiently large mode count in an explicit arithmetic progression. Nested Steiner systems give a decoder that uses the entire surviving space. As the mode count grows, the maximum dimensions for fermions, hard-core bosons, and unrestricted bosons agree to leading order. We also construct optimal one-loss codes for infinite families of three and four bosons. For bosons in two modes, a code correcting one loss can have dimension equal to half the particle count exactly at two, four, and six particles.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_quantum-codes-particle-loss/tree/v3/lean (checked with `lake comparator` using `nanoda` 0.4.32). 1041 of 1069 checked statements are proved unconditionally (Theorems 2, 3, 4 taking the nested design as data, 6 including unconditional proofs of its cited design inputs, Lemma 7, Theorem 8, and the upper bound in Corollary 5), and 28 (including Theorem 1 with the all-integer estimate and attainment in Corollary 5, together with 26 subsidiary conditional forms whose design inputs are proved outright elsewhere in the library) are proved from Theorem 1.3 of Keevash as the sole undischarged external hypothesis, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms, with lake comparator using nanoda 0.4.32 covering the two-mode equality classification in Theorem 2 and full-library kernel replay with nanoda 0.4.19 covering all 1,069 mapped declarations).

## Contents

- `paper/Goel_particle_loss_v4.pdf` — Preprint (v4, 13 pages; mathematics unchanged from v2).
- `paper/Goel_particle_loss_v4.tex` — Complete LaTeX source for v3.
- `paper/Goel_particle_loss_v2_6d7f37f9.pdf`, `paper/Goel_particle_loss_v2.tex`, `paper/Goel_particle_loss_v0.90.pdf`, `paper/Goel_particle_loss_v0.90.tex` — Prior release files preserved alongside tags `v2` and `v0.90`.
- `lean/` — Lean 4 formalization with explicit mathematical hypotheses where indicated (byte-identical to tag `v2`). See `lean/README.md` for build and verification instructions.
- `SHA256SUMS` — SHA-256 checksums of all release files on this commit.

## Versions

- **v3 (December 20, 2026, tag `v3`):** standardizes Lean verification wording and scope disclosure; mathematics and `lean/` source unchanged from v2.
- **v2 (December 17, 2026, tag [`v2`](https://github.com/david44hello/paper_quantum-codes-particle-loss/tree/v2)):** adds the Lean 4 formalization; mathematical text unchanged from v1.
- **v1 (December 11, 2026, tag [`v0.90`](https://github.com/david44hello/paper_quantum-codes-particle-loss/tree/v0.90)):** first public version (`paper/Goel_particle_loss_v0.90.pdf` and `paper/Goel_particle_loss_v0.90.tex`).

## Rights

- **Paper (`paper/`):** Copyright (C) Dave Goel 2026. All rights reserved.
- **Lean 4 formalization (`lean/`):** Copyright (C) Dave Goel 2026. Licensed under the Apache License 2.0 (see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE)).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (873 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 19:52:02 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980976** (`2026-12-20 20:06:08 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 04:10:39 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981274** (`2026-12-23 04:28:17 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
