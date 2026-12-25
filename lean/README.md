<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-25-000185](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000185&version=1).**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 25, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_quantum-codes-particle-loss/
<!-- LIVE-LINKS-END -->

# Perfect Quantum Codes Against Particle Loss from Nested Designs

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_quantum-codes-particle-loss/

Theorem numbers as in version 4 of the paper.

Lean 4 source: https://github.com/david44hello/paper_quantum-codes-particle-loss/tree/main/lean (15 compared statements checked with `lake comparator` using `nanoda` 0.4.32; historical single-target and full-library replay records are documented separately in [WHAT_TO_READ.md](WHAT_TO_READ.md)).

13 of 15 compared statements are proved unconditionally (Theorems 2, 3, 4 taking a nested design as data, 6 including unconditional Lean proofs of its cited design existence inputs, Lemma 7, Theorem 8, and the upper bound and nested-code uniform marginal in Corollary 5), and 2 (Theorem 1 exact progression / Corollary 5 attainment in `ParticleLoss.Progression.progression` and Theorem 1 all-integer asymptotic in `ParticleLoss.Rates.all_integers`) are proved from Theorem 1.3 of Keevash (`arXiv:1802.05900v1`) as the sole external hypothesis, whose statement is encoded in Lean as a typed theorem input (`ParticleLoss.Progression.CompleteResolutionInput`) while its proof is supplied externally (not formalized in Lean, and not a custom Lean axiom). The full companion library covers 1,069 mapped declarations, of which 1,041 are marked `PROVED` and 28 are marked `PROVED GIVEN` in [CLAIM_MAP.tsv](CLAIM_MAP.tsv). Some intermediate declarations marked `PROVED` or `PROVED GIVEN` take explicit design hypotheses (including earlier four-particle reductions such as `MatchedFifty`, which assumes five finite embeddings including `(16,38)`); the final unconditional four-particle proof (`ParticleLoss.CompleteFour.optimal`) bypasses `(16,38)` via `LargerParents` rather than discharging every hypothesis of every earlier intermediate reduction. See [the proof guide](WHAT_TO_READ.md) and [the declaration map](CLAIM_MAP.tsv) for details.

## How to verify

Allow more than 6.37 GiB of available memory for Lean and leave room for the operating system. The script requests one thread. See [memory use](WHAT_TO_READ.md#memory-use) for the measurements.

Install [elan](https://github.com/leanprover/elan), Git, Bash, Python 3 and GNU coreutils. From this directory run

```sh
./scripts/check.sh
```

On success the last line reads `PASS Build, source scan and mapped declaration audit.`

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
