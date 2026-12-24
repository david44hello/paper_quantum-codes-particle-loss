<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_quantum-codes-particle-loss/
<!-- LIVE-LINKS-END -->

# Perfect Quantum Codes Against Particle Loss from Nested Designs

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_quantum-codes-particle-loss).

The [comparison statement](RegistryChallenge.lean) asks exactly when a two-mode bosonic code correcting one particle loss has dimension half the particle count. For N ≥ 2, equality before rounding is attainable exactly at N = 2, 4 and 6. The recovery acts on the survivors without knowing the lost mode.

The companion library proves the dimension bounds, the decoder from a supplied nested design, the three- and four-particle families, and the balance and sign restrictions. The general exact progression, sharp asymptotic and attainment of the marginal bound use Keevash’s complete resolution theorem as an explicit hypothesis. See the [proof guide](WHAT_TO_READ.md) for the hypotheses, constructions and scope.

## How to verify

Allow more than 6.37 GiB of available memory for Lean and leave room for the operating system. The script requests one thread. See [memory use](WHAT_TO_READ.md#memory-use) for the measurements.

Install [elan](https://github.com/leanprover/elan), Git, Bash, Python 3 and GNU coreutils. From this directory run

```sh
./scripts/check.sh
```

On success the last line reads `PASS Build, source scan and mapped declaration audit.`

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
