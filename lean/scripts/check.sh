#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
if [[ $# == 1 && $1 == --test ]]; then
    exec python3 -B scripts/audit.py --test
fi
if [[ $# != 0 ]]; then
    printf 'Usage: %s [--test]\n' "$0" >&2
    exit 2
fi
sha256sum --check --quiet FROZEN_STATEMENTS_SHA256SUMS
export LEAN_NUM_THREADS=1
python3 -B scripts/audit.py --scan
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    if [[ -L .lake/packages || -L .lake/packages/mathlib ]]; then
        echo "The linked dependency cache is missing Mathlib.olean." >&2
        exit 1
    fi
    lake exe cache get
fi
lake --no-cache build ParticleLoss RegistryChallenge RegistrySolution
python3 -B scripts/audit.py
echo "PASS Build, source scan and mapped declaration audit."
