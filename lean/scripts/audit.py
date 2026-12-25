#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
"""Check the proof sources, the claim map and Lean's dependency reports."""

import argparse
import csv
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "FROZEN_STATEMENTS_SHA256SUMS"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
INPUTS = {
    "ParticleLoss.Progression.CompleteResolutionInput": "Progression/Model.lean",
    "ParticleLoss.Families.AugmentedInput": "Families/Inputs.lean",
    "ParticleLoss.Families.QuadrupleInput": "Families/Inputs.lean",
}
FORBIDDEN = re.compile(
    r"\b(?:sorry|sorryAx|admit|native_decide|unsafe|extern|implemented_by|axiom|csimp|"
    r"debug\.skipKernelTC|Lean\.ofReduceBool|Lean\.trustCompiler)\b|\bdecide\s+\+native\b"
)
NAME = re.compile(r"ParticleLoss(?:\.[A-Za-z_][A-Za-z_0-9']*)+")
REPORT = re.compile(
    r"^'([^\s]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])[ \t]*$",
    re.MULTILINE,
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def walk_error(error):
    raise error


def sources():
    for folder, dirs, files in os.walk(ROOT, onerror=walk_error):
        dirs[:] = [item for item in dirs if item not in {".lake", ".git"}]
        for file in files:
            if file.endswith(".lean"):
                yield (Path(folder) / file).relative_to(ROOT)


def scan():
    expected = {line[66:] for line in MANIFEST.read_text().splitlines() if line.endswith(".lean")}
    actual = {str(path) for path in sources()}
    require(actual == expected, f"Lean inventory differs at {sorted(actual ^ expected)}")
    for rel in sorted(actual):
        source = (ROOT / rel).read_text()
        if rel == "RegistryChallenge.lean":
            source, count = re.subn(r"^  sorry$", "", source, flags=re.MULTILINE)
            config_len = len(json.loads((ROOT / "comparator.json").read_text())["theorem_names"])
            require(count == config_len, f"Expected {config_len} open comparison statements, got {count}")
        match = FORBIDDEN.search(source)
        if match:
            raise ValueError(f"{rel} contains {match.group()!r}")


def table(file, header):
    with (ROOT / file).open(encoding="utf-8", newline="") as stream:
        rows = csv.reader(stream, delimiter="\t", strict=True)
        require(next(rows, []) == header, f"Unexpected headers in {file}")
        for row in rows:
            require(len(row) == len(header), f"Malformed {file} row {rows.line_num}")
            yield row


def claims():
    result = {}
    for _, name, status, scope in table("CLAIM_MAP.tsv", ["tex_lines", "lean_declaration", "status", "scope"]):
        require(NAME.fullmatch(name) and name not in result, f"Invalid or duplicate name {name}")
        require(status == "PROVED" or status.startswith("PROVED GIVEN "), f"Unknown status for {name}")
        require(scope.strip(), f"Missing scope for {name}")
        result[name] = status
    require(result, "Empty declaration map")
    return result


def check_steps(mapped):
    for name, file in INPUTS.items():
        source = (ROOT / "ParticleLoss" / file).read_text()
        require(re.search(r"^def " + name.split(".")[-1] + r"\b", source, re.MULTILINE), name)
    header = ["tex_lines", "role", "statement", "status", "lean_references", "scope"]
    rows = list(table("PROOF_STEPS.tsv", header))
    require(rows, "Empty step map")
    for lines, _, _, status, refs, note in rows:
        require(note.strip(), f"Missing scope at {lines}")
        if status == "NOT COUNTED":
            require(not refs.strip(), f"Unexpected reference at {lines}")
            continue
        require(refs.strip(), f"Missing references at {lines}")
        if status == "CITED":
            require(refs in INPUTS, f"Unknown input {refs}")
            continue
        require(all(name in mapped for name in refs.split()), f"Unknown declaration at {lines}")
        statuses = {mapped[name] for name in refs.split()}
        require(status in statuses and statuses <= {"PROVED", status}, f"Status mismatch at {lines}")


def headline_check(mapped):
    config = json.loads((ROOT / "comparator.json").read_text())
    require(set(config["permitted_axioms"]) == STANDARD, "Unexpected comparison permissions")
    text = (ROOT / "PrintAxioms.lean").read_text()
    names = re.findall(r"^#print axioms (\S+)$", text, re.MULTILINE)
    require(names == re.findall(r"^#check @(\S+)$", text, re.MULTILINE), "Headline lists differ")
    require(len(names) == len(set(names)) and set(names) <= mapped.keys(), "Invalid headline list")
    require(len(config["theorem_names"]) == 15, "Unexpected comparison count")
    require(set(config["theorem_names"]) <= set(names), "Missing comparison target")


def check_reports(text, expected):
    names = set()
    for match in REPORT.finditer(text):
        name, listing = match.groups()
        require(name not in names, f"Duplicate report for {name}")
        names.add(name)
        used = {item.strip() for item in listing.split(",")} if listing else set()
        require(used <= STANDARD, f"{name} has extra dependencies {sorted(used - STANDARD)}")
    require(names == set(expected), f"Report names differ at {sorted(names ^ set(expected))}")


def probe(mapped):
    query = "import ParticleLoss.Paper\n" + "".join(f"#print axioms {name}\n" for name in mapped)
    run = subprocess.run(["lake", "env", "lean", "-j1", "--stdin"], cwd=ROOT, input=query,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")
    sys.stdout.write(run.stdout)
    run.check_returncode()
    check_reports(run.stdout, mapped)


def test():
    sample = "'A.x' depends on axioms: [propext,\n Quot.sound]\n'B.y' does not depend on any axioms\n"
    check_reports(sample, {"A.x", "B.y"})
    for bad in ("", sample * 2, sample.replace("propext", "sorryAx"), sample.replace("A.x", "A.z")):
        try:
            check_reports(bad, {"A.x", "B.y"})
        except ValueError:
            continue
        raise AssertionError("Invalid report accepted")
    print("Report parser tests passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--test", action="store_true")
    mode.add_argument("--scan", action="store_true")
    args = parser.parse_args()
    if args.test:
        test()
        return
    scan()
    mapped = claims()
    check_steps(mapped)
    headline_check(mapped)
    if not args.scan:
        probe(mapped)
        print(f"Verified {len(mapped)} dependency reports. Explicit hypotheses are listed in CLAIM_MAP.tsv.")


if __name__ == "__main__":
    main()
