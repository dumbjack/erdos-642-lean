#!/usr/bin/env python3
"""Automated soundness and packaging audit for dumbjack/erdos-642-lean (JSP-000522)."""

from __future__ import annotations

import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
FORBIDDEN_PATTERNS = {
    "sorry": re.compile(r"\bsorry\b"),
    "admit": re.compile(r"\badmit\b"),
    "axiom": re.compile(r"\baxiom\b"),
    "unsafe": re.compile(r"\bunsafe\b"),
    "implemented_by": re.compile(r"\bimplemented_by\b"),
    "extern": re.compile(r"\bextern\b"),
    "native_decide": re.compile(r"\bnative_decide\b"),
}

EXPECTED_TARGET_DEF = (
    "def TargetStatement : Prop :=\n"
    "  ¬ ((fun n : ℕ => (maxEdges n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)))"
)
EXPECTED_MAX_EDGES_DEF = (
    "noncomputable def maxEdges (n : ℕ) : ℕ :=\n"
    "  (Finset.univ.filter fun G : SimpleGraph (Fin n) => CyclesHaveMoreVerticesThanChords G).sup\n"
    "    fun G => G.edgeSet.ncard"
)
EXPECTED_CYCLES_DEF = (
    "def CyclesHaveMoreVerticesThanChords {V : Type*} (G : SimpleGraph V) : Prop :=\n"
    "  ∀ (v : V) (c : G.Walk v v), c.IsCycle → {e : Sym2 V | c.IsChord e}.ncard < c.length"
)


def strip_lean_comments_and_strings(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if in_string:
            if ch == "\\" and nxt:
                i += 2
            elif ch == '"':
                in_string = False
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue

        if ch == '"':
            in_string = True
            i += 1
            continue

        out.append(ch)
        i += 1

    return "".join(out)


def lean_source_files() -> list[pathlib.Path]:
    files = [ROOT / p for p in ("Targets.lean", "Erdos642.lean", "Main.lean") if (ROOT / p).is_file()]
    pkg_dir = ROOT / "Erdos642"
    if pkg_dir.is_dir():
        files.extend(sorted(pkg_dir.rglob("*.lean")))
    return files


def check_forbidden_tokens(files: list[pathlib.Path]) -> list[str]:
    failures: list[str] = []
    for path in files:
        rel = path.relative_to(ROOT)
        code = strip_lean_comments_and_strings(path.read_text(encoding="utf-8"))
        for lineno, line in enumerate(code.splitlines(), start=1):
            for name, pattern in FORBIDDEN_PATTERNS.items():
                if pattern.search(line):
                    failures.append(f"{rel}:{lineno}: forbidden token '{name}'")
    return failures


def check_target_statement() -> list[str]:
    failures: list[str] = []
    targets_path = ROOT / "Targets.lean"
    if not targets_path.is_file():
        return ["Targets.lean is missing"]
    targets_text = targets_path.read_text(encoding="utf-8")
    for label, snippet in (
        ("CyclesHaveMoreVerticesThanChords", EXPECTED_CYCLES_DEF),
        ("maxEdges", EXPECTED_MAX_EDGES_DEF),
        ("TargetStatement", EXPECTED_TARGET_DEF),
    ):
        if snippet not in targets_text:
            failures.append(f"Targets.lean: exact definition mismatch for '{label}'")

    main_path = ROOT / "Main.lean"
    if not main_path.is_file():
        failures.append("Main.lean is missing")
    else:
        main_code = strip_lean_comments_and_strings(main_path.read_text(encoding="utf-8"))
        if "Erdos642.erdos_642_disproof" not in main_code:
            failures.append("Main.lean: missing reference to Erdos642.erdos_642_disproof")
        if "Targets.TargetStatement" not in main_code and "Erdos642.TargetStatement" not in main_code:
            failures.append("Main.lean: missing TargetStatement type annotation check")
    return failures


def run_cmd(cmd: list[str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run(cmd, cwd=ROOT, text=True, capture_output=True, check=False)


def check_lake_build() -> tuple[list[str], str]:
    proc = run_cmd(["lake", "build"])
    combined = (proc.stdout or "") + (proc.stderr or "")
    failures: list[str] = []
    if proc.returncode != 0:
        failures.append(f"`lake build` failed with exit code {proc.returncode}")
    for line in combined.splitlines():
        if re.search(r"\berror\b", line, re.IGNORECASE) or re.search(r"\bwarning\b", line, re.IGNORECASE):
            failures.append(f"lake build diagnostic: {line.strip()}")
    return failures, combined


def check_axioms(build_output: str) -> list[str]:
    proc = run_cmd(["lake", "env", "lean", "Main.lean"])
    combined = (proc.stdout or "") + (proc.stderr or "")
    if proc.returncode != 0:
        return [f"`lake env lean Main.lean` failed with exit code {proc.returncode}"]

    source = combined if "depends on axioms:" in combined else build_output
    match = re.search(
        r"'Erdos642\.erdos_642_disproof'\s+depends on axioms:\s*\[([^\]]*)\]",
        source,
    )
    if not match:
        return ["Could not find '#print axioms Erdos642.erdos_642_disproof' output"]

    raw_items = [item.strip() for item in match.group(1).split(",") if item.strip()]
    used = set(raw_items)
    disallowed = used - ALLOWED_AXIOMS
    if disallowed:
        return [f"Disallowed axioms used: {sorted(disallowed)} (full set: {sorted(used)})"]
    print(f"[PASS] axioms strictly ⊆ {sorted(ALLOWED_AXIOMS)}: {sorted(used)}")
    return []


def check_leanchecker() -> list[str]:
    proc = run_cmd(["lake", "env", "leanchecker", "--fresh", "Erdos642"])
    if proc.returncode != 0:
        tail = ((proc.stdout or "") + (proc.stderr or "")).strip()[-500:]
        return [f"`lake env leanchecker --fresh Erdos642` failed (exit {proc.returncode}): {tail}"]
    return []


def main() -> int:
    all_failures: list[str] = []
    files = lean_source_files()
    print(f"Auditing {len(files)} Lean file(s)...")

    token_failures = check_forbidden_tokens(files)
    if token_failures:
        all_failures.extend(token_failures)
    else:
        print("[PASS] 0 forbidden tokens")

    target_failures = check_target_statement()
    if target_failures:
        all_failures.extend(target_failures)
    else:
        print("[PASS] exact Targets.TargetStatement match verified")

    build_failures, build_out = check_lake_build()
    if build_failures:
        all_failures.extend(build_failures)
    else:
        print("[PASS] lake build succeeded with 0 errors and 0 warnings")

    if not build_failures:
        axiom_failures = check_axioms(build_out)
        if axiom_failures:
            all_failures.extend(axiom_failures)

        lc_failures = check_leanchecker()
        if lc_failures:
            all_failures.extend(lc_failures)
        else:
            print("[PASS] lake env leanchecker --fresh Erdos642 exited 0")

    if all_failures:
        print("\nAUDIT FAILED:")
        for item in all_failures:
            print(f"  - {item}")
        return 1

    print("\nAUDIT PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
