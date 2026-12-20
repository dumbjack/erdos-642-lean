#!/usr/bin/env bash
set -euo pipefail

echo "=== Erdős Problem #642 (JSP-000522) — Clean Verification ==="
echo "Toolchain: $(cat lean-toolchain)"

echo ""
echo "[1/4] Fetching prebuilt Mathlib cache..."
lake exe cache get

echo ""
echo "[2/4] Building project..."
lake build

echo ""
echo "[3/4] Running independent kernel check (leanchecker --fresh Erdos642)..."
lake env leanchecker --fresh Erdos642

echo ""
echo "[4/4] Running automated audit (audit.py)..."
python3 audit.py

echo ""
echo "=== Verification complete ==="
