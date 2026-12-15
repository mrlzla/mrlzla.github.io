#!/usr/bin/env bash
# Copyright 2026 Uladzislau Artsemyeu. Apache-2.0.
# Run from the root of the pinned CSLib Frontier checkout after building Separation.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
test -f CslibFrontier/Logics/Propositional/Algebraic/CoupledFlow/Separation.lean
lake env lean --version
echo "Checking Check.lean"
lake env lean "$here/Check.lean" 2>&1 | tee "$tmp/report.txt"
if grep -Eq 'sorryAx|declaration uses .sorry.|[[:space:]]error:' "$tmp/report.txt"; then
    exit 1
fi
grep -Fq "depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/report.txt"
python3 -I -S -O "$here/check.py"
