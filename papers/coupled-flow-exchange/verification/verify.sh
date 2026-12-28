#!/usr/bin/env bash
# Copyright 2026 Uladzislau Artsemyeu. Apache-2.0.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
file=CslibFrontier/Logics/Propositional/Algebraic/CoupledFlow/Exchange.lean
cmp "$file" "$here/Exchange.lean"
tree=$(git write-tree)
test "$tree" = 5a649ecb7a4474349fc767b132871c96e2128482 || {
  echo "Expected the source tree of commit 48f56e6908e34a495b7fdc18f05d1acfb3ef8e51" >&2
  exit 1
}
git diff --quiet --exit-code
lake env lean --version
scripts/build.sh CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Exchange --wfail --iofail
lake env lean "$here/Check.lean" 2>&1 | tee "$tmp/report.txt"
for t in Survives.exchange_size exchange_iff_no_cover coupled_flow_exchange; do
    grep -Fxq "'Cslib.Logic.PL.CoupledFlow.$t' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/report.txt"
done
if grep -E 'sorryAx|warning:|error:' "$tmp/report.txt"; then exit 1; fi
echo 'All three statements and axiom checks passed.'
