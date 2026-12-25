Verification files for:
  "Signed Monotone Decompositions for Limited-Negation Circuits
   and a Sharper CLIQUE Bound" (v2)
  Uladzislau Artsemyeu (2026)

Contents:
  Check.lean   Lean 4 restatements of all main native library theorems from
               CSLib Frontier PRs #18720, #18730, #19329, #19331, #19452,
               #21589, #22091, and #22139.
  LICENSE.txt  Apache License 2.0 (CSLib Frontier and these ancillary files).
  README.txt   This file.

Pinned merge commits (https://github.com/cslib-community/cslib-frontier):
  PR #18720 (sparse Hamming windows):        a15db70eb3dbdbd81209aa356bdd167322fb7c20
  PR #18730 (colored window sharing):        89ffe5a893cdaa25b14c11461d32cc1dcb72be26
  PR #19329 (signed decomposition):          10c36c36c518a508ee73563021141fda9bb57640
  PR #19331 (exact-budget converse):         e7ef243f4eb5f0125a902bc9365f7ee43c46baee
  PR #19452 (HALF-CLIQUE transfer):          a5b6c90bc12bf68ebcaa5e73917f38ca0dbd7982
  PR #21589 (matching 2^Omega(n) port):      c8ffe606a152a84010219ceeb34f64363e949c0b
  PR #22091 (unconditional HALF-CLIQUE):     56275dc9af2dfaec3cd68f01a9788ea7ecb10de8
  PR #22139 (general CLIQUE negation bound): 1c464e4075611132d1cf137a51fe6af0205f3245

Lean toolchain at 1c464e4075611132d1cf137a51fe6af0205f3245:
  leanprover/lean4:v4.38.0-rc2

Reproduction (all native library theorems, zero external dependencies):
  git clone https://github.com/cslib-community/cslib-frontier.git
  cd cslib-frontier
  git checkout 1c464e4075611132d1cf137a51fe6af0205f3245
  lake build CslibFrontier.Computability.Circuit.Boolean.HalfCliqueMatching \
             CslibFrontier.Computability.Circuit.Boolean.HalfCliqueNegations \
             CslibFrontier.Computability.Circuit.Boolean.SignedMargin \
             CslibFrontier.Computability.Circuit.Boolean.SparseWindow
  lake env lean /path/to/Check.lean
