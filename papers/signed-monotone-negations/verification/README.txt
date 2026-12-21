Verification files for:
  "Signed Monotone Decompositions for Limited-Negation Circuits
   and a Sharper HALF-CLIQUE Bound"
  Uladzislau Artsemyeu (2026)

Contents:
  Check.lean   Lean 4 restatements of the main native library theorems from
               CSLib Frontier PRs #18720, #18730, #19329, #19331, and #19452.
  LICENSE.txt  Apache License 2.0 (CSLib Frontier and these ancillary files).
  README.txt   This file.

Pinned merge commits (https://github.com/cslib-community/cslib-frontier):
  PR #18720 (sparse Hamming windows):     a15db70eb3dbdbd81209aa356bdd167322fb7c20
  PR #18730 (colored window sharing):     89ffe5a893cdaa25b14c11461d32cc1dcb72be26
  PR #19329 (signed decomposition):       10c36c36c518a508ee73563021141fda9bb57640
  PR #19331 (exact-budget converse):      e7ef243f4eb5f0125a902bc9365f7ee43c46baee
  PR #19452 (HALF-CLIQUE transfer):       a5b6c90bc12bf68ebcaa5e73917f38ca0dbd7982

Reproduction (native library theorems):
  git clone https://github.com/cslib-community/cslib-frontier.git
  cd cslib-frontier
  git checkout a5b6c90bc12bf68ebcaa5e73917f38ca0dbd7982
  lake build CslibFrontier.Computability.Circuit.Boolean.HalfCliqueNegations \
             CslibFrontier.Computability.Circuit.Boolean.SignedMargin \
             CslibFrontier.Computability.Circuit.Boolean.SparseWindow
  lake env lean /path/to/Check.lean

Reproduction (optional unconditional HALF-CLIQUE instantiation using shmcg/lifting at 8f2c327):
  python3 comparisons/HalfClique/check.py
