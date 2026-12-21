Verification files for:
  "Tight Deterministic Communication Bounds for Asymmetric Vector XOR Composition"
  Uladzislau Artsemyeu (2026)

Contents:
  Check.lean   Lean 4 restatements of the main theorems from CSLib Frontier
               PRs #16743 and #16762.
  LICENSE.txt  Apache License 2.0 (CSLib Frontier and these ancillary files).
  README.txt   This file.

Pinned repository commits (https://github.com/cslib-community/cslib-frontier):
  PR #16743 (lower bound): 73ab09d8e5caec37bb0dc95a0e15cf4141961ba1
  PR #16762 (upper bound): d013caeb3ce452bed1a554358933c6c46cac2e66

Modules:
  CslibFrontier/Computability/Communication/MultiplexorHalfDuplexXORKRW/XORKRW.lean
  CslibFrontier/Computability/Communication/MultiplexorHalfDuplexXORKRW/UrXorLowerBound.lean
  CslibFrontier/Computability/Communication/MultiplexorHalfDuplexXORKRW/UrXorUpperBound.lean

Reproduction:
  git clone https://github.com/cslib-community/cslib-frontier.git
  cd cslib-frontier
  git checkout d013caeb3ce452bed1a554358933c6c46cac2e66
  lake build CslibFrontier.Computability.Communication.MultiplexorHalfDuplexXORKRW.UrXorUpperBound \
             CslibFrontier.Computability.Communication.MultiplexorHalfDuplexXORKRW.UrXorLowerBound
  lake env lean /path/to/Check.lean
