Hybrid Clause Exchange on Regular Exact Cover
Uladzislau Artsemyeu

The ancillary code is under Apache-2.0. LICENSE.txt and NOTICE.txt are from
the pinned CSLib Frontier repository. The manuscript license is separate.

Reproduction from a fresh checkout requires Git, Bash, elan and network access
for dependencies. Allow ample disk space. Set ART to the absolute path of this
anc directory, then run in an empty working directory:

  git clone --no-checkout https://github.com/cslib-community/cslib-frontier.git frontier
  cd frontier
  git checkout --detach 48f56e6908e34a495b7fdc18f05d1acfb3ef8e51
  bash "$ART/verify.sh"

The pinned revision is the merged commit of PR #23478 on main:
https://github.com/cslib-community/cslib-frontier/commit/48f56e6908e34a495b7fdc18f05d1acfb3ef8e51

The checkout selects Lean 4.38.0-rc2. The script compares the included
Exchange.lean with the library file, checks the Git tree, builds the module
and checks Check.lean. It requires the three named declarations to use only
propext, Classical.choice and Quot.sound. The snapshot of Exchange.lean is
included to permit reading the proof without fetching the full repository.
Use the module in the checkout for compilation.

The formal statements concern the Exchange model specified in the paper.
The comparison with Li's flat and hybrid syntax is mathematical, not a Lean
translation. No assumption of Li's size theorem enters the checked proofs.
The construction and the semantic Chvatal-Gomory upper bound are imported
from CoupledFlow.Separation in the same pinned revision.
