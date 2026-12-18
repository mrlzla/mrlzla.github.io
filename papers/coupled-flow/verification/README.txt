Low-Rank Cutting Planes versus Local Exclusion Sharing on Regular Exact Cover
Uladzislau Artsemyeu

Reproduction

Install Git, Bash, Python 3.9 or later and Lean via elan. The pinned checkout
selects leanprover/lean4:v4.37.0-rc2. Set ART to the absolute path containing
this README and run the following in a fresh directory.

  git clone https://github.com/cslib-community/cslib-frontier.git frontier
  cd frontier
  git fetch origin pull/17249/head
  git checkout --detach 83ccafcf0fda60a6310ad5b47767b9b2cca6d5c2
  lake exe cache get
  lake build CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Separation
  bash "$ART/verify.sh"

The cache command is optional. Allow ample disk space for the dependencies.
The verification script only reads the checkout.

Check.lean restates Theorem 1.1 in full and proves it with the library theorem
coupled_flow_barrier. It also derives the plain exclusion sharing of
Definition 2.1 from the conditioned version of Corollary 4.5, and unfolds the
predicate Strong clause by clause. The script fails
on any error or sorry and requires the printed axiom dependencies to be
exactly propext, Classical.choice and Quot.sound.

The formal theorem covers the binary encoding, the port gadget, the count of
columns, the local interpretation, survival with conditioning, joint support,
strong SDP+AIP at level d (Proposition 2.3, as the predicate Strong) and the
two rounds of cuts, for every d >= 1. It uses its own sparse graph with a
total edge bound in place of the degree bound of Lemma 3.1. The
Chvatal-Gomory closure is the semantic closure on real points. Strong follows
the definition of strong SDP+AIP in Section 3.2 of Chan and Ng (ECCC TR25-026)
and adds nonnegativity and consistency of inner products; the comparison with
that definition is by reading, not formal.

Run the standalone finite checks with

  python3 -I -S -O "$ART/check.py"

The cycle checks use k=2, q=3. Expected counts are 28,530 legal local stars,
64 switch and defect configurations, and two full regularizations with
9,592 base rows and 374,088 columns each. These finite checks concern the
encoding only. No search for large graphs or hard instances is required.

The ancillary code is provided under Apache-2.0. LICENSE.txt and NOTICE.txt
are from the pinned Frontier repository. The manuscript license is separate.
