/-
Copyright 2026 Uladzislau Artsemyeu. Apache-2.0.

Theorem 1.1 of "Low-Rank Cutting Planes versus Local Exclusion Sharing on Regular Exact Cover"
as proved in CSLib Frontier. Run from the root of the pinned checkout with
`lake env lean Check.lean` after building the `Separation` module.
-/
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Separation

open Cslib.Logic.PL.CoupledFlow

/-- Theorem 1.1, restated in full: for every width `d ≥ 1` there is a cubic exact-cover
instance with an explicit number `Θ(d log d)` of columns that has no exact cover, whose second
semantic Chvátal–Gomory closure is empty, and which survives width-`d` exclusion sharing (also
with the joint-support test of Corollary 4.5), has joint support and has a strong SDP+AIP
solution at level `d`. -/
example (d : ℕ) (hd : 0 < d) :
    ∃ (I J : Type) (_ : Fintype I) (H : I → Finset J),
      Fintype.card I = 39 * (6000000 * d * (Nat.log 2 (2 * (48 * d + 1)) + 2) + 96 * d) ∧
      Cubic H ∧ (¬ ∃ a, Cover H a) ∧ roundCG (roundCG (relaxation H)) = ∅ ∧
        SurvivesConditioning H d ∧ Joint H d ∧ Strong H d :=
  coupled_flow_barrier d hd

/-- The conditioned history of Corollary 4.5 contains the plain exclusion sharing of
Definition 2.1, with polynomial calculus over any field and both moment tests. -/
example {I J : Type} [Fintype I] {H : I → Finset J} {d : ℕ}
    (h : SurvivesConditioning H d) : Survives H d :=
  h.survives

#print axioms coupled_flow_barrier
