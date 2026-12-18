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

open scoped Classical in
/-- `Strong` is strong SDP+AIP at level `d` in the convention of Chan and Ng (ECCC TR25-026,
Section 3.2), indexed by patterns of width at most `d`: projection-consistent vectors with a unit
vector at the empty pattern, nonzero only on locally satisfying patterns, orthogonal on patterns
that disagree; and for every pattern with a nonzero vector, integer weights consistent under
projection with total weight one, equal to its indicator on its scope, and nonzero only where the
inner product with its vector is positive. Nonnegativity and the table law for inner products are
extra. -/
example {I J : Type} [Fintype I] (H : I → Finset J) (d : ℕ) :
    Strong H d ↔ ∃ v : Pattern I d → EuclideanSpace ℝ (Pattern I d),
      Marginals v ∧ inner ℝ (v (empty I d)) (v (empty I d)) = 1 ∧
      (∀ i, v i ≠ 0 → Allowed H ∅ (empty I d) i.vars i.bits) ∧
      (∀ i j x, x ∈ i.vars → x ∈ j.vars → i.bits x ≠ j.bits x → inner ℝ (v i) (v j) = 0) ∧
      (∀ i j, 0 ≤ inner ℝ (v i) (v j)) ∧
      (∀ i j i' j', scope (i, j) = scope (i', j') → (∀ x, table x (i, j) = table x (i', j')) →
        inner ℝ (v i) (v j) = inner ℝ (v i') (v j')) ∧
      ∀ a, v a ≠ 0 → ∃ w : Pattern I d → ℤ,
        Marginals w ∧ w (empty I d) = 1 ∧
        (∀ i, i.vars = a.vars → w i = if matchesOn a i.bits then 1 else 0) ∧
        ∀ i, w i ≠ 0 → 0 < inner ℝ (v a) (v i) :=
  Iff.rfl

#print axioms coupled_flow_barrier
