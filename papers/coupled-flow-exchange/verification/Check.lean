/-
Copyright 2026 Uladzislau Artsemyeu. Apache-2.0.
Independent statement checks for "Hybrid Clause Exchange on Regular Exact Cover".
Pinned merge commit: 48f56e6908e34a495b7fdc18f05d1acfb3ef8e51 (PR #23478).
-/
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Exchange

open Cslib.Logic.PL.CoupledFlow Finset

-- The cost lower bound for all surviving regular exact-cover instances.
example {I J : Type} [Fintype I] {H : I → Finset J} {d r s : ℕ}
    (survival : Survives H d) (hw : ∀ j, #(incidentAt H j) ≤ d) (hd : 4 * r ≤ d)
    (proof : Exchange H ∅ ∅ s) :
    Real.exp ((r : ℝ) ^ 2 / (2 * Fintype.card I)) ≤ s :=
  survival.exchange_size hw hd proof

-- Refutations actually exist on each unsatisfiable instance.
example {I J : Type} [Fintype I] {H : I → Finset J} :
    (∃ s, Exchange H ∅ ∅ s) ↔ ¬ ∃ x, Cover H x :=
  exchange_iff_no_cover

-- The coupled-flow family, including the explicit constant in the exponent.
example (r : ℕ) :
    ∃ (I J : Type) (_ : Fintype I) (H : I → Finset J),
      r ≤ Fintype.card I ∧ Cubic H ∧ (¬ ∃ x, Cover H x) ∧
      roundCG (roundCG (relaxation H)) = ∅ ∧ (∃ s, Exchange H ∅ ∅ s) ∧
      ∀ s, Exchange H ∅ ∅ s →
        Real.exp ((Fintype.card I : ℝ) /
          (2 * (10 ^ 9 * ((Nat.log 2 (Fintype.card I) : ℝ) + 2)) ^ 2)) ≤ s :=
  coupled_flow_exchange r

#print axioms Survives.exchange_size
#print axioms exchange_iff_no_cover
#print axioms coupled_flow_exchange
