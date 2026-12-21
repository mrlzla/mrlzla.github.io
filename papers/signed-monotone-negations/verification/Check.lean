/-
Copyright 2026 Uladzislau Artsemyeu. Apache-2.0.

Main library theorems of
  "Signed Monotone Decompositions for Limited-Negation Circuits
   and a Sharper HALF-CLIQUE Bound"
as proved in CSLib Frontier (PRs #18720, #18730, #19329, #19331, #19452).
Pinned merge commit: a5b6c90bc12bf68ebcaa5e73917f38ca0dbd7982

Note: The unconditional instantiation `halfClique_negations` lives in the
optional external comparison `comparisons/HalfClique/Check.lean` and depends
on Sam McGuire's pinned Walsh development (`shmcg/lifting` at `8f2c327`).
-/
import CslibFrontier.Computability.Circuit.Boolean.SignedTranscript
import CslibFrontier.Computability.Circuit.Boolean.SignedMargin
import CslibFrontier.Computability.Circuit.Boolean.PackedNegations
import CslibFrontier.Computability.Circuit.Boolean.HalfCliqueNegations
import CslibFrontier.Computability.Circuit.Boolean.SparseWindow

open Cslib.Circuits.Boolean.Signed
open Cslib.Circuits.Boolean.MarkovFischer
open Cslib.BitString.Graph Filter Convexity

/-- Theorem 1 (forward direction, #19329): exact signed monotone decomposition. -/
example {n g q s : ℕ} (c : Circuit signature n 1)
    (hq : c.program.cost notCost ≤ q) (hs : c.size + q + 1 ≤ s) :
    ∃ (G : Fin (2 ^ q) → Test n s) (T : Fin (2 ^ q - 1) → Test n s),
      ∀ x, weight (fun i => (G i).val x) =
        weight (fun i => (T i).val x) + (c.eval interpretation x 0).toNat :=
  exists_signed_decomposition c hq hs

/-- Theorem 1 (margin corollary, #19329). -/
example {n s q : ℕ} {Y Z : Finset (BitString n)} (c : Circuit signature n 1)
    (yes : ∀ x ∈ Y, c.eval interpretation x 0 = true)
    (no : ∀ x ∈ Z, c.eval interpretation x 0 = false)
    (hq : c.program.cost notCost ≤ q) (hs : c.size + q + 1 ≤ s) :
    HasMargin Y Z s q :=
  margin_of_separator c yes no hq hs

/-- Theorem 2 (exact-budget converse, #19331). -/
example {n s q : ℕ} (Y Z : Finset (BitString n)) (hs : 1 ≤ s) (h : HasMargin Y Z s q) :
    ∃ c : Circuit signature n 1, c.size ≤ marginSize n s q ∧
      c.program.cost notCost = q ∧ (∀ y ∈ Y, c.eval interpretation y 0 = true) ∧
      (∀ z ∈ Z, c.eval interpretation z 0 = false) :=
  separator_of_margin Y Z hs h

/-- Theorem 3 (finite packed-copy transfer, #19452). -/
example {n l b s q : ℕ} {F : BooleanFunction n} {g : BooleanFunction l}
    (packs : Packs F b g) (zero : g 0 = false)
    (hard : ¬ IsTest (voteCost n s q) g)
    {ι : Type*} [Fintype ι] (p : StdSimplex ℝ ι) (c : ι → Circuit signature n 1)
    (size : ∀ i, (c i).size ≤ s) (neg : ∀ i, (c i).program.cost notCost ≤ q)
    (good : ∀ x, (2 : ℝ) / 3 ≤ ∑ j, p.weights j *
      ((decide ((c j).eval interpretation x 0 = F x)).toNat : ℝ)) :
    b ≤ 6 * (2 ^ q - 1) :=
  not_bound_of_packed packs zero hard p c size neg good

/-- Theorem 3 (conditional HALF-CLIQUE transfer, #19452). -/
example (k : ℕ → ℕ) (hk : ∀ m, k m = m / 2 ∨ k m = (m + 1) / 2)
    (g : ∀ l, BooleanFunction l) {c : ℕ} (hc : 0 < c) (C : ℕ)
    (hard : ∀ᶠ l in atTop, ¬ IsTest (2 ^ (l / c)) (g l))
    (cert : ∀ᶠ l in atTop, ∃ (P B : Type) (instP : Fintype P) (instB : Fintype B),
      @Fintype.card P instP ≤ (l + 1) ^ 3 ∧ @Fintype.card B instB ≤ C ∧
      ∃ (pair : P → B → P → B → Prop) (need : P → B → Fin l → Prop),
        ∀ x, g l x = true ↔ ∃ w : P → B,
          (∀ i j, pair i (w i) j (w j)) ∧ ∀ i u, need i (w i) u → x u = true)
    (A : ℕ) :
    ∃ D : ℕ, ∀ᶠ m in atTop, ∀ {ι : Type*} [Fintype ι] (p : StdSimplex ℝ ι)
      (cir : ι → Circuit signature (edgeCount m) 1) (q : ℕ),
      (∀ i, (cir i).size ≤ (edgeCount m) ^ A) →
      (∀ i, (cir i).program.cost notCost ≤ q) →
      (∀ x, (2 : ℝ) / 3 ≤ ∑ j, p.weights j *
        ((decide ((cir j).eval interpretation x 0 = clique m (k m) x)).toNat : ℝ)) →
      Nat.log 2 (edgeCount m) ≤ q + Nat.log 2 (Nat.log 2 (edgeCount m)) + D :=
  halfClique_of_seed k hk g hc C hard cert A

/-- Theorem 4a (sparse Hamming band, #18720). -/
example {n : ℕ} (c : Circuit signature n 1)
    (hc : Monotone fun x => c.eval interpretation x 0)
    (a d : ℕ) (edge : (min (a + d) (n - a) + 1) ^ d ≤ n) :
    ∃ C : Circuit signature n 1, C.size ≤ n ^ 4 * (128 * (n + 1) ^ 4 + 4 * c.size) ∧
      C.program.cost notCost = 0 ∧
      ∀ x, C.eval interpretation x 0 =
        bandEval false true a (a + d + 1) (fun y => c.eval interpretation y 0) x :=
  exists_sparseBand c hc a d edge

/-- Theorem 4b (colored logarithmic Hamming band, #18730). -/
example {n : ℕ} {c : Circuit signature n 1}
    (hc : Monotone fun x => c.eval interpretation x 0)
    (a d : ℕ) (hb : a + d ≤ Nat.log 2 n) :
    ∃ C : Circuit signature n 1,
      C.size ≤ (n + 1) * n ^ 7 * ((n + 1) * (128 * (n + 1) ^ 4 + 4 * c.size) + 2) + 1 ∧
      C.program.cost notCost = 0 ∧
      ∀ x, C.eval interpretation x 0 =
        bandEval false true a (a + d + 1) (fun y => c.eval interpretation y 0) x :=
  Color.exists_logBand hc a d hb
