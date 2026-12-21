/-
Copyright 2026 Uladzislau Artsemyeu. Apache-2.0.

Main theorems of "Tight Deterministic Communication Bounds for Asymmetric Vector XOR Composition"
as proved in CSLib Frontier (PRs #16743 and #16762).
Pinned merge commit: d013caeb3ce452bed1a554358933c6c46cac2e66
Run from the root of the pinned checkout with:
  lake env lean Check.lean
after building UrXorUpperBound and UrXorLowerBound.
-/
import CslibFrontier.Computability.Communication.MultiplexorHalfDuplexXORKRW.UrXorUpperBound
import CslibFrontier.Computability.Communication.MultiplexorHalfDuplexXORKRW.UrXorLowerBound

open Cslib.Communication

/-- Fixed-table bucket protocol upper bound (#16762). -/
example {n : ℕ} (hn : 1 ≤ n) (g : BitString n → BitString n) :
    Protocol.ecomplexity (urXorFuncCompose n g) Set.univ Set.univ ≤
      ((n + (n + 1) / 2 + Nat.clog 2 (2 * n) + 2 : ℕ) : ℕ∞) :=
  ecomplexity_urXorFuncCompose_le hn g

/-- Private-table explicit-rejection multiplexor upper bound (#16762). -/
example (n : ℕ) :
    Protocol.ecomplexity (urXorMux n) Set.univ Set.univ ≤
      ((n + (n + 1) / 2 + Nat.clog 2 (2 * n) + 4 : ℕ) : ℕ∞) :=
  ecomplexity_urXorMux_le n

/-- Zero-overhead transfer from fixed-table to private-table game (#16762). -/
example {n : ℕ} (hn : 1 ≤ n) (g : BitString n → BitString n) :
    Protocol.ecomplexity (urXorFuncCompose n g) Set.univ Set.univ ≤
      Protocol.ecomplexity (urXorMux n) Set.univ Set.univ :=
  ecomplexity_urXorFuncCompose_le_urXorMux hn g

/-- Dense-restriction lower bound for `U_n ⊞ KW_g` (#16743). -/
example {n d : ℕ} (hd : 2 * d + Nat.clog 2 n + 5 ≤ n) :
    ∃ g : BitString n → BitString n,
      ∀ X : Finset (BitString n × BitString n),
        Fintype.card (BitString n × BitString n) ≤ 2 ^ (n - 1) * X.card →
        ((d + 1 : ℕ) : ℕ∞) ≤
          Protocol.ecomplexity (urXorFuncCompose n g) (X : Set _) (X : Set _) :=
  exists_urXorFuncCompose_dense_ecomplexity_ge hd

/-- Unconditional `(3/2)n - O(log n)` lower bound for `U_n ⊞ KW_g` (#16743). -/
example {n : ℕ} (hn : 8 ≤ n) :
    ∃ g : BitString n → BitString n,
      ((n + (n - Nat.clog 2 n - 5) / 2 : ℕ) : ℕ∞) ≤
        Protocol.ecomplexity (urXorFuncCompose n g) Set.univ Set.univ :=
  exists_urXorFuncCompose_ecomplexity_ge hn

/-- Same lower bound transferred to the Boolean universal composition `U_n ⋄_{KRW} KW_G` (#16743). -/
example {n : ℕ} (hn : 8 ≤ n) :
    ∃ g : BitString n → BitString n,
      ((n + (n - Nat.clog 2 n - 5) / 2 : ℕ) : ℕ∞) ≤
        Protocol.ecomplexity (krwURFuncCompose n (urXorScalarFn (by omega : 1 ≤ n) g))
          Set.univ Set.univ :=
  exists_krwURFuncCompose_ecomplexity_ge hn
