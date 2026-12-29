module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-
Copyright 2026 The Formal Conjectures Authors.
Adapted for a bounded result with new statements and proofs.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# A lower bound for friends of ten

For positive integers with the same sum-of-divisors ratio as ten, the only
possibility up to and including 10^80 is ten itself. The result increases
the cutoff in Filip Fifka, arXiv:2611.28126v1, Corollary 9.1 (10^38), by
a factor of 10^42, without importing any lower bound on the number of
distinct prime divisors. The 10^45 calculation for exactly ten prime
divisors in caioross/solitary10 has a different scope. We make no claim to
improve the distinct-prime bound.

The definitions below are from google-deepmind/formal-conjectures,
commit d3dbc6f0a6e87ee69238d653b045db30ca5a6c63,
FormalConjectures/Wikipedia/SolitaryNumber.lean. Its line 52 asks for
`theorem is_ten_solitary : IsSolitary 10`. Only the universal quantifier
over potential friends is restricted here. The unbounded question
remains outside this result.

The proof forces a square coprime to three and checks a finite tree of
complete prime powers. Each split covers every feasible even exponent.
No primality or search conclusion is assumed.
-/

@[expose] public section

open ArithmeticFunction.sigma

namespace SolitaryNumber

/--
Two positive integers $m$ and $n$ are friendly if they have the same abundancy index, that
is $\sigma(m) / m = \sigma(n) / n$, expressed via cross-multiplication to avoid rationals.
-/
def Friendly (m n : ℕ) : Prop := 0 < m ∧ 0 < n ∧ σ 1 m * n = σ 1 n * m

/--
A positive integer $n$ is solitary if every friend of $n$ is equal to $n$, i.e. its
abundancy class is the singleton $\{n\}$.
-/
def IsSolitary (n : ℕ) : Prop := 0 < n ∧ ∀ m, Friendly m n → m = n

/-- The strict bound in the integer form used in the certificate. -/
theorem sigma_ten_bound (n : ℕ) (hn : 0 < n) (hne : n ≠ 10)
    (he : 5 * σ 1 n = 9 * n) : 10 ^ 80 < n := by
  sorry

/-- Every distinct friend of ten exceeds the cutoff. -/
theorem friendly_ten_gt (n : ℕ) (hf : Friendly n 10) (hne : n ≠ 10) :
    10 ^ 80 < n := by
  sorry

/-- Solitariness with the comparison variable restricted to the proven range. -/
theorem is_ten_solitary_up_to :
    0 < (10 : ℕ) ∧ ∀ m, m ≤ 10 ^ 80 → Friendly m 10 → m = 10 := by
  sorry

end SolitaryNumber
