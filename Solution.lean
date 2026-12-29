module

public import Solitary.Trace5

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
  obtain ⟨hs, h3⟩ := Solitary.shape hn hne he
  apply Nat.lt_of_not_ge
  intro hb
  exact Solitary.Certificate.row1 n (by decide) hn hs h3 (Nat.coprime_one_left n)
    (by simpa only [Nat.one_mul, Solitary.cap] using hb)
    (by simpa only [Nat.mul_one] using he)

/-- Every distinct friend of ten exceeds the cutoff. -/
theorem friendly_ten_gt (n : ℕ) (hf : Friendly n 10) (hne : n ≠ 10) :
    10 ^ 80 < n := by
  obtain ⟨hn, _, he⟩ := hf
  rw [Solitary.sigma10] at he
  apply sigma_ten_bound n hn hne
  omega

/-- Solitariness with the comparison variable restricted to the proven range. -/
theorem is_ten_solitary_up_to :
    0 < (10 : ℕ) ∧ ∀ m, m ≤ 10 ^ 80 → Friendly m 10 → m = 10 := by
  refine ⟨by decide, ?_⟩
  intro m hm hf
  exact Classical.byContradiction fun h => (Nat.not_lt_of_ge hm) (friendly_ten_gt m hf h)

end SolitaryNumber
