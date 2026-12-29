# Every distinct friend of 10 exceeds 10⁸⁰

Let σ(n) be the sum of the positive divisors of n. For every positive integer
n different from 10, the equation **5σ(n) = 9n implies n > 10⁸⁰**. In
particular, 10 is the only integer in the inclusive range from 1 through
10⁸⁰ with the abundancy index of 10. The proof places no restriction on the
number of distinct prime divisors.

**Scope.** The existence of a larger friend is left open. This development
does not establish the unbounded statement `SolitaryNumber.IsSolitary 10`,
and it makes no improvement to the known bounds on the number of distinct
prime factors.

## Compared statements

All three results are in `Solution.lean` under the namespace `SolitaryNumber`.
The same types appear in `Challenge.lean`. The three views expose both the
arithmetic certificate and its exact interpretation as a bounded question.

| Declaration | Quantified claim |
| --- | --- |
| `sigma_ten_bound` | For every n > 0 with n ≠ 10 and 5σ(n) = 9n, one has 10⁸⁰ < n. |
| `friendly_ten_gt` | For every n with `Friendly n 10` and n ≠ 10, one has 10⁸⁰ < n. |
| `is_ten_solitary_up_to` | 10 is positive, and every m ≤ 10⁸⁰ with `Friendly m 10` equals 10. |

### Source alignment

The [pinned Formal Conjectures file](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/SolitaryNumber.lean#L52)
is `FormalConjectures/Wikipedia/SolitaryNumber.lean`.

| Check | Value |
| --- | --- |
| Commit | `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63` |
| Git blob | `4839a096a710b68500a522887c3fa0c4dca1f3ee` |
| SHA256 of 2,038 bytes | `b7fd25c1474363582c7278e94eda1818a0735f4c557458c596e624d5aae87da0` |
| Type on line 52 | `theorem is_ten_solitary : IsSolitary 10` |

Both modules reproduce the upstream definition block for `Friendly` and
`IsSolitary` byte for byte. This includes positivity, argument order and the
cross-multiplied equation σ(m)n = σ(n)m. The local imports provide the
Mathlib definitions directly. The editorial attributes and open declarations
from the source file are omitted. The last compared claim inserts exactly
the restriction m ≤ 10⁸⁰ into the expansion of the upstream type. In
particular, no declaration bearing the upstream theorem name is asserted.

### Comparison with earlier computations

[Filip Fifka, Corollary 9.1, arXiv:2611.28126v1](https://arxiv.org/abs/2611.28126v1)
gives n > 10³⁸. The cutoff here is larger by **10⁴²**. The proof uses
neither that corollary nor the preprint's lower bound of eleven distinct
prime divisors. [Caio Comitre Rossi's project](https://github.com/caioross/solitary10)
reports a conditional computation through 10³² and a run at 10⁴⁵ for
exactly ten distinct prime divisors. At the reviewed README blob
`80d47f27a960d0c08b6f8d9469793bba4292377c`, the sweep across all relevant
counts at 10⁴⁵ was planned. The arithmetic factor relative to 10⁴⁵ is
10³⁵, with that difference in scope. These are comparisons with the
identified records. They do not assert priority. Results on approximation
or the existence of particular factors measure different properties.

## Why the finite proof covers every candidate

1. **Shape.** In `Solitary/Shape.lean`, scaling each divisor of d by k
   embeds those scaled divisors in the divisors of dk. For k > 1 the image
   misses 1, so σ(d)k < σ(dk). The equation forces 5 to divide n.
   An even solution would be divisible by 10, whose divisor sum is 18.
   Strict increase then forces n = 10. For an odd solution all divisors and
   their sum are odd. The divisor count is therefore odd, so every prime
   exponent is even.
2. **Excluding 3.** If 3 divides n, then 3² and 5² divide it. Both
   3⁴·5² and 3²·5⁴ have index greater than 9/5. Only exponents two and
   two remain. Since σ(3²) = 13, the product formula forces 13 to divide
   9n and hence n. The divisor 3²·5²·13² again has excessive index.
   The three inequalities are `excess34`, `excess54` and `excess13`.
3. **Remainder.** A path records the product d of full prime powers and
   a = σ(d). Write n = dr with d and r coprime. The remainder is a square
   indivisible by 3, with dr ≤ 10⁸⁰ and 5aσ(r) = 9dr.
   Reducing the fraction 5a/(9d) shows that m = 5a/gcd(5a,9d) divides r.
   `Solitary.Closed d a` states that no such r exists. Its root is
   `Solitary.Certificate.row1 : Solitary.Closed 1 1`.
4. **Complete splitting.** With m = pᶠu and p coprime to u, extract the
   whole power pᵉ from r, leaving t. The lemmas in `Solitary/Square.lean`
   give e even, e ≥ f, u dividing t, t square and p coprime to t.
   Thus dpᵉu ≤ 10⁸⁰. The child data are dpᵉ and
   a(pᵉ⁺¹ − 1)/(p − 1). Full extraction ensures that multiplicativity
   applies. `step` covers the current even exponent and the tail starting
   two higher. `stop` requires a strict overflow at the next exponent.
   Omitting a feasible endpoint leaves a required proof missing.
5. **Primality and evaluation.** `Solitary/PrimesCore.lean` proves the
   correctness of modular exponentiation by hexadecimal digits. Each
   Lucas certificate accounts for all factors of p − 1 by a product of
   already certified primes, proves the full-power residue, and excludes
   residue one at each reduced exponent. Mathlib's Lucas criterion then
   gives primality. There are 348 such proofs in `Primes.lean`, plus the
   base prime 2. Closed arithmetic is checked by kernel reduction.

The tree has maximum depth 10 with the root at depth zero. Its 4,663
instructions include 3,442 terminal rows. The five `Trace` modules give
one theorem per original row, numbered from 1. The generator reads in
preorder and emits children before parents. Its output can be checked
without executing any search code.

| Rule | Rows | Reason for closure or coverage |
| --- | ---: | --- |
| `split` | 1,221 | Check every feasible even exponent, including the empty range. |
| `basic` | 2,530 | A common factor with d, or dm above the cutoff, is impossible. |
| `three` | 291 | The required divisor would force 3 to divide r. |
| `lift0` | 387 | Odd valuations in a divisor of a square force extra prime factors. Multiply them in sequence until the bound is exceeded. |
| `excess` | 234 | The inequality 5a > 9d contradicts σ(r) ≥ r. |

The [original proof](audit/friend10/proof.md), [certificate](audit/friend10/certificate.json)
and three original checking scripts are preserved byte for byte.
[The selected audit entry](audit/checked-entry.json) describes the input
stage, before Lean was run. The Lean proof relies only on its own imports
and kernel-checked terms. It neither reads JSON at build time nor assumes
the correctness of a Python program. No theorem about the implementation
of a Python interpreter or the reliability of the original search is claimed.

## Reproduction

Use Lean 4.36.0 and Mathlib v4.36.0 at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Lake's manifest pins the
transitive dependencies. The auxiliary checks use Python 3.11 or later
with PyYAML and jsonschema. Start in the directory containing this README.

```bash
sha256sum -c SHA256SUMS
python3 scripts/check.py
python3 scripts/inputs.py
python3 -B audit/friend10/verify.py
python3 -B audit/friend10/crosscheck.py
python3 -B audit/friend10/tamper.py
python3 scripts/primes.py --check
python3 scripts/tree.py --check
lake exe cache get Mathlib.NumberTheory.ArithmeticFunction.Misc Mathlib.NumberTheory.LucasPrimality Mathlib.Data.ZMod.Basic
lake --wfail build
lake --wfail build Audit
lake build Challenge
lake env python3 scripts/replay.py
lake env python3 scripts/negative.py
lake comparator
```

The default build contains the proof library and `Solution`. `Audit` imports
that solution. The separately built `Challenge` deliberately has three
statement holes and produces three expected warnings. Its declarations
are never imported by the proofs. The two generators write Lean sources
when run without `--check`. To repeat the full source comparison, pass the
supplied archive and the pinned raw upstream file as `--archive` and
`--upstream` arguments to `scripts/inputs.py`.

## Verification record

| Evidence | Outcome |
| --- | --- |
| [Source checks](logs/inputs.log) and [dependency pins](logs/versions.log) | Input 274,724 bytes, SHA256 `ba7397012b73e3365d248c63d22851eba588610e046babe8f1109b886d3eb651`. All five audit files matched. |
| [Proof build](logs/build.log), [audit build](logs/audit-build.log), [statement build](logs/challenge.log) | Clean proof build with warnings fatal. The only separate statement warnings are the intended holes. |
| [Module replay and dependency report](logs/replay.log) | 13/13 modules. Each result depends on exactly `propext`, `Classical.choice` and `Quot.sound`. |
| [Arithmetic and rendering](logs/certificate.log) | Both original computations passed, 36/36 corruptions rejected, generated Lean matched. |
| [Lean negative tests](logs/negative.log) | Both controls succeeded. All nine mutations were rejected, including a skipped endpoint and a false prime witness. |
| [Sandbox attempt](logs/sandbox.log) | Bubblewrap failed at startup with `Can't create file /root: Read-only file system`. No sandboxed verdict was obtained locally. |
| [Local comparison](logs/comparator.log) | All three statements accepted by Lean with the sandbox explicitly disabled. |
| [Additional independent kernel](logs/conron.log) | The same results accepted by con-ron in verified mode and by Lean, also without isolation. |

The local fallback used `lake comparator --inadvisably-no-sandbox` on the
reviewed project. The additional check used
`python3 scripts/conron.py --inadvisably-no-sandbox` with a temporary
configuration that adds the bundled checker. The distributed configuration
has only the four required keys. The fallback provides no process isolation.
[GitHub Actions](.github/workflows/verify.yml) uses the ordinary sandboxed
Comparator with no fallback. No remote CI or registry review was performed.

## Provenance and licence

The project owner supplied the audit, target and verification requirements.
OpenAI Codex agents wrote the Lean development, translators, tests and
documentation. See [formalization.yaml](formalization.yaml) for the source
relationships and production record. The project is distributed under
[Apache-2.0](LICENSE). The predicate definitions retain the Formal
Conjectures authors' notice. The included
[v0.4 schema](audit/v0.4.schema.json) is from
[mathlib-initiative/formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml/blob/main/schema/v0.4.schema.json),
Git blob `19f4a46a1bc0e4798dca7bcb7ed57281b1c8c996`, under Apache-2.0.
