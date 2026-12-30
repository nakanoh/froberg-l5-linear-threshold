**SELF-CONTAINED / EXPLICIT** for the results specified below.

# Fixed pure powers and a prime-characteristic gap

This is a partial formalization of the L5 manuscript identified in
[formalization.yaml](formalization.yaml). Fröberg's general conjecture and the
full statements of Theorems A and B remain outside the verified scope.

## Exact minimum for one squarefree block

Let K be any field of prime characteristic p. For every nonnegative s, put
$D=p^s$ and $n=(2p-1)D$. In the squarefree monomial basis, the minimum
quotient series after imposing one degree D form is

$$[(1+z)^n(1-z^D)]_+ + z^{pD}.$$

The positive truncation stops at the first nonpositive coefficient.
[Gap.lean](Gap.lean) proves both inequalities in `Froberg.exact_gap`. One
form, the sum of all squarefree degree D monomials, attains the bound
simultaneously in every degree. Every coefficient table has quotient
dimension at least that large. For example, p = 2 and s = 1 give n = 6,
D = 2 and a one-dimensional discrepancy in degree 4.

* `Layer n t` indexes all t-subsets. The matrix entry in row S and column A
  is the coefficient on the set difference S minus A when A is contained
  in S, and zero otherwise. Only degree D entries of the table matter.
  `quotientDim` takes the actual vector-space quotient by the range of
  this matrix, with no relations below D.
* [Nilpotent.lean](Nilpotent.lean) proves that the commuting monomial shifts
  have zero square in positive degree. Their weighted sum has zero p-th
  power. Padding a kernel vector yields an obstruction at input degree
  $(p-1)D$ for every form, even when D is an arbitrary positive integer.
* [Incidence.lean](Incidence.lean) derives constancy on a uniform layer by
  subtracting rows and exchanging points. [Digits.lean](Digits.lean) uses
  Lucas's theorem from Mathlib. Together these give injectivity before the
  middle and nullity one at the middle for the all-ones specialization.
  Complementary transpose gives full row rank afterwards. [Prediction.lean](Prediction.lean)
  proves the truncation point for the signed binomial difference.

## Thresholds and general boxes

Write $S=\sum a_i$, $D=S-k$, $B=\sum\lfloor a_i/2\rfloor$ and
$h_j=[z^j]\prod_i(1+z+\cdots+z^{a_i})$. The caps are positive in the
growth estimates. [BoxBasis.lean](BoxBasis.lean) identifies each coefficient
with the cardinality of its bounded exponent layer. [BoxGrowth.lean](BoxGrowth.lean)
proves duality, unimodality, support, growth and binomial comparisons.

The elementary test of Section 6 checks every $1\le e\le i$ with $2i<k$,
using $d=k-i$, the exact rational X, Y and Q inequalities and the even-k
square condition. [ThresholdBridge.lean](ThresholdBridge.lean) proves the
integer implementation equivalent to these inequalities for all n and k.
The following are the exact first successes **of this test**.

| k | 5 | 6 | 7 | 9 |
|---|---:|---:|---:|---:|
| least n | 17 | 32 | 30 | 47 |

For every $k\ge5$ the union of the elementary domain with $n\ge6k$
strictly enlarges the old domain $n\ge3\lfloor k^2/4\rfloor+2k$.
[Growth.lean](Growth.lean) uses finite rational products and Bernoulli
bounds. [Window.lean](Window.lean) proves the resulting strict inequalities
for the actual Hilbert coefficients in both orientations.
`elementary_window`, `square_slope`, `square_two`, `density_split` and
`column_count` are numerical implications. Their hypotheses are explicit
scalar inequalities. Applying them to generic ranks would require further
proofs of those hypotheses.

## Middle obstruction and deformation

For $k=2m$, the complementary middle matrix uses the coefficient of the
monomial with exponent $a-u-v$ whenever that exponent is nonnegative.
In characteristic two, if $B<m$ and $h_m$ is odd, every such matrix has
zero determinant and rank strictly below $h_m$. [Alternating.lean](Alternating.lean)
pairs inverse permutations. When $k=4$, $S=6$ and $B<2$, the possibilities
for $(n,B,h_2)$ are $(4,1,7)$, $(5,1,11)$ and $(6,0,15)$. The predicted raw
middle coefficient for a single quadratic is zero. [Minors.lean](Minors.lean) exhibits identity
submatrices of sizes 6, 10 and 14 and transports them across permutations
of the variables. Thus in every such box the **maximum middle rank** in
characteristic two is exactly $h_4-1$. This proves the middle-degree
minimum for a single quadratic. The all-degrees result above also applies
to the squarefree case.

[Box.lean](Box.lean) proves that $B<m$ is equivalent to the absence of a
surviving monomial square of degree $2m$. Under $2m\le S$ it constructs
the exponent, the receiving variables of the triangular deformation, a
bounded resulting exponent and uniqueness for that fixed shift.

## Limits and verification

There are no unproved external theorem parameters. There is no formal
identification with the upstream MvPolynomial ideal or its Hilbert function.
The general probability and generic-rank arguments, complete finite minor
certificates, arbitrary additional forms in Theorem A, invertibility after
deformation in Theorem B, and the other classifications in Sections 9–13
are unverified here. The fixed-box gap has no implication of a counterexample
to the general conjecture.

The upstream [problem statement](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/FrobergConjecture.lean)
is background only. The reference and solution modules both import the
checked mathematical development. They expose the same 37 statements
using tactic and term wrappers. Comparator checks their agreement. The
proofs are shared and every local module is replayed separately by
leanchecker. Audit prints the transitive dependencies of each target.

Use Lean and Mathlib v4.36.0, Python 3.11 or later with PyYAML and a Linux
host with working Bubblewrap namespaces. The [workflow](.github/workflows/verify.yml)
includes the Ubuntu 24.04 AppArmor setup. From a clean checkout run

```bash
set -euo pipefail
python3 scripts/manifest.py --check
sha256sum -c SHA256SUMS
python3 scripts/verify.py metadata
mapfile -t modules < <(python3 scripts/verify.py imports)
lake exe cache get "${modules[@]}"
lake --wfail build
lake env lean Audit.lean | tee axioms.log
python3 scripts/verify.py axioms axioms.log
lake env python3 scripts/verify.py leanchecker
lake comparator
```

Copyright 2026 Hirofumi Nakano. Licensed under Apache-2.0.
