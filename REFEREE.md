# Reviewing the formal theorem

## Meaning of the statement

The two imports of [Challenge.lean](Challenge.lean) supply the ordinary Mathlib definitions. The implication begins with `RiemannHypothesis`. All other hypotheses in the existence statement are the integer range and the defining properties of the witnesses.

| Part of Theorem 1 | Lean expression or argument |
| --- | --- |
| Every integer $k\ge3$ | `∀ k : ℕ, 3 ≤ k → …` |
| Exactly $k-1$ distinct odd primes | A finite set `s` with `s.card = k - 1` and `p.Prime ∧ Odd p` for every member |
| The prescribed factorization | `n := 2^13 * ∏ p ∈ s, p` and `n.primeFactors.card = k` |
| Abundance | `2 * n < ∑ d ∈ n.divisors, d` |
| No representation as a sum of distinct proper divisors | Every finite subset of `n.properDivisors` has sum different from `n` |
| Every proper divisor is deficient | The divisor sum of each such `d` is strictly below `2 * d` |
| Infinitely many primitive weird numbers | `Set.Infinite` applied to the standard weird predicate with no weird proper divisor |

In [RH470.lean](RH470.lean), `scale_subset` scales a hypothetical representation of a divisor by the quotient. The scaling is injective, so the summands stay distinct. The lemma `deficient_divisors` connects the catalogue definition of primitivity to the manuscript. The image under the number of distinct prime factors is unbounded, giving `infinite_family` and `infinite`. The claim leaves open whether any fixed $k$ admits infinitely many such witnesses.

## Where RH enters

[Zeros470](Zeros470.lean) places the nontrivial zeros on the critical line and controls their multiplicities. [Slope470](Slope470.lean), [Riesz470](Riesz470.lean) and [Damped470](Damped470.lean) lead to [VarianceRH470](VarianceRH470.lean). The latter proves `Smooth470.theta_bound`. The bound used in `RH470.restricted` is

$$
\int_1^x (\theta((1+\delta)y)-\theta(y)-\delta y)^2\,dy
\le 202\,\delta x^2(\log x)^2
$$

for $x\ge 10^{13}$, $0<\delta\le10^{-13}$ and $\delta x\ge3$. The earlier conditional reductions described in [Weird470](Weird470.lean) are auxiliary. The final theorem in `RH470` does not assume a variance bound, an explicit formula, a prime-gap conjecture or a prefix supply.

## How the proof covers all lengths

| Range | Construction |
| --- | --- |
| $3\le k\le6$ | Explicit witnesses. See [TinyPrimes470](TinyPrimes470.lean), [Seed470](Seed470.lean) and [Cases470](Cases470.lean). |
| $7\le k\le10$ | The variance bound supplies a final prime in an interval. See [Finish470](Finish470.lean). |
| $k=11,12$ | Adjust an intermediate prime, with an additional preliminary step for 12. See [Tune470](Tune470.lean) and [Cases470](Cases470.lean). |
| $k\ge13$ | A certified five-prime entrance and the general continuation. See [DeficientCountedVariance](DeficientCountedVariance.lean) and [Form470](Form470.lean). |

`RH470.result` splits at 13. The small branch uses `Finite470.finite_lengths`, the large branch `Finite470.large_of_variance`. The formal theorem agrees with Theorem 1. Its derivation groups some finite cases differently and uses a first Riesz mean at real endpoints in the analytic argument.

For $A(y)=\sum_{n\le y}\Lambda(n)(1-n/y)$, the difference used is

$$
\frac{(1+e)A((1+e)y)-A(y)}{e},\qquad e=\frac1{4x}.
$$

For $2\le y\le 2x$ the interval $(y,(1+e)y]$ contains at most one integer. This controls the difference from $\psi(y)$. The proof estimates finite sets of zeros with multiplicity, passes to the limit by Fatou's lemma and removes higher prime powers. The machine-checked claim concerns the stated theorem. It does not certify every intermediate calculation of the article.
