# Primitive weird numbers with a prescribed number of distinct prime factors

Assume the Riemann hypothesis for the Riemann zeta function. For each integer $k\geq 3$ there are $k-1$ distinct odd primes whose product, multiplied by $2^{13}$, is a weird number with exactly $k$ distinct prime factors. Every proper divisor is deficient. **There are therefore infinitely many primitive weird numbers under RH.**

A positive integer is weird if its divisor sum exceeds twice the integer and no subset of its proper divisors sums to the integer. Primitivity means that no proper divisor is weird. The proof varies $k$ to obtain infinitude.

This project formalizes Theorem 1 of the manuscript by Gianluca Amato, Maximilian F. Hasler, Giuseppe Melfi and Maurizio Parton, Hexagon submission `2612.06524`. It addresses the conditional form of [Erdős problem 470(ii)](https://www.erdosproblems.com/470). The unconditional question and the existence of odd weird numbers are outside the claim.

## Read the statement first

[Challenge.lean](Challenge.lean) imports only two Mathlib modules. Its one deliberate `sorry` marks the proposition to compare. [Solution.lean](Solution.lean) proves the same declaration in a separate module, without importing the challenge.

```lean
fun rh => ⟨RH470.expanded rh, RH470.infinite rh⟩
```

The result uses `RiemannHypothesis` as a premise. The reported axioms are `propext`, `Classical.choice` and `Quot.sound`. A second check in [Checks/Verify.lean](Checks/Verify.lean) inhabits the proposition independently elaborated in [Checks/Statement.lean](Checks/Statement.lean). See [the review guide](REFEREE.md) for proof dependencies and differences from the manuscript.

## Reproduce the checks

Use a 64-bit Linux system with Git, Elan, Bash, Python 3.11 or later and sufficient disk space for Lean and Mathlib. The first run downloads the specified toolchain and dependencies. From the project root run

```bash
bash scripts/verify.sh build
```

This checks source digests, retrieves the required Mathlib cache, compiles all local modules and prints the two main axiom reports. To replay all 125 local modules other than the challenge with Lean's kernel, run

```bash
export PATH="$(lean --print-prefix)/bin:$PATH"
bash scripts/verify.sh replay
```

To compare the challenge with the solution using Lake's default isolation and then run the bundled external checkers on the same export, run

```bash
bash scripts/verify.sh compare
```

This last command requires `bubblewrap` and permission to create the namespaces it uses. It uses temporary storage for two exports. The script leaves Lake's isolation settings at their defaults. For the standard Lake workflow one can also run `lake comparator --config comparator.json` in a suitable environment. Palomar runs its own verification and can pin a newer independent checker.

## Versions and credit

Lean `4.35.0` and [Mathlib at `56a005855ea1`](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) are locked in this repository. [SOURCES.md](SOURCES.md) identifies reused code, adaptations, references and original notices.

### Development of the new formalization

The Lean formalization was developed entirely by AI agents through ChatGPT and Codex. Human involvement consisted primarily of research direction, prompting, supervision and partial mathematical review.

Maurizio Parton is listed as the responsible human author and maintainer of the project. He did not write any of the Lean code.

The attribution above covers the new work in this project. The upstream libraries and adapted proofs retain their own authorship and licences as documented in [SOURCES.md](SOURCES.md). The mathematical research and the writing of the manuscript also involved substantial AI contributions.

## Licence

The project is released under the [Apache License 2.0](LICENSE). See [NOTICE](NOTICE) and [SOURCES.md](SOURCES.md) for attribution and third-party notices.
