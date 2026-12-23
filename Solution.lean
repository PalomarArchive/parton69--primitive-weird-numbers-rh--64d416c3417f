module

public import Mathlib.NumberTheory.FactorisationProperties
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import RH470

public section

set_option autoImplicit false

/-- Under RH, for each k ≥ 3 there is a weird number with k distinct prime factors,
    of the form 2^13 times k-1 distinct odd primes, with all proper divisors deficient.
    In particular there are infinitely many primitive weird numbers. -/
theorem Palomar470.main_result :
  RiemannHypothesis →
    (∀ k : ℕ, 3 ≤ k →
      ∃ s : Finset ℕ, s.card = k - 1 ∧ (∀ p ∈ s, p.Prime ∧ Odd p) ∧
        let n := 2^13 * ∏ p ∈ s, p
        0 < n ∧ n.primeFactors.card = k ∧
        2 * n < ∑ d ∈ n.divisors, d ∧
        (∀ a : Finset ℕ, a ⊆ n.properDivisors → (∑ d ∈ a, d) ≠ n) ∧
        (∀ d ∈ n.properDivisors, (∑ i ∈ d.divisors, i) < 2 * d)) ∧
    Set.Infinite {n : ℕ | n.Weird ∧ ∀ d ∈ n.properDivisors, ¬d.Weird} :=
  fun rh => ⟨RH470.expanded rh, RH470.infinite rh⟩

#print axioms Palomar470.main_result
