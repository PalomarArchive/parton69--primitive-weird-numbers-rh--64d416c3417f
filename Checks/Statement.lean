module

public import Mathlib.NumberTheory.FactorisationProperties
public import Mathlib.NumberTheory.LSeries.RiemannZeta

@[expose] public section

/-! A statement file for reviewers. The only imports above are from Mathlib.
There is no dependency here on the proof, the catalogue, or a local definition. -/
set_option autoImplicit false
namespace Review470

def Claim : Prop :=
  RiemannHypothesis →
    (∀ k : ℕ, 3 ≤ k →
      ∃ s : Finset ℕ, s.card = k - 1 ∧ (∀ p ∈ s, p.Prime ∧ Odd p) ∧
        let n := 2^13 * ∏ p ∈ s, p
        0 < n ∧ n.primeFactors.card = k ∧
        2 * n < ∑ d ∈ n.divisors, d ∧
        (∀ a : Finset ℕ, a ⊆ n.properDivisors → (∑ d ∈ a, d) ≠ n) ∧
        (∀ d ∈ n.properDivisors, (∑ i ∈ d.divisors, i) < 2 * d)) ∧
    Set.Infinite {n : ℕ | n.Weird ∧ ∀ d ∈ n.properDivisors, ¬d.Weird}

#print RiemannHypothesis
#print Nat.Weird
#print Nat.Pseudoperfect
#print Review470.Claim
end Review470
