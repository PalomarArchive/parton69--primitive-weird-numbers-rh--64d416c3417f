module

public import DeficientEllipticClose

@[expose] public section

/-!
Counted infinitude for the literal five-prime entrance under the
prime-only variance estimate.
-/

namespace DeficientLiteralEntrance

open DeficientExceptional DeficientTunedLists

theorem certified_entrance : FivePrimeEntrance primes X :=
  entrance_certificate p1_prime p2_prime p3_prime p4_prime p5_prime

theorem counted_and_infinite_of_restricted_variance (hVar : RestrictedVariance202) :
    (∀ k : ℕ, 13 ≤ k → ∃ m : ℕ, Erdos470.PrimitiveWeird m ∧ m.primeFactors.card = k) ∧
    Set.Infinite Erdos470.PrimitiveWeird :=
  ⟨fun _ hk => DeficientPrimeCount.primitiveWeird_with_count_of_restricted_variance certified_entrance hVar hk,
    DeficientPrimeCount.infinite_primitiveWeird_of_restricted_variance certified_entrance hVar⟩

theorem counted_and_infinite_of_variance (hVar : PrimeOnlyVariance202) :
    (∀ k : ℕ, 13 ≤ k → ∃ m : ℕ, Erdos470.PrimitiveWeird m ∧ m.primeFactors.card = k) ∧
    Set.Infinite Erdos470.PrimitiveWeird :=
  counted_and_infinite_of_restricted_variance hVar.restrict

#print axioms certified_entrance
#print axioms counted_and_infinite_of_variance

end DeficientLiteralEntrance
