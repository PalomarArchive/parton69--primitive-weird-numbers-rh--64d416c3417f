module

public import DeficientTunedLists

@[expose] public section

/-!
The distinct-prime count on the actual tuned-list outputs and the
conditional infinitude statement for the catalogue predicate.
-/

namespace DeficientPrimeCount

open DeficientPrefix DeficientCutBudgets DeficientSeedAssembly
open DeficientTunedLists DeficientEntrance DeficientExceptional

theorem core_primeFactors :
    core.primeFactors = {2, 36979, 41729, 99689} := by
  rw [← Nat.support_factorization, core_factorization]
  ext p
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
    Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp_all [eq_comm]

theorem core_primeFactors_card : core.primeFactors.card = 4 := by
  rw [core_primeFactors]
  decide

/-- Adjoining a prime absent from the positive seed inserts exactly
one member in the finite set of prime divisors. -/
theorem primeFactors_card_mul_fresh {m p : ℕ} (hm : 0 < m)
    (hp : p.Prime) (hfresh : ¬p ∣ m) :
    (m*p).primeFactors.card = m.primeFactors.card + 1 := by
  have hn : p ∉ m.primeFactors := fun h => hfresh (Nat.dvd_of_mem_primeFactors h)
  rw [Nat.primeFactors_mul hm.ne' hp.ne_zero, hp.primeFactors, Finset.union_comm,
    Finset.singleton_union, Finset.card_insert_of_notMem hn]

theorem seed_primeFactors_card {ps : List ℕ} (hf : FreshPrimes core ps)
    {i : ℕ} (hi : i ≤ ps.length) :
    (seedAt core ps i).primeFactors.card = 4+i := by
  induction i with
  | zero => simpa [seedAt, fullProduct] using core_primeFactors_card
  | succ i ih =>
    have hj : i < ps.length := by omega
    obtain ⟨hp, hpf⟩ := hf i hj
    rw [seedAt_succ, primeFactors_card_mul_fresh (seed_pos hf hj.le) hp hpf, ih hj.le,
      Nat.add_assoc]

/-- The factor count is on the same list and final prime used to prove
primitive weirdness. -/
theorem primitiveWeird_counted_list_of_restricted_variance {base : List ℕ} {X₀ : ℕ → ℝ}
    (hBase : FivePrimeEntrance base X₀)
    (hVar : RestrictedVariance202) {n : ℕ} (hn : 8 ≤ n) :
    ∃ ps : List ℕ, ∃ q : ℕ,
      ps.length=n ∧ (∃ extra, ps=base++extra) ∧ FreshPrimes core ps ∧ q.Prime ∧
      ¬q ∣ seedAt core ps ps.length ∧
      Erdos470.PrimitiveWeird (seedAt core ps ps.length*q) ∧
      (seedAt core ps ps.length*q).primeFactors.card=n+5 := by
  obtain ⟨ps, q, hlen, he, hf, hq, hqf, hw⟩ :=
    primitiveWeird_with_fresh_list_of_restricted_variance hBase hVar hn
  refine ⟨ps, q, hlen, he, hf, hq, hqf, hw, ?_⟩
  rw [primeFactors_card_mul_fresh (seed_pos hf le_rfl) hq hqf,
    seed_primeFactors_card hf le_rfl, hlen]
  omega

theorem primitiveWeird_with_count_of_restricted_variance {base : List ℕ} {X₀ : ℕ → ℝ}
    (hBase : FivePrimeEntrance base X₀)
    (hVar : RestrictedVariance202) {k : ℕ} (hk : 13 ≤ k) :
    ∃ m : ℕ, Erdos470.PrimitiveWeird m ∧ m.primeFactors.card=k := by
  obtain ⟨ps, q, _, _, _, _, _, hw, hc⟩ :=
    primitiveWeird_counted_list_of_restricted_variance hBase hVar (n := k-5) (by omega)
  exact ⟨seedAt core ps ps.length*q, hw, hc.trans (by omega)⟩

theorem infinite_primitiveWeird_of_restricted_variance {base : List ℕ} {X₀ : ℕ → ℝ}
    (hBase : FivePrimeEntrance base X₀)
    (hVar : RestrictedVariance202) : Set.Infinite Erdos470.PrimitiveWeird := by
  let factorCount (m : ℕ) := m.primeFactors.card
  apply Set.Infinite.of_image factorCount
  apply Set.infinite_of_not_bddAbove
  rintro ⟨bound, hbound⟩
  let k := max 13 (bound+1)
  obtain ⟨m, hm, hc⟩ := primitiveWeird_with_count_of_restricted_variance hBase hVar (le_max_left 13 (bound+1))
  have hm' : factorCount m ∈ factorCount '' Erdos470.PrimitiveWeird := ⟨m, hm, rfl⟩
  have hle : m.primeFactors.card ≤ bound := hbound hm'
  have hk : bound+1 ≤ k := le_max_right 13 (bound+1)
  change m.primeFactors.card = k at hc
  omega

theorem primitiveWeird_counted_list_of_variance {base : List ℕ} {X₀ : ℕ → ℝ}
    (hBase : FivePrimeEntrance base X₀)
    (hVar : PrimeOnlyVariance202) {n : ℕ} (hn : 8 ≤ n) :
    ∃ ps : List ℕ, ∃ q : ℕ,
      ps.length=n ∧ (∃ extra, ps=base++extra) ∧ FreshPrimes core ps ∧ q.Prime ∧
      ¬q ∣ seedAt core ps ps.length ∧
      Erdos470.PrimitiveWeird (seedAt core ps ps.length*q) ∧
      (seedAt core ps ps.length*q).primeFactors.card=n+5 :=
  primitiveWeird_counted_list_of_restricted_variance hBase hVar.restrict hn

theorem primitiveWeird_with_count_of_variance {base : List ℕ} {X₀ : ℕ → ℝ}
    (hBase : FivePrimeEntrance base X₀)
    (hVar : PrimeOnlyVariance202) {k : ℕ} (hk : 13 ≤ k) :
    ∃ m : ℕ, Erdos470.PrimitiveWeird m ∧ m.primeFactors.card=k :=
  primitiveWeird_with_count_of_restricted_variance hBase hVar.restrict hk

theorem infinite_primitiveWeird_of_variance {base : List ℕ} {X₀ : ℕ → ℝ}
    (hBase : FivePrimeEntrance base X₀)
    (hVar : PrimeOnlyVariance202) : Set.Infinite Erdos470.PrimitiveWeird :=
  infinite_primitiveWeird_of_restricted_variance hBase hVar.restrict

/- Keep the original two-estimate signatures for existing callers. -/
set_option linter.unusedVariables false in
theorem primitiveWeird_counted_list {base : List ℕ} {X₀ : ℕ → ℝ}
    (hBase : FivePrimeEntrance base X₀) (hTheta : SchoenfeldTheta)
    (hVar : PrimeOnlyVariance202) {n : ℕ} (hn : 8 ≤ n) :
    ∃ ps : List ℕ, ∃ q : ℕ,
      ps.length=n ∧ (∃ extra, ps=base++extra) ∧ FreshPrimes core ps ∧ q.Prime ∧
      ¬q ∣ seedAt core ps ps.length ∧
      Erdos470.PrimitiveWeird (seedAt core ps ps.length*q) ∧
      (seedAt core ps ps.length*q).primeFactors.card=n+5 :=
  primitiveWeird_counted_list_of_variance hBase hVar hn

set_option linter.unusedVariables false in
theorem primitiveWeird_with_count {base : List ℕ} {X₀ : ℕ → ℝ}
    (hBase : FivePrimeEntrance base X₀) (hTheta : SchoenfeldTheta)
    (hVar : PrimeOnlyVariance202) {k : ℕ} (hk : 13 ≤ k) :
    ∃ m : ℕ, Erdos470.PrimitiveWeird m ∧ m.primeFactors.card=k :=
  primitiveWeird_with_count_of_variance hBase hVar hk

set_option linter.unusedVariables false in
theorem infinite_primitiveWeird {base : List ℕ} {X₀ : ℕ → ℝ}
    (hBase : FivePrimeEntrance base X₀) (hTheta : SchoenfeldTheta)
    (hVar : PrimeOnlyVariance202) : Set.Infinite Erdos470.PrimitiveWeird :=
  infinite_primitiveWeird_of_variance hBase hVar

#print axioms core_primeFactors
#print axioms core_primeFactors_card
#print axioms primeFactors_card_mul_fresh
#print axioms seed_primeFactors_card
#print axioms primitiveWeird_counted_list
#print axioms primitiveWeird_with_count
#print axioms infinite_primitiveWeird

#print axioms primitiveWeird_counted_list_of_variance
#print axioms primitiveWeird_with_count_of_variance
#print axioms infinite_primitiveWeird_of_variance

end DeficientPrimeCount
