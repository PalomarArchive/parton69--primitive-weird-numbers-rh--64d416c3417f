module

public import Cases470
public import Form470
public import VarianceRH470

@[expose] public section

/-!
# Primitive weird numbers with a prescribed number of distinct prime factors
The only hypothesis of the main results below is Mathlib's RiemannHypothesis.
The odd factors are distinct because they are indexed by a finite set.
-/

namespace RH470
open DeficientExceptional
set_option autoImplicit false

theorem predicate_agrees (n : ℕ) :
    Erdos470.PrimitiveWeird n ↔ Weird470.PrimitiveWeird n := Iff.rfl

theorem restricted (rh : RiemannHypothesis) : RestrictedVariance202 := by
  intro x δ hx hd hu hprod
  unfold Variance202At
  have he : errorSq δ = fun y => (Weird470.err Chebyshev.theta δ y)^2 := by
    funext y
    unfold errorSq thetaIncrement Weird470.err Weird470.inc
    rw [add_mul,one_mul]
  rw [he]
  have h := Smooth470.theta_bound rh (x := x) (δ := δ) ⟨hx,hd,hu,hprod⟩
  unfold Weird470.energy Weird470.scale at h
  linarith only [h]

theorem result (rh : RiemannHypothesis) (k : ℕ) (hk : 3 ≤ k) : Finite470.Result k := by
  by_cases hu : k < 13
  · exact Finite470.finite_lengths (fun {_ _} a => Smooth470.theta_bound rh a) k hk hu
  · exact Finite470.large_of_variance DeficientLiteralEntrance.certified_entrance
      (restricted rh) k (by omega)

/-- For each k ≥ 3 we may prescribe the exact shape of the witness. -/
theorem prescribed (rh : RiemannHypothesis) (k : ℕ) (hk : 3 ≤ k) :
    ∃ s : Finset ℕ, s.card = k-1 ∧ (∀ p ∈ s, p.Prime ∧ Odd p) ∧
      Erdos470.PrimitiveWeird (2^13 * ∏ p ∈ s, p) ∧
      (2^13 * ∏ p ∈ s, p).primeFactors.card = k := by
  obtain ⟨n,hw,hc,hf⟩ := result rh k hk
  obtain ⟨s,hs,hp,hn⟩ := Finite470.product hf
  rw [hc] at hs
  exact ⟨s,hs,hp,hn ▸ hw,hn ▸ hc⟩

/-- A representation by distinct proper divisors scales along divisibility. -/
theorem scale_subset {d n : ℕ} (h : d.Pseudoperfect) (hd : d ∣ n) (hn : 0 < n) :
    n.Pseudoperfect := by
  obtain ⟨c,rfl⟩ := hd
  have hc : 0 < c := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hn)
  obtain ⟨_,s,hs,hsum⟩ := h
  refine ⟨hn,s.image (· * c),?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hid,hlt⟩ := Nat.mem_properDivisors.mp (hs hi)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul hid (dvd_refl c),
      Nat.mul_lt_mul_of_pos_right hlt hc⟩
  · rw [Finset.sum_image,← Finset.sum_mul,hsum]
    intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_right hc hab

/-- On a weird number, the catalogue condition implies the condition in the paper. -/
theorem deficient_divisors {n : ℕ} (h : Erdos470.PrimitiveWeird n) :
    ∀ d ∈ n.properDivisors, d.Deficient := by
  intro d hd
  obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
  have hn : 0 < n := (Nat.zero_le _).trans_lt hlt
  have hnp : ¬d.Pseudoperfect := fun hp => h.1.2 (scale_subset hp hdiv hn)
  rcases Nat.deficient_or_perfect_or_abundant (Nat.pos_of_dvd_of_pos hdiv hn).ne with
    hdef|ha|hp
  · exact hdef
  · exact (h.2 d hd ⟨ha,hnp⟩).elim
  · exact (hnp hp.pseudoperfect).elim

/-- The main theorem as stated in the paper, including all proper divisors. -/
theorem manuscript (rh : RiemannHypothesis) (k : ℕ) (hk : 3 ≤ k) :
    ∃ s : Finset ℕ, s.card = k-1 ∧ (∀ p ∈ s, p.Prime ∧ Odd p) ∧
      let n := 2^13 * ∏ p ∈ s, p
      n.Weird ∧ (∀ d ∈ n.properDivisors, d.Deficient) ∧ n.primeFactors.card = k := by
  obtain ⟨s,hs,hp,hw,hc⟩ := prescribed rh k hk
  exact ⟨s,hs,hp,hw.1,deficient_divisors hw,hc⟩

/-- For comparison with the paper. This statement uses only Mathlib notions
and writes out both divisor sums and the condition on subsets. -/
theorem expanded (rh : RiemannHypothesis) (k : ℕ) (hk : 3 ≤ k) :
    ∃ s : Finset ℕ, s.card = k-1 ∧ (∀ p ∈ s, p.Prime ∧ Odd p) ∧
      let n := 2^13 * ∏ p ∈ s, p
      0 < n ∧ n.primeFactors.card = k ∧
      2*n < ∑ d ∈ n.divisors, d ∧
      (∀ a : Finset ℕ, a ⊆ n.properDivisors → (∑ d ∈ a, d) ≠ n) ∧
      (∀ d ∈ n.properDivisors, (∑ i ∈ d.divisors, i) < 2*d) := by
  obtain ⟨s,hs,hp,h⟩ := manuscript rh k hk
  let n := 2^13 * ∏ p ∈ s, p
  have hw : n.Weird := h.1
  have hn : 0 < n := Nat.pos_of_ne_zero (fun hz => Nat.not_weird_zero (hz ▸ hw))
  exact ⟨s,hs,hp,hn,h.2.2,Nat.abundant_iff_sum_divisors.mp hw.1,
    fun a ha he => hw.2 ⟨hn,a,ha,he⟩,fun d hd => Weird470.deficient_iff.mp (h.2.1 d hd)⟩

/-- Infinitude still holds after restricting to the prescribed factorization. -/
theorem infinite_family (rh : RiemannHypothesis) :
    Set.Infinite {n : ℕ | Erdos470.PrimitiveWeird n ∧
      (∀ d ∈ n.properDivisors, d.Deficient) ∧ Finite470.Form n} := by
  apply Set.Infinite.of_image (fun n : ℕ => n.primeFactors.card)
  apply Set.infinite_of_not_bddAbove
  rintro ⟨b,hb⟩
  obtain ⟨n,hw,hc,hf⟩ := result rh (b+3) (by omega)
  have he : n.primeFactors.card ≤ b := hb ⟨n,⟨hw,deficient_divisors hw,hf⟩,rfl⟩
  omega

theorem infinite (rh : RiemannHypothesis) : Set.Infinite Erdos470.PrimitiveWeird :=
  (infinite_family rh).mono (fun _ h => h.1)

theorem counted_and_infinite (rh : RiemannHypothesis) :
    (∀ k : ℕ, 3 ≤ k → ∃ n : ℕ, Erdos470.PrimitiveWeird n ∧ n.primeFactors.card = k) ∧
    Set.Infinite Erdos470.PrimitiveWeird := by
  refine ⟨fun k hk => ?_,infinite rh⟩
  obtain ⟨n,hw,hc,_⟩ := result rh k hk
  exact ⟨n,hw,hc⟩

end RH470

#print RiemannHypothesis
#print Nat.Pseudoperfect
#print Nat.Abundant
#print Nat.Deficient
#print Nat.Weird
#print Erdos470.PrimitiveWeird
#print Finite470.Form
#print DeficientExceptional.RestrictedVariance202
#check RH470.restricted
#check RH470.prescribed
#check RH470.manuscript
#check RH470.expanded
#check RH470.infinite_family
#check RH470.counted_and_infinite
#check RH470.infinite
#print axioms RH470.predicate_agrees
#print axioms RH470.restricted
#print axioms RH470.result
#print axioms RH470.prescribed
#print axioms RH470.deficient_divisors
#print axioms RH470.manuscript
#print axioms RH470.expanded
#print axioms RH470.infinite_family
#print axioms RH470.counted_and_infinite
#print axioms RH470.infinite
