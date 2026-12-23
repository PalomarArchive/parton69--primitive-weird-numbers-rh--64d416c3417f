module

public import DeficientPrimeCount
public import Seed470

@[expose] public section

/-! The primes in the continuation are fresh. This keeps every odd
exponent equal to one, and the exponent of two equal to thirteen. -/
namespace Finite470

open DeficientPrefix DeficientSeedAssembly DeficientTunedLists DeficientExceptional
open DeficientPrimeCount
set_option autoImplicit false
set_option maxRecDepth 8192

theorem two {m : ℕ} (a : Form m) : 2 ∣ m := by
  by_contra hn
  have h := Nat.factorization_eq_zero_of_not_dvd hn
  rw [a.1] at h
  contradiction

theorem form_step {m q : ℕ} (hm : 0 < m) (a : Form m) (hq : q.Prime)
    (hf : ¬ q ∣ m) : Form (m*q) := by
  have he : (m*q).factorization = m.factorization + Finsupp.single q 1 := by
    rw [Nat.factorization_mul hm.ne' hq.ne_zero, hq.factorization]
  have h2 : 2 ≠ q := by rintro rfl; exact hf (two a)
  constructor
  · rw [he,Finsupp.add_apply,Finsupp.single_eq_of_ne h2,add_zero,a.1]
  · intro r hr hd hne
    rw [he,Finsupp.add_apply]
    rcases hr.dvd_mul.mp hd with h|h
    · have h' : r ≠ q := by rintro rfl; exact hf h
      rw [Finsupp.single_eq_of_ne h',add_zero,a.2 r hr h hne]
    · rw [(Nat.prime_dvd_prime_iff_eq hr hq).mp h, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hf,zero_add]

theorem seedForm {ps : List ℕ} (hf : FreshPrimes DeficientCutBudgets.core ps)
    {i : ℕ} (hi : i ≤ ps.length) : Form (seedAt DeficientCutBudgets.core ps i) := by
  induction i with
  | zero =>
    rw [show seedAt DeficientCutBudgets.core ps 0 = DeficientCutBudgets.core by simp [seedAt,fullProduct]]
    exact Finite470.core.form
  | succ i ih =>
    have hj : i < ps.length := by omega
    obtain ⟨hp, hpf⟩ := hf i hj
    rw [seedAt_succ]
    exact form_step (seed_pos hf hj.le) (ih hj.le) hp hpf

theorem large_of_variance {base : List ℕ} {X₀ : ℕ → ℝ} (hB : FivePrimeEntrance base X₀)
    (hV : RestrictedVariance202) (k : ℕ) (hk : 13 ≤ k) : Result k := by
  obtain ⟨ps,q,_,_,hf,hq,hfresh,hw,hc⟩ :=
    primitiveWeird_counted_list_of_restricted_variance hB hV (n := k-5) (by omega)
  exact ⟨_,hw,hc.trans (by omega), form_step (seed_pos hf le_rfl) (seedForm hf le_rfl) hq hfresh⟩

theorem product {m : ℕ} (a : Form m) :
    ∃ s : Finset ℕ, s.card = m.primeFactors.card - 1 ∧
      (∀ p ∈ s, p.Prime ∧ Odd p) ∧ m = 2^13 * ∏ p ∈ s, p := by
  have hm0 : m ≠ 0 := by
    intro h
    have := a.1
    simp [h] at this
  have h2 : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two a,hm0⟩
  have hp : ∏ p ∈ m.primeFactors, p^m.factorization p = m := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hm0
  rw [← Finset.mul_prod_erase _ _ h2, a.1] at hp
  refine ⟨m.primeFactors.erase 2, Finset.card_erase_of_mem h2,?_,hp.symm.trans ?_⟩
  · intro p h
    obtain ⟨hne,hp⟩ := Finset.mem_erase.mp h
    have hpr := (Nat.mem_primeFactors.mp hp).1
    exact ⟨hpr,hpr.odd_of_ne_two hne⟩
  · congr 1
    refine Finset.prod_congr rfl fun p h => ?_
    obtain ⟨hne,hp⟩ := Finset.mem_erase.mp h
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    rw [a.2 p hpr hd hne,pow_one]
end Finite470
