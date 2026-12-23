module

public import PropagatedGaps

@[expose] public section

/-!
# Terminal two-prefix test for the deficient chain

The strict prefixes and the complementary-subset test use the Cloud
`WeirdPrefixWindows` API. All constants in (DC8)–(DC9) are expressed as
integer inequalities.
-/

namespace DeficientTerminal

open Finset WeirdPrefixWindows

/-- Every divisor up to the exact excess is caught by one of the two cuts. -/
theorem boundedDivisorMass_le {m q E U V : ℕ} (hm : 0 < m) (hq : q.Prime)
    (hU : E < U) (hV : E < q * V) :
    divisorPrefix (m * q) (E + 1) ≤ divisorPrefix m U + q * divisorPrefix m V := by
  let ds := (m * q).divisors.filter (· < E + 1)
  let old := ds.filter (fun d => ¬q ∣ d)
  let scaled := ds.filter (fun d => q ∣ d)
  let target := (m.divisors.filter (· < V)).image (q * ·)
  have hold : old ⊆ m.divisors.filter (· < U) := by
    intro d hd
    obtain ⟨hd, hnodvd⟩ := mem_filter.mp hd
    obtain ⟨hd, hsmall⟩ := mem_filter.mp hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    have cop : d.Coprime q := ((hq.coprime_iff_not_dvd).2 hnodvd).symm
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨cop.dvd_mul_right.mp hdvd, hm.ne'⟩,
      (Nat.lt_succ_iff.mp hsmall).trans_lt hU⟩
  have hscaled : scaled ⊆ target := by
    intro d hd
    obtain ⟨hd, s, rfl⟩ := mem_filter.mp hd
    obtain ⟨hd, hsmall⟩ := mem_filter.mp hd
    obtain ⟨c, hc⟩ := Nat.dvd_of_mem_divisors hd
    have hsdvd : s ∣ m := by
      refine ⟨c, Nat.eq_of_mul_eq_mul_left hq.pos ?_⟩
      calc
        q * m = m * q := mul_comm _ _
        _ = (q * s) * c := hc
        _ = q * (s * c) := mul_assoc _ _ _
    have hslt := Nat.lt_of_mul_lt_mul_left ((Nat.lt_succ_iff.mp hsmall).trans_lt hV)
    exact mem_image.mpr ⟨s, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hsdvd, hm.ne'⟩, hslt⟩, rfl⟩
  have htarget : ∑ d ∈ target, d = q * divisorPrefix m V := by
    dsimp only [target]
    rw [sum_image]
    · exact (mul_sum _ _ _).symm
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left hq.pos hab
  have hsplit : (∑ d ∈ scaled, d) + (∑ d ∈ old, d) = divisorPrefix (m * q) (E + 1) := by
    simpa only [scaled, old, ds, divisorPrefix, id_eq] using
      sum_filter_add_sum_filter_not ds (q ∣ ·) id
  have h1 : ∑ d ∈ old, d ≤ divisorPrefix m U := sum_le_sum_of_subset hold
  have h2 : ∑ d ∈ scaled, d ≤ q * divisorPrefix m V := htarget ▸ sum_le_sum_of_subset hscaled
  omega

private theorem prefixBudget_lt_excess {m q E U V : ℕ} (hq : 0 < q)
    (hU : 50 * divisorPrefix m U < 23 * U)
    (hV : 50 * divisorPrefix m V < 23 * V)
    (hlo : 97 * U < 100 * E) (hcap : 1000 * (q * V) < 1004 * U) :
    divisorPrefix m U + q * divisorPrefix m V < E := by
  have scaled : 50 * (q * divisorPrefix m V) < 23 * (q * V) := calc
    _ = q * (50 * divisorPrefix m V) := by ring
    _ < q * (23 * V) := Nat.mul_lt_mul_of_pos_left hV hq
    _ = _ := by ring
  omega

theorem boundedDivisorMass_lt_excess {m q E U V : ℕ} (hm : 0 < m) (hq : q.Prime)
    (hU : 50 * divisorPrefix m U < 23 * U)
    (hV : 50 * divisorPrefix m V < 23 * V)
    (hlo : 97 * U < 100 * E) (hhi : 100 * E < 99 * U)
    (hVcut : E < q * V) (hcap : 1000 * (q * V) < 1004 * U) :
    divisorPrefix (m * q) (E + 1) < E :=
  (boundedDivisorMass_le hm hq (by omega) hVcut).trans_lt
    (prefixBudget_lt_excess hq.pos hU hV hlo hcap)

private theorem sigma_mul_coprime {a b : ℕ} (h : a.Coprime b) :
    sigma (a * b) = sigma a * sigma b :=
  h.sum_divisors_mul

private theorem sigma_eq_of_deficit_and_excess {m q D E : ℕ}
    (hq : q.Prime) (fresh : ¬q ∣ m) (hD : sigma m + D = 2 * m)
    (hE : E + D * q = sigma m) : sigma (m * q) = 2 * (m * q) + E := by
  have hcop := ((hq.coprime_iff_not_dvd).2 fresh).symm
  have hqsum : sigma q = q + 1 := by
    unfold sigma
    rw [hq.sum_divisors]
  calc
    sigma (m * q) = sigma m * (q + 1) := by rw [sigma_mul_coprime hcop, hqsum]
    _ = sigma m * q + (E + D * q) := by rw [hE]; ring
    _ = (sigma m + D) * q + E := by ring
    _ = 2 * (m * q) + E := by rw [hD]; ring

/-- The Cloud window theorem takes the complement of any proper-divisor
representation, then bounds its mass by the two strict prefixes. -/
theorem weird_of_two_prefixes {m q D E U V : ℕ}
    (hm : 0 < m) (hq : q.Prime) (fresh : ¬q ∣ m)
    (hD : sigma m + D = 2 * m) (hE : E + D * q = sigma m)
    (hU : 50 * divisorPrefix m U < 23 * U)
    (hV : 50 * divisorPrefix m V < 23 * V)
    (hlo : 97 * U < 100 * E) (hhi : 100 * E < 99 * U)
    (hVcut : E < q * V) (hcap : 1000 * (q * V) < 1004 * U) :
    (m * q).Weird := by
  have hmass := prefixBudget_lt_excess hq.pos hU hV hlo hcap
  have hUcut : E < U := by omega
  apply weird_of_window (a := V) (b := U) (l := q) (h := q)
    hm hD hq fresh le_rfl le_rfl
  · omega
  · rw [add_mul, mul_comm V q]
    omega
  · omega

private theorem sigma_prime_pow_succ {r k : ℕ} (hr : r.Prime) :
    sigma (r ^ (k + 1)) = r * sigma (r ^ k) + 1 := by
  unfold sigma
  simp only [Nat.sum_divisors_prime_pow hr]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, pow_succ', Finset.mul_sum]

/-- Deleting one factor of the prime is deficient under the exact
excess test at its full prime power. -/
theorem delete_prime_pow {r k c E : ℕ} (hr : r.Prime) (hcop : r.Coprime c)
    (hE : sigma (r ^ (k + 1) * c) = 2 * (r ^ (k + 1) * c) + E)
    (htest : E * (sigma (r ^ (k + 1)) - 1) < 2 * (r ^ (k + 1) * c)) :
    sigma (r ^ k * c) < 2 * (r ^ k * c) := by
  let A := sigma (r ^ (k + 1))
  let N := r ^ (k + 1) * c
  have hA : A = r * sigma (r ^ k) + 1 := sigma_prime_pow_succ hr
  have hsub : A - 1 = r * sigma (r ^ k) := by omega
  have hmul := sigma_mul_coprime (hcop.pow_left (k + 1))
  have hdiv := sigma_mul_coprime (hcop.pow_left k)
  have hsplit : N = r * (r ^ k * c) := by dsimp only [N]; rw [pow_succ', mul_assoc]
  have hprod : A * (r * sigma (r ^ k * c)) = (A - 1) * (2 * N + E) := calc
    _ = (r * sigma (r ^ k)) * (A * sigma c) := by rw [hdiv]; ring
    _ = _ := by rw [← hsub, ← show sigma N = A * sigma c from hmul, hE]
  have hlt : A * (r * sigma (r ^ k * c)) < A * (2 * N) := calc
    _ = (A - 1) * (2 * N) + E * (A - 1) := by rw [hprod]; ring
    _ < (A - 1) * (2 * N) + 2 * N := Nat.add_lt_add_left htest _
    _ = A * (2 * N) := by
      rw [← add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ A)]
  have hlt' := Nat.lt_of_mul_lt_mul_left hlt
  rw [hsplit, mul_left_comm 2 r] at hlt'
  exact Nat.lt_of_mul_lt_mul_left hlt'

private theorem sigma_lt_double_of_dvd {a b : ℕ} (hb : 0 < b) (hd : a ∣ b)
    (hs : sigma b < 2 * b) : sigma a < 2 * a := by
  have ha : 0 < a := Nat.pos_of_dvd_of_pos hd hb
  have hmono := Nat.abundancyIndex_le_of_dvd hb.ne' hd
  change (sigma a : ℚ) / (a : ℚ) ≤ (sigma b : ℚ) / (b : ℚ) at hmono
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have ht : (sigma b : ℚ) / (b : ℚ) < 2 := (div_lt_iff₀ hb').2 (by exact_mod_cast hs)
  exact_mod_cast (div_lt_iff₀ ha').1 (hmono.trans_lt ht)

/-- Passing the old-prime tests makes every proper divisor deficient. -/
theorem properDivisors_deficient {m q D E : ℕ} (hm : 0 < m)
    (hq : q.Prime) (fresh : ¬q ∣ m) (hDpos : 0 < D)
    (hD : sigma m + D = 2 * m) (hE : E + D * q = sigma m)
    (hdelete : ∀ r : ℕ, r.Prime → r ∣ m →
      E * (sigma (ordProj[r] m) - 1) < 2 * (m * q)) :
    ∀ d ∈ (m * q).properDivisors, d.Deficient := by
  intro d hd
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  have hNpos := Nat.mul_pos hm hq.pos
  obtain ⟨v, hv⟩ := hdvd
  have hv1 : v ≠ 1 := by
    intro heq
    simp [heq] at hv
    exact hdlt.ne hv.symm
  obtain ⟨r, hr, hrv⟩ := Nat.exists_prime_and_dvd hv1
  have hdr : d * r ∣ m * q := by rw [hv]; exact Nat.mul_dvd_mul_left _ hrv
  have hrN : r ∣ m * q := (dvd_mul_left r d).trans hdr
  have hdiv : d ∣ m * q / r := (Nat.dvd_div_iff_mul_dvd hrN).2 (by simpa only [mul_comm r d] using hdr)
  have hmax : sigma (m * q / r) < 2 * (m * q / r) := by
    by_cases hrq : r = q
    · subst r
      rw [Nat.mul_div_cancel _ hq.pos]
      omega
    · have hnotq : ¬r ∣ q := fun h => hrq ((Nat.prime_dvd_prime_iff_eq hr hq).1 h)
      have hrm : r ∣ m := (hr.dvd_mul.mp hrN).resolve_right hnotq
      let k := m.factorization r - 1
      let c := ordCompl[r] m * q
      have hfpos := hr.factorization_pos_of_dvd hm.ne' hrm
      have hk : k + 1 = m.factorization r := by dsimp only [k]; omega
      have hfactor : r ^ (k + 1) * c = m * q := by
        rw [hk]
        exact (mul_assoc _ _ _).symm.trans
          (congrArg (· * q) (Nat.ordProj_mul_ordCompl_eq_self m r))
      have hcop : r.Coprime c :=
        (Nat.coprime_ordCompl hr hm.ne').mul_right ((hr.coprime_iff_not_dvd).2 hnotq)
      have hquot : m * q / r = r ^ k * c := by
        rw [← hfactor, pow_succ, mul_assoc, mul_comm r c, ← mul_assoc,
          Nat.mul_div_cancel _ hr.pos]
      have hs := sigma_eq_of_deficit_and_excess hq fresh hD hE
      rw [hquot]
      apply delete_prime_pow hr hcop
      · rw [hfactor]; exact hs
      · rw [hfactor, hk]; exact hdelete r hr hrm
  have hcofactorPos : 0 < m * q / r := Nat.div_pos (Nat.le_of_dvd hNpos hrN) hr.pos
  have hsmall := sigma_lt_double_of_dvd hcofactorPos hdiv hmax
  unfold sigma at hsmall
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsmall
  unfold Nat.Deficient
  omega

theorem primitiveWeird_of_two_prefixes {m q D E U V : ℕ}
    (hm : 0 < m) (hq : q.Prime) (fresh : ¬q ∣ m) (hDpos : 0 < D)
    (hD : sigma m + D = 2 * m) (hE : E + D * q = sigma m)
    (hU : 50 * divisorPrefix m U < 23 * U)
    (hV : 50 * divisorPrefix m V < 23 * V)
    (hlo : 97 * U < 100 * E) (hhi : 100 * E < 99 * U)
    (hVcut : E < q * V) (hcap : 1000 * (q * V) < 1004 * U)
    (hdelete : ∀ r : ℕ, r.Prime → r ∣ m →
      E * (sigma (ordProj[r] m) - 1) < 2 * (m * q)) :
    Erdos470.PrimitiveWeird (m * q) := by
  refine ⟨weird_of_two_prefixes hm hq fresh hD hE hU hV hlo hhi hVcut hcap, ?_⟩
  intro d hd hw
  have hdef := properDivisors_deficient hm hq fresh hDpos hD hE hdelete d hd
  exact (not_lt_of_ge hdef.le) hw.1

/-- The audited exponent profile and prime ordering imply the deletion tests. -/
theorem deletionTests_of_exponent_profile {m q E : ℕ}
    (hE : E < 2 * m) (hq : 16382 < q) (htwo : m.factorization 2 = 13)
    (hodd : ∀ r : ℕ, r.Prime → r ∣ m → r ≠ 2 → m.factorization r = 1 ∧ r < q) :
    ∀ r : ℕ, r.Prime → r ∣ m → E * (sigma (ordProj[r] m) - 1) < 2 * (m * q) := by
  intro r hr hrm
  have hrbound : sigma (ordProj[r] m) - 1 < q := by
    by_cases hr2 : r = 2
    · subst r
      rw [htwo]
      have hs : sigma (2 ^ 13) = 16383 := by
        unfold sigma
        rw [Nat.sum_divisors_prime_pow Nat.prime_two]
        decide
      rw [hs]
      omega
    · obtain ⟨hf, hlt⟩ := hodd r hr hrm hr2
      simp only [hf, pow_one]
      unfold sigma
      rw [hr.sum_divisors]
      omega
  calc
    E * (sigma (ordProj[r] m) - 1) ≤ E * q := Nat.mul_le_mul_left E hrbound.le
    _ < (2 * m) * q := Nat.mul_lt_mul_of_pos_right hE (by omega)
    _ = 2 * (m * q) := mul_assoc _ _ _

theorem primitiveWeird_of_chain_profile {m q D E U V : ℕ}
    (hm : 0 < m) (hq : q.Prime) (fresh : ¬q ∣ m) (hDpos : 0 < D)
    (hD : sigma m + D = 2 * m) (hE : E + D * q = sigma m)
    (hU : 50 * divisorPrefix m U < 23 * U)
    (hV : 50 * divisorPrefix m V < 23 * V)
    (hlo : 97 * U < 100 * E) (hhi : 100 * E < 99 * U)
    (hVcut : E < q * V) (hcap : 1000 * (q * V) < 1004 * U)
    (hqsize : 16382 < q) (htwo : m.factorization 2 = 13)
    (hodd : ∀ r : ℕ, r.Prime → r ∣ m → r ≠ 2 → m.factorization r = 1 ∧ r < q) :
    Erdos470.PrimitiveWeird (m * q) :=
  primitiveWeird_of_two_prefixes hm hq fresh hDpos hD hE hU hV hlo hhi hVcut hcap
    (deletionTests_of_exponent_profile (by omega) hqsize htwo hodd)

#print axioms boundedDivisorMass_lt_excess
#print axioms weird_of_two_prefixes
#print axioms delete_prime_pow
#print axioms properDivisors_deficient
#print axioms deletionTests_of_exponent_profile
#print axioms primitiveWeird_of_two_prefixes
#print axioms primitiveWeird_of_chain_profile

end DeficientTerminal
