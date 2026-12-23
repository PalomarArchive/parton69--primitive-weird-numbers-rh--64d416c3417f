/- Adapted for standalone verification of RH470. Imports and attribution updated. -/
module

public import Mathlib.NumberTheory.Bertrand
public import PrimitiveWeirdDef
public import Mathlib.Tactic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.FactorisationProperties
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

@[expose] public section

/-!
# Divisor-prefix windows for a prime extension of a deficient seed

The divisor complement test can use two independent initial segments of the
seed's divisors, even when the excess exceeds the new prime. This formulation
can be applied to deficient seeds with any number of factors.

The excess test and primitive-abundant criterion are from Amato, Hasler,
Melfi and Parton (2016 and 2019). AI agents developed the Lean formalization
through ChatGPT and Codex (GPT-6).
-/

namespace WeirdPrefixWindows

open Finset

def sigma (m : ℕ) : ℕ := ∑ d ∈ m.divisors, d

/-- The sum of the seed divisors strictly below a cut. -/
def divisorPrefix (m cut : ℕ) : ℕ := ∑ d ∈ m.divisors.filter (· < cut), d

private theorem sum_bound {m q e a b : ℕ} (hm : 0 < m) (hq : q.Prime)
    (fresh : ¬q ∣ m) (hb : e < b) (ha : e < q * a)
    {s : Finset ℕ} (hs : s ⊆ (m * q).properDivisors) (he : ∑ d ∈ s, d = e) :
    e ≤ divisorPrefix m b + q * divisorPrefix m a := by
  let old := s.filter (fun d => ¬q ∣ d)
  let new := s.filter (fun d => q ∣ d)
  have getDvd (d : ℕ) (hd : d ∈ s) : d ∣ m * q :=
    (Nat.mem_properDivisors.mp (hs hd)).1
  have dle (d : ℕ) (hd : d ∈ s) : d ≤ e :=
    he ▸ single_le_sum (f := id) (fun x _ => Nat.zero_le x) hd
  have hold : old ⊆ m.divisors.filter (· < b) := by
    intro d hd
    obtain ⟨ds, nd⟩ := mem_filter.mp hd
    have cop : d.Coprime q := ((hq.coprime_iff_not_dvd).2 nd).symm
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨cop.dvd_mul_right.mp (getDvd d ds), hm.ne'⟩,
      (dle d ds).trans_lt hb⟩
  let image := (m.divisors.filter (· < a)).image (q * ·)
  have hnew : new ⊆ image := by
    intro d hd
    obtain ⟨ds, r, rfl⟩ := (mem_filter.mp hd)
    have drm : r ∣ m := by
      obtain ⟨t, ht⟩ := getDvd (q * r) ds
      refine ⟨t, Nat.eq_of_mul_eq_mul_left hq.pos ?_⟩
      calc
        q * m = m * q := by ac_rfl
        _ = (q * r) * t := ht
        _ = q * (r * t) := by ac_rfl
    have rlt : r < a := Nat.lt_of_mul_lt_mul_left ((dle _ ds).trans_lt ha)
    exact mem_image.mpr ⟨r, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨drm, hm.ne'⟩, rlt⟩, rfl⟩
  have himage : ∑ x ∈ image, x = q * divisorPrefix m a := by
    dsimp only [image]
    rw [sum_image]
    · exact (mul_sum _ _ _).symm
    · intro x _ y _ eq
      exact Nat.eq_of_mul_eq_mul_left hq.pos eq
  have hsplit : (∑ d ∈ new, d) + (∑ d ∈ old, d) = e := by
    simpa only [new, old, id_eq, he] using sum_filter_add_sum_filter_not s (fun d => q ∣ d) id
  have le1 : ∑ d ∈ old, d ≤ divisorPrefix m b := sum_le_sum_of_subset hold
  have le2 : ∑ d ∈ new, d ≤ q * divisorPrefix m a := himage ▸ sum_le_sum_of_subset hnew
  omega

/-- The same cuts certify every prime in a whole interval. -/
theorem weird_of_window {m D a b l h q : ℕ}
    (hm : 0 < m) (hD : sigma m + D = 2 * m) (hq : q.Prime) (fresh : ¬q ∣ m)
    (hlo : l ≤ q) (hhi : q ≤ h)
    (hb : sigma m < D*l+b) (ha : sigma m < (D+a)*l)
    (hgap : D*h + (divisorPrefix m b + h*divisorPrefix m a) < sigma m) : (m*q).Weird := by
  have cop : m.Coprime q := ((hq.coprime_iff_not_dvd).2 fresh).symm
  have hs : sigma (m*q) = sigma m * (q+1) := by
    unfold sigma
    rw [show (∑ d ∈ (m*q).divisors, d) = (∑ d ∈ m.divisors, d) * ∑ d ∈ q.divisors, d by
      simp only [← ArithmeticFunction.sigma_one_apply]
      exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cop, hq.sum_divisors]
  have hid : sigma (m*q) + D*q = 2*(m*q) + sigma m := by
    rw [hs, mul_add, mul_one]
    calc
      sigma m * q + sigma m + D*q = (sigma m + D)*q + sigma m := by ring
      _ = 2*(m*q) + sigma m := by rw [hD]; ring
  have upper : D*q + (divisorPrefix m b + q*divisorPrefix m a) < sigma m :=
    (add_le_add (Nat.mul_le_mul_left _ hhi) (Nat.add_le_add_left (Nat.mul_le_mul_right _ hhi) _)).trans_lt hgap
  refine ⟨Nat.abundant_iff_sum_divisors.mpr (by change 2*(m*q) < sigma (m*q); omega), ?_⟩
  rintro ⟨-, s, hsub, hsum⟩
  let t := (m*q).properDivisors \ s
  have hst : (∑ d ∈ t, d) + 2*(m*q) = sigma (m*q) := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m*q)
    unfold sigma
    rw [h, ← sum_sdiff hsub, hsum]
    ring
  let e := ∑ d ∈ t, d
  change e + 2*(m*q) = sigma (m*q) at hst
  have he : e + D*q = sigma m := by omega
  have small_b : e < b := by
    have := Nat.mul_le_mul_left D hlo
    omega
  have small_a : e < q*a := by
    have lower := ha.trans_le (Nat.mul_le_mul_left (D+a) hlo)
    rw [add_mul, mul_comm a q] at lower
    omega
  have forbidden := sum_bound hm hq fresh small_b small_a (s := t) (sdiff_subset) (rfl : ∑ d ∈ t, d = e)
  omega

/-- To certify primitivity it suffices to check the maximal proper divisors. -/
theorem primitive_of_window {m D a b l h q : ℕ}
    (hm : 0 < m) (hD : sigma m + D = 2 * m) (hq : q.Prime) (fresh : ¬q ∣ m)
    (hlo : l ≤ q) (hhi : q ≤ h)
    (hb : sigma m < D*l+b) (ha : sigma m < (D+a)*l)
    (hgap : D*h + (divisorPrefix m b + h*divisorPrefix m a) < sigma m)
    (proper : ∀ d ∈ (m*q).properDivisors, sigma d ≤ 2*d) : Erdos470.PrimitiveWeird (m*q) := by
  refine ⟨weird_of_window hm hD hq fresh hlo hhi hb ha hgap, fun d hd hw => ?_⟩
  exact (not_lt_of_ge (proper d hd)) (Nat.abundant_iff_sum_divisors.mp hw.1)

end WeirdPrefixWindows

#print axioms WeirdPrefixWindows.primitive_of_window

namespace WeirdPrefixWindows

open Finset

/-- The divisors of a coprime prime extension consist of the old divisors
and one scaled copy. At a scaled cut above the original integer,
all unscaled divisors are counted. -/
theorem prefix_mul_eq {m p t : ℕ} (hm : 0 < m) (hp : p.Prime)
    (fresh : ¬ p ∣ m) (hcut : m < p*t) :
    divisorPrefix (m*p) (p*t) = sigma m + p * divisorPrefix m t := by
  let ds := (m*p).divisors.filter (· < p*t)
  have split : (∑ d ∈ ds.filter (p ∣ ·), d) + (∑ d ∈ ds.filter (fun d => ¬ p ∣ d), d) =
      divisorPrefix (m*p) (p*t) := by
    simpa only [ds, divisorPrefix, id_eq] using sum_filter_add_sum_filter_not ds (p ∣ ·) id
  have old : ds.filter (fun d => ¬ p ∣ d) = m.divisors := by
    ext d
    simp only [ds, mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨h, _⟩, _⟩, np⟩
      exact ⟨(((hp.coprime_iff_not_dvd).2 np).symm).dvd_mul_right.mp h, hm.ne'⟩
    · rintro ⟨h, _⟩
      refine ⟨⟨⟨h.trans (dvd_mul_right m p), (Nat.mul_pos hm hp.pos).ne'⟩,
        (Nat.le_of_dvd hm h).trans_lt hcut⟩, fun hd => fresh (hd.trans h)⟩
  have scaled : ds.filter (p ∣ ·) = (m.divisors.filter (· < t)).image (p * ·) := by
    ext d
    constructor
    · intro hd
      obtain ⟨hds, e, rfl⟩ := mem_filter.mp hd
      obtain ⟨hdiv, hsmall⟩ := mem_filter.mp hds
      obtain ⟨f, hf⟩ := Nat.dvd_of_mem_divisors hdiv
      have ediv : e ∣ m := by
        refine ⟨f, Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
        calc
          p*m = m*p := by ac_rfl
          _ = p*e*f := hf
          _ = p*(e*f) := by ac_rfl
      exact mem_image.mpr ⟨e, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨ediv, hm.ne'⟩,
        Nat.lt_of_mul_lt_mul_left hsmall⟩, rfl⟩
    · intro hd
      obtain ⟨e, he, rfl⟩ := mem_image.mp hd
      obtain ⟨hdiv, hsmall⟩ := mem_filter.mp he
      have ep : p * e ∣ m*p := by
        simpa only [mul_comm p] using mul_dvd_mul_right (Nat.dvd_of_mem_divisors hdiv) p
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨ep, (Nat.mul_pos hm hp.pos).ne'⟩, Nat.mul_lt_mul_of_pos_left hsmall hp.pos⟩,
        dvd_mul_right p e⟩
  have scaledSum : (∑ d ∈ (m.divisors.filter (· < t)).image (p * ·), d) =
      p * divisorPrefix m t := by
    rw [sum_image]
    · exact (mul_sum _ _ _).symm
    · intro x _ y _ heq
      exact Nat.eq_of_mul_eq_mul_left hp.pos heq
  rw [old, scaled, scaledSum, ← sigma, add_comm] at split
  exact split.symm

/-- Hypotheses maintained along a prime chain that stays deficient. The
cut exceeds `m/P`, and every prime factor of `m` is at most `sigma m / D`. -/
structure SparseSeed (P m D t : ℕ) : Prop where
  m_pos : 0 < m
  d_pos : 0 < D
  deficit : sigma m + D = 2*m
  critical : P*D ≤ sigma m
  cutoff : m < P*t
  primeBound : ∀ q : ℕ, q.Prime → q ∣ m → q*D ≤ sigma m
  sparse : 2*(divisorPrefix m t + D) < t

/-- Bertrand's postulate supplies a fresh prime and reduces the relative
deficit by at least half. The sum of the divisor prefix and the deficit
scales exactly, so the normalized gap does not disappear. -/
theorem sparse_seed_step {P m D t : ℕ} (hP : 0 < P) (h : SparseSeed P m D t) :
    ∃ p D' : ℕ, p.Prime ∧ (¬ p ∣ m) ∧ SparseSeed P (m*p) D' (t*p) ∧
      divisorPrefix (m*p) (t*p) + D' = p*(divisorPrefix m t + D) ∧ 2*D' ≤ p*D := by
  have hfloor : P ≤ sigma m / D := (Nat.le_div_iff_mul_le h.d_pos).2 h.critical
  obtain ⟨p, hp, hbelow, habove⟩ := Nat.exists_prime_lt_and_le_two_mul (sigma m / D) (by omega)
  have pP : P ≤ p := by omega
  have hprod : sigma m < p*D := (Nat.div_lt_iff_lt_mul h.d_pos).1 hbelow
  have fresh : ¬p ∣ m := fun dv => hprod.not_ge (h.primeBound p hp dv)
  have qbound : p*D ≤ 2*sigma m := by
    calc
      p*D ≤ (2*(sigma m/D))*D := Nat.mul_le_mul_right _ habove
      _ = 2*((sigma m/D)*D) := by ring
      _ ≤ 2*sigma m := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  let D' := p*D-sigma m
  have hd' : D' + sigma m = p*D := Nat.sub_add_cancel hprod.le
  have small : D' ≤ sigma m := by omega
  have halve : 2*D' ≤ p*D := by omega
  have sm : sigma (m*p) = sigma m*(p+1) := by
    have cop : m.Coprime p := ((hp.coprime_iff_not_dvd).2 fresh).symm
    unfold sigma
    rw [cop.sum_divisors_mul, hp.sum_divisors]
  have deficit' : sigma (m*p) + D' = 2*(m*p) := by
    rw [sm]
    calc
      sigma m*(p+1) + D' = sigma m*p + (D'+sigma m) := by ring
      _ = (sigma m+D)*p := by rw [hd']; ring
      _ = 2*(m*p) := by rw [h.deficit]; ring
  have cutoff' : m < p*t := h.cutoff.trans_le (Nat.mul_le_mul_right _ pP)
  have eqGap : divisorPrefix (m*p) (t*p) + D' = p*(divisorPrefix m t + D) := by
    rw [mul_comm t p, prefix_mul_eq h.m_pos hp fresh cutoff']
    calc
      sigma m + p*divisorPrefix m t + D' = p*divisorPrefix m t + (D' + sigma m) := by ring
      _ = p*(divisorPrefix m t+D) := by rw [hd']; ring
  refine ⟨p, D', hp, fresh, ⟨Nat.mul_pos h.m_pos hp.pos, by omega, deficit', ?_, ?_, ?_, ?_⟩,
    eqGap, halve⟩
  · rw [sm]
    exact (Nat.mul_le_mul pP small).trans (by
      rw [mul_comm p (sigma m)]
      exact Nat.mul_le_mul_left _ (Nat.le_succ p))
  · rw [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right h.cutoff hp.pos
  · intro q hq hqd
    have qle : q ≤ p := by
      rcases hq.dvd_mul.mp hqd with inOld | inNew
      · have : q ≤ sigma m / D := (Nat.le_div_iff_mul_le h.d_pos).2 (h.primeBound q hq inOld)
        omega
      · exact Nat.le_of_dvd hp.pos inNew
    rw [sm]
    exact (Nat.mul_le_mul qle small).trans (by
      rw [mul_comm p (sigma m)]
      exact Nat.mul_le_mul_left _ (Nat.le_succ p))
  · rw [eqGap]
    convert Nat.mul_lt_mul_of_pos_left h.sparse hp.pos using 1 <;> ring

/-- There are arbitrarily long prime chains whose relative deficit halves at
each step and whose normalized divider-prefix margin remains fixed. -/
theorem sparse_seed_iterate {P m₀ D₀ t₀ : ℕ} (hP : 0 < P)
    (h : SparseSeed P m₀ D₀ t₀) (k : ℕ) :
    ∃ m D t r : ℕ, SparseSeed P m D t ∧ m = m₀*r ∧ t = t₀*r ∧
      divisorPrefix m t + D = (divisorPrefix m₀ t₀ + D₀)*r ∧
      2^k * D ≤ D₀*r ∧ 2^k ≤ r := by
  induction k with
  | zero =>
      refine ⟨m₀,D₀,t₀,1,h,by simp,by simp,by simp,by simp,by simp⟩
  | succ k ih =>
      obtain ⟨m,D,t,r,hs,hm,ht,hgap,hdef,hsize⟩ := ih
      obtain ⟨p,D',hp,_,hn,heq,half⟩ := sparse_seed_step hP hs
      refine ⟨m*p,D',t*p,r*p,hn,?_,?_,?_,?_,?_⟩
      · rw [hm, mul_assoc]
      · rw [ht, mul_assoc]
      · rw [heq, hgap]; ring
      · calc
          2^(k+1)*D' = 2^k*(2*D') := by rw [pow_succ]; ring
          _ ≤ 2^k*(p*D) := Nat.mul_le_mul_left _ half
          _ = p*(2^k*D) := by ring
          _ ≤ p*(D₀*r) := Nat.mul_le_mul_left _ hdef
          _ = D₀*(r*p) := by ring
      · rw [pow_succ]
        exact Nat.mul_le_mul hsize hp.two_le

end WeirdPrefixWindows

#print axioms WeirdPrefixWindows.sparse_seed_iterate

namespace WeirdPrefixWindows

private def firstSparse : ℕ := 2^13 * 36979 * 41729 * 99689

private lemma firstPrime : Nat.Prime 36979 := by norm_num
private lemma secondPrime : Nat.Prime 41729 := by norm_num
private lemma thirdPrime : Nat.Prime 99689 := by norm_num

private lemma sigma_firstSparse : sigma firstSparse = 2520346886620758000 := by
  unfold firstSparse sigma
  rw [Nat.Coprime.sum_divisors_mul (by decide : (2^13 * 36979 * 41729).Coprime 99689),
    Nat.Coprime.sum_divisors_mul (by decide : (2^13 * 36979).Coprime 41729),
    Nat.Coprime.sum_divisors_mul (by decide : (2^13).Coprime 36979),
    firstPrime.sum_divisors, secondPrime.sum_divisors, thirdPrime.sum_divisors,
    Nat.sum_divisors_prime_pow Nat.prime_two]
  decide +kernel

private lemma prefix_firstSparse : divisorPrefix firstSparse 36979 = 16383 := by
  have hdiv : firstSparse.divisors.filter (· < 36979) = (2^13 : ℕ).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, firstSparse]
    constructor
    · rintro ⟨⟨div, _⟩, small⟩
      have co1 : d.Coprime 36979 := ((firstPrime.coprime_iff_not_dvd).2 (by
        intro h
        have pp := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos div (by decide)) h
        omega)).symm
      have co2 : d.Coprime 41729 := ((secondPrime.coprime_iff_not_dvd).2 (by
        intro h
        have pp := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos div (by decide)) h
        omega)).symm
      have co3 : d.Coprime 99689 := ((thirdPrime.coprime_iff_not_dvd).2 (by
        intro h
        have pp := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos div (by decide)) h
        omega)).symm
      exact ⟨co1.dvd_mul_right.mp (co2.dvd_mul_right.mp (co3.dvd_mul_right.mp div)), by decide⟩
    · rintro ⟨hd, _⟩
      refine ⟨⟨?_, by decide⟩, (Nat.le_of_dvd (by decide) hd).trans_lt (by decide)⟩
      exact hd.trans ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
  unfold divisorPrefix
  rw [hdiv, Nat.sum_divisors_prime_pow Nat.prime_two]
  decide +kernel

private lemma sparse_example : SparseSeed 100000000000000 firstSparse 16 36979 := by
  refine ⟨by decide, by decide, by rw [sigma_firstSparse]; decide,
    by rw [sigma_firstSparse]; decide, by decide, ?_, by rw [prefix_firstSparse]; decide⟩
  intro q hq hqd
  unfold firstSparse at hqd
  rw [sigma_firstSparse]
  rcases hq.dvd_mul.mp hqd with a | b
  · rcases hq.dvd_mul.mp a with c | d
    · rcases hq.dvd_mul.mp c with e | f
      · have := Nat.le_of_dvd (by decide : 0 < (2:ℕ)) (hq.dvd_of_dvd_pow e)
        omega
      · have := Nat.le_of_dvd (by decide : 0 < (36979:ℕ)) f
        omega
    · have := Nat.le_of_dvd (by decide : 0 < (41729:ℕ)) d
      omega
  · have := Nat.le_of_dvd (by decide : 0 < (99689:ℕ)) b
    omega

/-- An explicit infinite family of increasingly near-abundant deficient
integers with a persistent divisor-prefix gap of fixed relative width. -/
theorem exists_sparse_deficient (k : ℕ) :
    ∃ m D t r : ℕ, 0 < D ∧ sigma m + D = 2*m ∧ m = 1260173443310379008*r ∧
      t = 36979*r ∧ divisorPrefix m t + D = 16399*r ∧ 2^k*D ≤ 16*r ∧ 2^k ≤ r := by
  obtain ⟨m,D,t,r,h,hm,ht,hgap,hdef,hr⟩ :=
    sparse_seed_iterate (by decide) sparse_example k
  exact ⟨m,D,t,r,h.d_pos,h.deficit,hm,ht,by rwa [prefix_firstSparse] at hgap,hdef,hr⟩

end WeirdPrefixWindows

#print axioms WeirdPrefixWindows.exists_sparse_deficient

namespace WeirdPrefixWindows

open Finset

/-- Each complementary divisor just above `m/a` contributes at least `a/C`
to the divisor prefix. Distinct complementary divisors yield distinct terms. -/
theorem prefix_lb_from_complement_band {m a C : ℕ} {s : Finset ℕ}
    (hm : 0 < m) (band : ∀ d ∈ s, d ∣ m ∧ m < a*d ∧ a*d ≤ C*m) :
    s.card*a ≤ C*divisorPrefix m a := by
  let ds := s.image (fun d => m/d)
  have facts (d : ℕ) (hd : d ∈ s) : 0 < d ∧ 0 < m/d ∧ (m/d)*d = m := by
    have div := (band d hd).1
    have h := Nat.div_mul_cancel div
    refine ⟨Nat.pos_of_dvd_of_pos div hm, ?_, h⟩
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0, zero_mul] at h
    exact hm.ne' h.symm
  have sub : ds ⊆ m.divisors.filter (· < a) := by
    intro d hd
    obtain ⟨e, he, rfl⟩ := mem_image.mp hd
    obtain ⟨ep, _, eq⟩ := facts e he
    have above := (band e he).2.1
    rw [← eq] at above
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨e, eq.symm⟩, hm.ne'⟩,
      Nat.lt_of_mul_lt_mul_right above⟩
  have eqSum : (∑ d ∈ ds, d) = ∑ d ∈ s, m/d := by
    dsimp only [ds]
    apply sum_image
    intro i hi j hj eq
    obtain ⟨_, pos, h₁⟩ := facts i hi
    obtain ⟨_, _, h₂⟩ := facts j hj
    change m/i = m/j at eq
    exact Nat.eq_of_mul_eq_mul_left pos (by rw [h₁, eq, h₂])
  calc
    s.card*a = ∑ _ ∈ s, a := by simp
    _ ≤ ∑ d ∈ s, C*(m/d) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨pos, _, eq⟩ := facts d hd
      have cap : a*d ≤ C*((m/d)*d) := by rw [eq]; exact (band d hd).2.2
      rw [← mul_assoc] at cap
      exact Nat.le_of_mul_le_mul_right cap pos
    _ = C*(∑ d ∈ ds, d) := by rw [eqSum, mul_sum]
    _ ≤ C*divisorPrefix m a := Nat.mul_le_mul_left _ (sum_le_sum_of_subset sub)

end WeirdPrefixWindows

#print axioms WeirdPrefixWindows.prefix_lb_from_complement_band

namespace WeirdPrefixWindows

/-- A macroscopic sparse prefix gives a whole terminal prime window once the
smaller cut, on the scale of the deficit, has at most half its value in divisors.
The constants leave slack for rounding both cuts and the prime interval. -/
theorem weird_of_two_scale_gap {m D t q : ℕ} (hm : 0 < m) (hDpos : 0 < D)
    (hD : sigma m + D = 2*m) (hp : q.Prime) (fresh : ¬ q ∣ m)
    (tpos : 0 < t) (tcap : 100*t ≤ sigma m)
    (upperSparse : 20*divisorPrefix m t ≤ 9*t)
    (lowerSparse : let a := t*D / (sigma m-t) + 1; 2*divisorPrefix m a ≤ a-1)
    (positive : D*q < sigma m)
    (fromLow : 97*t < 100*(sigma m-D*q))
    (toHigh : 100*(sigma m-D*q) < 99*t) : (m*q).Weird := by
  let S := sigma m
  let B := S-t
  let e := S-D*q
  let a := t*D/B+1
  change 100*t ≤ S at tcap
  change D*q < S at positive
  change 97*t < 100*e at fromLow
  change 100*e < 99*t at toHigh
  change 2*divisorPrefix m a ≤ a-1 at lowerSparse
  have Bs : B+t = S := Nat.sub_add_cancel (by omega)
  have Bpos : 0 < B := by omega
  have et : e < t := by omega
  have eqE : e+D*q = S := Nat.sub_add_cancel positive.le
  have qB : B < D*q := by omega
  have aP : t*D < a*B := (Nat.div_lt_iff_lt_mul Bpos).mp (by dsimp only [a]; omega)
  have tqa : t < q*a := by
    have bound : t*D < (q*a)*D := by
      calc
        t*D < a*B := aP
        _ ≤ a*(D*q) := Nat.mul_le_mul_left _ qB.le
        _ = (q*a)*D := by ring
    exact Nat.lt_of_mul_lt_mul_right bound
  have lowB : (2*divisorPrefix m a)*B ≤ t*D := by
    refine (Nat.mul_le_mul_right B lowerSparse).trans ?_
    change ((t*D/B+1)-1)*B ≤ t*D
    rw [add_tsub_cancel_right]
    exact Nat.div_mul_le_self _ _
  have lowqB : (2*(q*divisorPrefix m a))*B ≤ t*S := by
    calc
      _ = q*((2*divisorPrefix m a)*B) := by ring
      _ ≤ q*(t*D) := Nat.mul_le_mul_left _ lowB
      _ = t*(D*q) := by ring
      _ ≤ t*S := Nat.mul_le_mul_left _ positive.le
  have SB : 99*S ≤ 100*B := by omega
  have multBound : (198*(q*divisorPrefix m a))*B ≤ (100*t)*B := by
    calc
      _ = 99*((2*(q*divisorPrefix m a))*B) := by ring
      _ ≤ 99*(t*S) := Nat.mul_le_mul_left _ lowqB
      _ = t*(99*S) := by ring
      _ ≤ t*(100*B) := Nat.mul_le_mul_left _ SB
      _ = _ := by ring
  have lowq := Nat.le_of_mul_le_mul_right multBound Bpos
  apply weird_of_window (a := a) (b := t) (l := q) (h := q) hm hD hp fresh le_rfl le_rfl
  · change S < D*q+t; omega
  · change S < (D+a)*q
    have qa : e < a*q := by rw [mul_comm a]; exact et.trans tqa
    rw [Nat.add_mul]
    omega
  · change D*q + (divisorPrefix m t+q*divisorPrefix m a) < S
    omega

end WeirdPrefixWindows

#print axioms WeirdPrefixWindows.weird_of_two_scale_gap
