module

public import DeficientChainGrowth
public import DeficientFinalPrime

@[expose] public section

/-!
The exact natural-number deficit and reciprocal threshold on a fixed
tuned list, and its application to the final-prime theorem.
-/

namespace DeficientSeedAssembly

open WeirdPrefixWindows DeficientPrefix DeficientCutBudgets DeficientChainGrowth
open DeficientOverlap DeficientTagRatios DeficientExceptional
open DeficientEntrance

def deficit (m : ℕ) : ℕ := 2*m - sigma m

noncomputable def seedRatio (m : ℕ) : ℝ := (sigma m : ℝ) / deficit m

structure EntranceSeed (ps : List ℕ) (X : ℕ → ℝ) : Prop where
  positive : 0 < deficit (seedAt core ps 5)
  ratio_eq : X 5 = seedRatio (seedAt core ps 5)

theorem deficit_balance {m : ℕ} (hD : 0 < deficit m) :
    sigma m + deficit m = 2*m := by
  unfold deficit at hD ⊢
  omega

private theorem threshold_fraction {S D p : ℝ} (hD : 0 < D) (hp : S/D < p) :
    S*(p+1)/(D*p-S) = threshold (S/D) p := by
  have hP := (sub_pos.mpr hp).ne'
  have h := (div_lt_iff₀ hD).mp hp
  have hDen : D*p-S ≠ 0 := by
    apply (sub_pos.mpr _).ne'
    simpa only [mul_comm] using h
  unfold threshold
  field_simp [hD.ne', hP, hDen]
  ring

/-- All natural subtractions are exact at an entrant above its threshold. -/
theorem seed_step {m p : ℕ} (hD : 0 < deficit m) (hp : p.Prime) (hfresh : ¬p ∣ m)
    (hgap : seedRatio m < (p : ℝ)) :
    sigma (m*p) = sigma m*(p+1) ∧
    deficit (m*p) = deficit m*p - sigma m ∧
    sigma m < deficit m*p ∧ 0 < deficit (m*p) ∧
    seedRatio (m*p) = threshold (seedRatio m) p := by
  have hs : sigma (m*p) = sigma m*(p+1) := by
    have hc := ((hp.coprime_iff_not_dvd).2 hfresh).symm
    unfold sigma
    rw [hc.sum_divisors_mul, hp.sum_divisors]
  have hDr : (0 : ℝ) < deficit m := by exact_mod_cast hD
  have hlt : sigma m < deficit m*p := by
    have h := (div_lt_iff₀ hDr).mp hgap
    rw [mul_comm] at h
    exact_mod_cast h
  have hbalance : 2*(m*p) = sigma (m*p) + (deficit m*p - sigma m) := calc
    _ = (sigma m+deficit m)*p := by rw [deficit_balance hD]; ring
    _ = sigma m*p + (sigma m+(deficit m*p-sigma m)) := by
      rw [Nat.add_sub_of_le hlt.le, add_mul]
    _ = _ := by rw [hs]; ring
  have hNew : deficit (m*p) = deficit m*p - sigma m := by
    change 2*(m*p)-sigma (m*p) = deficit m*p-sigma m
    omega
  have hNewPos : 0 < deficit (m*p) := by rw [hNew]; exact Nat.sub_pos_of_lt hlt
  refine ⟨hs, hNew, hlt, hNewPos, ?_⟩
  unfold seedRatio
  rw [hs, hNew, Nat.cast_sub hlt.le]
  push_cast
  exact threshold_fraction hDr hgap

private theorem ordinary_gap {ps : List ℕ} {X : ℕ → ℝ}
    (hE : DeficientTagRatios.Entrance (oneBased ps) X)
    (hP : Prefix (oneBased ps) X (ps.length-1)) {i : ℕ}
    (hi : 6 ≤ i) (hiN : i ≤ ps.length-1) :
    X (i-1) < (oneBased ps i : ℝ) := by
  have hsize := size_on_prefix hE hP (by omega : 5 ≤ i-1) (by omega : i-1 ≤ ps.length-1)
  have hpos : 0 < X (i-1) := (by positivity : 0 < (10 : ℝ)^12).trans_le hsize
  have hl := (hP.step i hi hiN).1.1
  linarith only [hl, Real.rpow_pos_of_pos hpos (exponent i)]

theorem ordinary_seed_ratios {ps : List ℕ} {X : ℕ → ℝ}
    (hE : DeficientTagRatios.Entrance (oneBased ps) X)
    (hP : Prefix (oneBased ps) X (ps.length-1)) (h5 : EntranceSeed ps X)
    (hf : FreshPrimes core ps) {i : ℕ} (hi : 5 ≤ i) (hiN : i ≤ ps.length-1) :
    0 < deficit (seedAt core ps i) ∧ X i = seedRatio (seedAt core ps i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : i = 5
    · subst i
      exact ⟨h5.positive, h5.ratio_eq⟩
    have hj : i-1 < ps.length := by omega
    obtain ⟨hd, hx⟩ := ih (i-1) (by omega) (by omega) (by omega)
    obtain ⟨hq, hqf⟩ := hf _ hj
    have hgt := ordinary_gap hE hP (by omega : 6 ≤ i) hiN
    rw [hx] at hgt
    have hstep := seed_step hd hq hqf (by simpa only [oneBased] using hgt)
    have hseed : seedAt core ps i = seedAt core ps (i-1) * entrant ps (i-1) := by
      nth_rewrite 1 [show i=(i-1)+1 by omega]
      exact seedAt_succ core ps (i-1)
    refine ⟨?_, ?_⟩
    · rw [hseed]
      exact hstep.2.2.2.1
    · rw [hseed, hstep.2.2.2.2, ← hx]
      exact (hP.step i (by omega) hiN).2

/-- The selected band and its integer tag give the exact tuning ratio. -/
theorem final_tuning {ps : List ℕ} {X : ℕ → ℝ} (hn : 8 ≤ ps.length)
    (hE : DeficientTagRatios.Entrance (oneBased ps) X)
    (hP : Prefix (oneBased ps) X (ps.length-1)) (hT : InFinalTarget ps X) :
    let j := ps.length-1
    let B := sameParityProduct ps j
    let p := entrant ps j
    X j < (p : ℝ) ∧
      1 ≤ threshold (X j) p / ((B : ℝ)*p) ∧
      threshold (X j) p / ((B : ℝ)*p) < 251/250 := by
  have ht := tag_matches ps (j := ps.length-1) (by omega)
  rw [show (ps.length-1)+1=ps.length by omega] at ht
  have hT' := hT
  unfold InFinalTarget oneBased at hT'
  rw [ht] at hT'
  have hsize := size_on_prefix hE hP (by omega : 5 ≤ ps.length-1) le_rfl
  have hB := tag_pos hP (i := ps.length) (by omega)
  change 0 < tag (fun k => entrant ps (k-1)) ps.length at hB
  rw [ht] at hB
  exact DeficientTagged.tuned_ratio ((by norm_num : (2000 : ℝ) ≤ 10^12).trans hsize) hB hT'

/-- The actual final seed has the tuned reciprocal ratio and remains deficient. -/
theorem final_seed_ratio {ps : List ℕ} {X : ℕ → ℝ} (hn : 8 ≤ ps.length)
    (hE : DeficientTagRatios.Entrance (oneBased ps) X)
    (hP : Prefix (oneBased ps) X (ps.length-1)) (h5 : EntranceSeed ps X)
    (hT : InFinalTarget ps X) (hf : FreshPrimes core ps) :
    let m := seedAt core ps ps.length
    let j := ps.length-1
    0 < deficit m ∧ seedRatio m = threshold (X j) (entrant ps j) ∧ (10 : ℝ)^500 ≤ seedRatio m := by
  let j := ps.length-1
  have hlen : j+1=ps.length := by dsimp [j]; omega
  have hj : j < ps.length := by omega
  obtain ⟨hd, hX⟩ := ordinary_seed_ratios hE hP h5 hf (i := j) (by dsimp [j]; omega) le_rfl
  have hgt : X j < (entrant ps j : ℝ) := (final_tuning hn hE hP hT).1
  have hgt' : seedRatio (seedAt core ps j) < (entrant ps j : ℝ) := hX ▸ hgt
  obtain ⟨hp, hpf⟩ := hf j hj
  have hs := seed_step hd hp hpf hgt'
  have hseed := seedAt_succ core ps j
  rw [hlen] at hseed
  change 0 < deficit (seedAt core ps ps.length) ∧
    seedRatio (seedAt core ps ps.length) = threshold (X j) (entrant ps j) ∧
    (10 : ℝ)^500 ≤ seedRatio (seedAt core ps ps.length)
  rw [hseed, hs.2.2.2.2, ← hX]
  refine ⟨hs.2.2.2.1, rfl, ?_⟩
  have hhigh : (10 : ℝ)^502 ≤ X j :=
    hE.1.le.trans (entrance_threshold_le hE hP (by dsimp [j]; omega) le_rfl)
  have hscale : (10 : ℝ)^500 ≤ X j :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by decide : 500 ≤ (502 : ℕ))).trans hhigh
  have hpos : 0 < X j := (by positivity : 0 < (10 : ℝ)^500).trans_le hscale
  have ht : X j ≤ threshold (X j) (entrant ps j) := by
    unfold threshold
    exact le_add_of_nonneg_right
      (div_nonneg (mul_nonneg hpos.le (by linarith only [hpos])) (sub_pos.mpr hgt).le)
  exact hscale.trans ht

theorem core_factorization :
    core.factorization = Finsupp.single 2 13 + Finsupp.single 36979 1 +
      Finsupp.single 41729 1 + Finsupp.single 99689 1 := by
  have hp₁ : Nat.Prime 36979 := by norm_num
  have hp₂ : Nat.Prime 41729 := by norm_num
  have hp₃ : Nat.Prime 99689 := by norm_num
  unfold core
  rw [Nat.factorization_mul (by decide : (2^13*36979*41729 : ℕ) ≠ 0)
      (by decide : (99689 : ℕ) ≠ 0),
    Nat.factorization_mul (by decide : (2^13*36979 : ℕ) ≠ 0) (by decide : (41729 : ℕ) ≠ 0),
    Nat.factorization_mul (by decide : (2^13 : ℕ) ≠ 0) (by decide : (36979 : ℕ) ≠ 0),
    Nat.prime_two.factorization_pow, hp₁.factorization, hp₂.factorization, hp₃.factorization]

private theorem core_prime_dvd {r : ℕ} (hr : r.Prime) (hd : r ∣ core) :
    r = 2 ∨ r = 36979 ∨ r = 41729 ∨ r = 99689 := by
  unfold core at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with ((hd | hd) | hd) | hd
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow hd))
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 hd))
  · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 hd)))
  · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 hd)))

private theorem prime_dvd_seed {ps : List ℕ} {r : ℕ} (hr : r.Prime) {i : ℕ}
    (hd : r ∣ seedAt core ps i) : r ∣ core ∨ ∃ k < i, r ∣ entrant ps k := by
  induction i with
  | zero => exact Or.inl (by simpa [seedAt, fullProduct] using hd)
  | succ i ih =>
    rw [seedAt_succ] at hd
    rcases hr.dvd_mul.mp hd with hd | hd
    · rcases ih hd with hc | ⟨k, hk, hk'⟩
      · exact Or.inl hc
      · exact Or.inr ⟨k, by omega, hk'⟩
    · exact Or.inr ⟨i, by omega, hd⟩

theorem list_primes {ps : List ℕ} {X : ℕ → ℝ}
    (hP : Prefix (oneBased ps) X (ps.length-1)) (hLast : (oneBased ps ps.length).Prime) :
    ∀ j < ps.length, (entrant ps j).Prime := by
  intro j hj
  by_cases h : j+1=ps.length
  · simpa only [oneBased, ← h, Nat.add_sub_cancel] using hLast
  · simpa only [oneBased, Nat.add_sub_cancel] using hP.prime (j+1) (by omega) (by omega)

private theorem entrant_strict {ps : List ℕ} (hg : Growth ps)
    (hp : ∀ j < ps.length, (entrant ps j).Prime)
    {i j : ℕ} (hij : i < j) (hj : j < ps.length) : entrant ps i < entrant ps j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hdouble := hg.double j hj
    have hpos := (hp j (by omega)).pos
    have hnext : entrant ps j < entrant ps (j+1) := by omega
    by_cases h : i=j
    · simpa only [h] using hnext
    exact (ih (by omega) (by omega)).trans hnext

private theorem entrant_first_le {ps : List ℕ} (hg : Growth ps)
    (hp : ∀ j < ps.length, (entrant ps j).Prime) {j : ℕ} (hj : j < ps.length) :
    entrant ps 0 ≤ entrant ps j := by
  by_cases h : j=0
  · rw [h]
  exact (entrant_strict hg hp (by omega : 0 < j) hj).le

theorem fresh_from_growth {ps : List ℕ} (hg : Growth ps)
    (hp : ∀ j < ps.length, (entrant ps j).Prime) : FreshPrimes core ps := by
  intro j hj
  refine ⟨hp j hj, ?_⟩
  intro hd
  rcases prime_dvd_seed (hp j hj) hd with hc | ⟨k, hk, hkd⟩
  · have hsmall : entrant ps j ≤ 99689 := by
      rcases core_prime_dvd (hp j hj) hc with h | h | h | h <;> omega
    have hb := entrant_first_le hg hp hj
    have hfirst := hg.first
    omega
  · have heq := (Nat.prime_dvd_prime_iff_eq (hp j hj) (hp k (by omega))).1 hkd
    exact (entrant_strict hg hp hk hj).ne heq.symm

theorem seed_pos {ps : List ℕ} (hf : FreshPrimes core ps) {i : ℕ}
    (hi : i ≤ ps.length) : 0 < seedAt core ps i :=
  Nat.mul_pos (by decide : 0 < core) (fullProduct_pos hf hi)

theorem exponent_profile {ps : List ℕ} (hf : FreshPrimes core ps) (hg : Growth ps)
    {i : ℕ} (hi : i ≤ ps.length) :
    (seedAt core ps i).factorization 2 = 13 ∧
    ∀ r : ℕ, r.Prime → r ∣ seedAt core ps i → r ≠ 2 →
      (seedAt core ps i).factorization r = 1 ∧ r ≤ entrant ps (ps.length-1) := by
  have hlen := hg.length
  have hlast : ps.length-1 < ps.length := by omega
  have hprime (j : ℕ) (hj : j < ps.length) := (hf j hj).1
  have hlarge (j : ℕ) (hj : j < ps.length) : 99689 < entrant ps j := by
    have h1 := hg.first
    have h2 := entrant_first_le hg hprime hj
    omega
  induction i with
  | zero =>
    have heq : seedAt core ps 0 = core := by simp [seedAt, fullProduct]
    rw [heq, core_factorization]
    constructor
    · norm_num [Finsupp.add_apply, Finsupp.single_apply]
    · intro r hr hrm hr2
      have hh := hlarge _ hlast
      rcases core_prime_dvd hr hrm with h | h | h | h
      · exact (hr2 h).elim
      all_goals subst r; constructor
      all_goals first | omega | norm_num [Finsupp.add_apply, Finsupp.single_apply]
  | succ i ih =>
    have hi' : i < ps.length := by omega
    obtain ⟨hTwo, hOdd⟩ := ih hi'.le
    obtain ⟨hp, hpf⟩ := hf i hi'
    rw [seedAt_succ, Nat.factorization_mul (seed_pos hf hi'.le).ne' hp.ne_zero]
    constructor
    · have hnp : ¬2 ∣ entrant ps i := by
        intro hd
        have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd
        have hh := hlarge i hi'
        omega
      simp only [Finsupp.add_apply, hTwo, Nat.factorization_eq_zero_of_not_dvd hnp, add_zero]
    · intro r hr hrm hr2
      by_cases heq : r=entrant ps i
      · subst r
        constructor
        · simp only [Finsupp.add_apply, hp.factorization_self,
            Nat.factorization_eq_zero_of_not_dvd hpf, zero_add]
        · have hle : i ≤ ps.length-1 := by omega
          by_cases he : i=ps.length-1
          · rw [he]
          exact (entrant_strict hg hprime (lt_of_le_of_ne hle he) hlast).le
      · have hnp : ¬r ∣ entrant ps i :=
          fun hd => heq ((Nat.prime_dvd_prime_iff_eq hr hp).1 hd)
        obtain ⟨he, hbound⟩ := hOdd r hr ((hr.dvd_mul.mp hrm).resolve_right hnp) hr2
        simpa only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnp, add_zero] using
          And.intro he hbound

private theorem primitiveWeird_of_tuned_list_with_terminal_estimate {ps : List ℕ} {X : ℕ → ℝ}
    (hn : 8 ≤ ps.length) (hE : DeficientTagRatios.Entrance (oneBased ps) X)
    (hP : Prefix (oneBased ps) X (ps.length-1)) (h5 : EntranceSeed ps X)
    (hT : InFinalTarget ps X) (hLast : (oneBased ps ps.length).Prime)
    (he : DeficientCutBudgets.Entrance ps) (hEstimate : SchoenfeldTheta ∨ RestrictedVariance202) :
    let m := seedAt core ps ps.length
    let j := ps.length-1
    let U := largeCut cut ps ps.length
    let V := parityCut cut ps (1-j%2) ps.length
    ∃ q : ℕ, DeficientFinalPrime.ExcessData m (deficit m) U V (entrant ps j) q ∧
      ¬q ∣ m ∧ Erdos470.PrimitiveWeird (m*q) := by
  let n := ps.length
  let j := n-1
  let m := seedAt core ps n
  let B := sameParityProduct ps j
  let p := entrant ps j
  let U := largeCut cut ps n
  let V := parityCut cut ps (1-j%2) n
  change ∃ q : ℕ, DeficientFinalPrime.ExcessData m (deficit m) U V p q ∧
    ¬q ∣ m ∧ Erdos470.PrimitiveWeird (m*q)
  have hlen : j+1=ps.length := by dsimp [j,n]; omega
  have hj : j < ps.length := by omega
  have hg := growth hn hE hP hT hLast
  have hf := fresh_from_growth hg (list_primes hP hLast)
  obtain ⟨hd, hFinal, hscale⟩ := final_seed_ratio hn hE hP h5 hT hf
  have hTune : 1 ≤ seedRatio m / ((B : ℝ)*p) ∧
      seedRatio m / ((B : ℝ)*p) < 251/250 := by
    rw [show seedRatio m = threshold (X j) (entrant ps j) from hFinal]
    exact (final_tuning hn hE hP hT).2
  obtain ⟨⟨_, hprefixU⟩, hparity, hcut, hlo, hhi⟩ :=
    chain_cut_budgets hn hE hP hT hLast hf he (le_rfl : n ≤ ps.length)
  have hprefixV : 50*divisorPrefix m V < 23*V := (hparity (1-j%2) (by omega)).2
  have hu0 : 5/(10 : ℝ)^15 < (U : ℝ)/sigma m := by
    have h : ((5/(10 : ℚ)^15 : ℚ) : ℝ) < (((U : ℚ)/sigma m : ℚ) : ℝ) := Rat.cast_lt.mpr hlo
    push_cast at h
    exact h
  have hu1 : (U : ℝ)/sigma m < 1/100 := by
    have h : (((U : ℚ)/sigma m : ℚ) : ℝ) < ((1/100 : ℚ) : ℝ) := Rat.cast_lt.mpr hhi
    push_cast at h
    exact h
  have hcutEq := final_cut_split ps j
  rw [hlen] at hcutEq
  obtain ⟨hTwo, hOdd⟩ := exponent_profile hf hg (le_rfl : n ≤ ps.length)
  have hB := tag_at_least_two hf (j := j) (by dsimp [j,n]; omega) hj.le
  rcases hEstimate with hTheta | hVar
  · exact DeficientFinalPrime.primitiveWeird_of_final_prime
      (seed_pos hf le_rfl) hd (deficit_balance hd)
      (hf j hj).1 hB hscale hTheta hcutEq hu0 hu1 hTune hcut hprefixU hprefixV hTwo hOdd
  · exact DeficientFinalPrime.primitiveWeird_of_final_prime_of_restricted_variance
      (seed_pos hf le_rfl) hd (deficit_balance hd)
      (hf j hj).1 hB hscale hVar hcutEq hu0 hu1 hTune hcut hprefixU hprefixV hTwo hOdd

theorem primitiveWeird_of_tuned_list {ps : List ℕ} {X : ℕ → ℝ}
    (hn : 8 ≤ ps.length) (hE : DeficientTagRatios.Entrance (oneBased ps) X)
    (hP : Prefix (oneBased ps) X (ps.length-1)) (h5 : EntranceSeed ps X)
    (hT : InFinalTarget ps X) (hLast : (oneBased ps ps.length).Prime)
    (he : DeficientCutBudgets.Entrance ps) (hTheta : SchoenfeldTheta) :
    let m := seedAt core ps ps.length
    let j := ps.length-1
    let U := largeCut cut ps ps.length
    let V := parityCut cut ps (1-j%2) ps.length
    ∃ q : ℕ, DeficientFinalPrime.ExcessData m (deficit m) U V (entrant ps j) q ∧
      ¬q ∣ m ∧ Erdos470.PrimitiveWeird (m*q) :=
  primitiveWeird_of_tuned_list_with_terminal_estimate hn hE hP h5 hT hLast he (Or.inl hTheta)

theorem primitiveWeird_of_tuned_list_of_restricted_variance {ps : List ℕ} {X : ℕ → ℝ}
    (hn : 8 ≤ ps.length) (hE : DeficientTagRatios.Entrance (oneBased ps) X)
    (hP : Prefix (oneBased ps) X (ps.length-1)) (h5 : EntranceSeed ps X)
    (hT : InFinalTarget ps X) (hLast : (oneBased ps ps.length).Prime)
    (he : DeficientCutBudgets.Entrance ps) (hVar : RestrictedVariance202) :
    let m := seedAt core ps ps.length
    let j := ps.length-1
    let U := largeCut cut ps ps.length
    let V := parityCut cut ps (1-j%2) ps.length
    ∃ q : ℕ, DeficientFinalPrime.ExcessData m (deficit m) U V (entrant ps j) q ∧
      ¬q ∣ m ∧ Erdos470.PrimitiveWeird (m*q) :=
  primitiveWeird_of_tuned_list_with_terminal_estimate hn hE hP h5 hT hLast he (Or.inr hVar)

theorem primitiveWeird_of_tuned_list_of_variance {ps : List ℕ} {X : ℕ → ℝ}
    (hn : 8 ≤ ps.length) (hE : DeficientTagRatios.Entrance (oneBased ps) X)
    (hP : Prefix (oneBased ps) X (ps.length-1)) (h5 : EntranceSeed ps X)
    (hT : InFinalTarget ps X) (hLast : (oneBased ps ps.length).Prime)
    (he : DeficientCutBudgets.Entrance ps) (hVar : PrimeOnlyVariance202) :
    let m := seedAt core ps ps.length
    let j := ps.length-1
    let U := largeCut cut ps ps.length
    let V := parityCut cut ps (1-j%2) ps.length
    ∃ q : ℕ, DeficientFinalPrime.ExcessData m (deficit m) U V (entrant ps j) q ∧
      ¬q ∣ m ∧ Erdos470.PrimitiveWeird (m*q) :=
  primitiveWeird_of_tuned_list_of_restricted_variance hn hE hP h5 hT hLast he hVar.restrict

#print axioms deficit_balance
#print axioms seed_step
#print axioms ordinary_seed_ratios
#print axioms final_tuning
#print axioms final_seed_ratio
#print axioms core_factorization
#print axioms fresh_from_growth
#print axioms exponent_profile
#print axioms primitiveWeird_of_tuned_list

#print axioms primitiveWeird_of_tuned_list_of_variance

end DeficientSeedAssembly
