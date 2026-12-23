module

public import DeficientPrimeCount

@[expose] public section

/-!
The arithmetic entrance for the five literal values from the independent
replay. Primality of these five entrants is supplied separately.
-/

namespace DeficientLiteralEntrance

open Finset DeficientPrefix DeficientCutBudgets DeficientSeedAssembly
open DeficientTunedLists DeficientChainGrowth DeficientTagRatios
open DeficientOverlap DeficientEntrance DeficientExceptional WeirdPrefixWindows

def p1 : ℕ := 157521680413797391
def p2 : ℕ := 1550817487524157389267302161965439
def p3 : ℕ := 37578669993917813432917774826581790747078775825522124123800416597
def p4 : ℕ := 4069615096575732093001041464327504749759444605372667911373481806661229002829343503657752467120870982521448565350064146270342707
def p5 : ℕ := 3142117638542457912419653864315450021935177523146926733366479225323069038470666243616637349638845807682671416453258901292858870904354023072118524507999687814897432644833620659489703317731684451863349574128138820623771858257409192297027371647921534991919

def primes : List ℕ := [p1, p2, p3, p4, p5]

def replaySigma (i : ℕ) : ℕ := 2520346886620758000 * ∏ j ∈ range i, (entrant primes j+1)
def replayDeficit (i : ℕ) : ℕ := [16, 256, 16384, 5685248, 29966336, 26703478784].getD i 0

def sigmaFive : ℕ := 295854736218031510019860891556882720919972708401669718479070824196993674685006993610738404693687047137249853087995742824051714288917770321912119244796739419443246642607953953166977184586787575546353154739348414492458012453852497030492759917907613581892618522115769717052817924286436581732862176558010674045797059252665571899919963445467577552519224363578469084178339864623896429740830591390178304804585051659407613172107691922998026304258151176018863451318149492761510183802653322948714404787508947540259635200000

noncomputable def X (i : ℕ) : ℝ := seedRatio (seedAt core primes i)


theorem freshness {j : ℕ} (hj : j < 5) : ¬entrant primes j ∣ seedAt core primes j := by
  interval_cases j <;>
    norm_num [seedAt, fullProduct, Finset.prod_range_succ, entrant, primes, core, p1, p2, p3, p4, p5]

private theorem prime_at (h1 : p1.Prime) (h2 : p2.Prime) (h3 : p3.Prime)
    (h4 : p4.Prime) (h5 : p5.Prime) {j : ℕ} (hj : j < 5) : (entrant primes j).Prime := by
  interval_cases j
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem fresh_primes (h1 : p1.Prime) (h2 : p2.Prime) (h3 : p3.Prime)
    (h4 : p4.Prime) (h5 : p5.Prime) : FreshPrimes core primes := by
  intro j hj
  change j < 5 at hj
  exact ⟨prime_at h1 h2 h3 h4 h5 hj, freshness hj⟩

theorem sigma_replay (hf : FreshPrimes core primes) {i : ℕ} (hi : i ≤ 5) :
    sigma (seedAt core primes i) = replaySigma i := by
  rw [sigma_seedAt hf hi, sigma_core]
  rfl

private theorem deficit_from_balance (m s d : ℕ)
    (hs : sigma m = s) (hm : 2*m = s+d) : deficit m = d := by
  unfold deficit
  omega

theorem core_deficit : deficit core = 16 :=
  deficit_from_balance core 2520346886620758000 16 sigma_core (by norm_num [core])

theorem deficits_replay (hf : FreshPrimes core primes) {i : ℕ} (hi : i ≤ 5) :
    deficit (seedAt core primes i) = replayDeficit i := by
  refine deficit_from_balance _ (replaySigma i) (replayDeficit i) (sigma_replay hf hi) ?_
  interval_cases i <;>
    norm_num [seedAt, fullProduct, replaySigma, replayDeficit, Finset.prod_range_succ,
      entrant, primes, core, p1, p2, p3, p4, p5]

theorem deficits_positive (hf : FreshPrimes core primes) {i : ℕ} (hi : i ≤ 5) :
    0 < deficit (seedAt core primes i) := by
  rw [deficits_replay hf hi]
  interval_cases i <;> norm_num [replayDeficit]

theorem sigma_five (hf : FreshPrimes core primes) : sigma (seedAt core primes 5) = sigmaFive := by
  refine (sigma_replay hf (by decide : 5 ≤ 5)).trans ?_
  norm_num [replaySigma, sigmaFive, Finset.prod_range_succ, entrant, primes, p1, p2, p3, p4, p5]

theorem deficit_five (hf : FreshPrimes core primes) : deficit (seedAt core primes 5) = 26703478784 := by
  refine (deficits_replay hf (by decide : 5 ≤ 5)).trans ?_
  norm_num [replayDeficit]

theorem entrance_gap (hf : FreshPrimes core primes) {j : ℕ} (hj : j < 5) :
    sigma (seedAt core primes j) < deficit (seedAt core primes j) * entrant primes j := by
  rw [sigma_replay hf hj.le, deficits_replay hf hj.le]
  interval_cases j <;>
    norm_num [replaySigma, replayDeficit, Finset.prod_range_succ, entrant, primes, p1, p2, p3, p4, p5]

theorem threshold_step (hf : FreshPrimes core primes) {j : ℕ} (hj : j < 5) :
    X (j+1) = threshold (X j) (entrant primes j) ∧
    deficit (seedAt core primes (j+1)) =
      deficit (seedAt core primes j) * entrant primes j - sigma (seedAt core primes j) := by
  have hd := deficits_positive hf hj.le
  have hDr : (0 : ℝ) < deficit (seedAt core primes j) := by exact_mod_cast hd
  have hgt : X j < (entrant primes j : ℝ) := by
    unfold X seedRatio
    apply (div_lt_iff₀ hDr).mpr
    rw [mul_comm]
    exact_mod_cast entrance_gap hf hj
  obtain ⟨hp, hpf⟩ := hf j hj
  have h := seed_step hd hp hpf hgt
  simp only [X, seedAt_succ]
  exact ⟨h.2.2.2.2, h.2.1⟩

private theorem opposite_pos {j : ℕ} (hj : j < 5) :
    0 < oppositeParityProduct primes j := by
  interval_cases j <;>
    norm_num [oppositeParityProduct, chosenProduct, Finset.prod_range_succ, entrant, primes,
      p1, p2, p3, p4, p5]

theorem entrance_gates {j : ℕ} (hj : j < 5) : (cut : ℚ) < C primes j := by
  have ho : (0 : ℚ) < oppositeParityProduct primes j := by exact_mod_cast opposite_pos hj
  have h : cut * oppositeParityProduct primes j < entrant primes j := by
    interval_cases j <;>
      norm_num [cut, oppositeParityProduct, chosenProduct, Finset.prod_range_succ, entrant,
        primes, p1, p2, p3, p4, p5]
  unfold C
  apply (lt_div_iff₀ ho).mpr
  exact_mod_cast h

def costNumerator (j : ℕ) : ℕ := [44, 693, 1, 1, 1].getD j 0

/-- Each upper bound is checked by a natural cross product against
the exact rational step term. -/
theorem step_cost (hf : FreshPrimes core primes) {j : ℕ} (hj : j < 5) :
    stepError core cut primes j < (costNumerator j : ℚ)/100000 := by
  have hden : 0 < entrant primes j * (cut * sameParityProduct primes j) := by
    interval_cases j <;>
      norm_num [cut, sameParityProduct, chosenProduct, Finset.prod_range_succ, entrant, primes,
        p1, p2, p3, p4, p5]
  have hcross : sigma (seedAt core primes j)*100000 <
      costNumerator j * (entrant primes j * (cut * sameParityProduct primes j)) := by
    rw [sigma_replay hf hj.le]
    interval_cases j <;>
      norm_num [cut, costNumerator, replaySigma, sameParityProduct, chosenProduct,
        Finset.prod_range_succ, entrant, primes, p1, p2, p3, p4, p5]
  unfold stepError
  apply (div_lt_div_iff₀ (by exact_mod_cast hden) (by norm_num : (0 : ℚ) < 100000)).mpr
  exact_mod_cast hcross

theorem entrance_cost (hf : FreshPrimes core primes) :
    normalized core cut + ∑ j ∈ range 5, dc6Error core cut primes j < 113/250 := by
  have hbase : normalized core cut < (44304/100000 : ℚ) := by
    unfold normalized core cut
    rw [core_prefix]
    norm_num
  have ht : ∑ j ∈ range 5, dc6Error core cut primes j ≤ (740/100000 : ℚ) := calc
    _ ≤ ∑ j ∈ range 5, (costNumerator j : ℚ)/100000 := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      rw [← stepError_eq_dc6Error (by decide : 0 < cut) hf hj']
      exact (step_cost hf hj').le
    _ = _ := by norm_num [Finset.sum_range_succ, costNumerator]
  linarith only [hbase, ht]

private theorem ratio_bounds {S D lo hi : ℕ} (hD : 0 < D) (hl : lo*D < S) (hh : S < hi*D) :
    (lo : ℝ) < (S : ℝ)/D ∧ (S : ℝ)/D < (hi : ℝ) := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  exact ⟨(lt_div_iff₀ hd).mpr (by exact_mod_cast hl), (div_lt_iff₀ hd).mpr (by exact_mod_cast hh)⟩

set_option exponentiation.threshold 520 in
set_option maxRecDepth 4096 in
theorem fifth_ratio (hf : FreshPrimes core primes) : (10 : ℝ)^502 < X 5 ∧ X 5 < (10 : ℝ)^503 := by
  have hl : (10 : ℕ)^502 * 26703478784 < sigmaFive := by norm_num [sigmaFive]
  have hh : sigmaFive < (10 : ℕ)^503 * 26703478784 := by norm_num [sigmaFive]
  have hr : X 5 = (sigmaFive : ℝ)/26703478784 :=
    congrArg₂ (fun (S D : ℕ) => (S : ℝ)/(D : ℝ)) (sigma_five hf) (deficit_five hf)
  have bounds : (10 : ℝ)^502 < (sigmaFive : ℝ)/26703478784 ∧
      (sigmaFive : ℝ)/26703478784 < (10 : ℝ)^503 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      ratio_bounds (by norm_num : 0 < (26703478784 : ℕ)) hl hh
  exact ⟨bounds.1.trans_eq hr.symm, hr.trans_lt bounds.2⟩

private theorem log_between {p lo hi : ℕ} (hl : (10 : ℕ)^lo < p) (hh : p < (10 : ℕ)^hi) :
    (lo : ℝ) < Real.logb 10 (p : ℝ) ∧ Real.logb 10 (p : ℝ) < (hi : ℝ) := by
  have hlR : (10 : ℝ)^lo < p := by exact_mod_cast hl
  have hhR : (p : ℝ) < (10 : ℝ)^hi := by exact_mod_cast hh
  have hp := (by positivity : 0 < (10 : ℝ)^lo).trans hlR
  have h₁ := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10) (by positivity) hlR
  have h₂ := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10) hp hhR
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h₁ h₂
  exact ⟨h₁, h₂⟩

theorem entrance_logs (hf : FreshPrimes core primes) :
    DeficientTagRatios.Entrance (oneBased primes) X := by
  obtain ⟨hXL, hXU⟩ := fifth_ratio hf
  have h1 := log_between (p := p1) (lo := 17) (hi := 18) (by norm_num [p1]) (by norm_num [p1])
  have h2 := log_between (p := p2) (lo := 33) (hi := 34) (by norm_num [p2]) (by norm_num [p2])
  have h3 := log_between (p := p3) (lo := 64) (hi := 65) (by norm_num [p3]) (by norm_num [p3])
  have h4 := log_between (p := p4) (lo := 126) (hi := 127) (by norm_num [p4]) (by norm_num [p4])
  have h5 := log_between (p := p5) (lo := 252) (hi := 253) (by norm_num [p5]) (by norm_num [p5])
  norm_num at h1 h2 h3 h4 h5
  exact ⟨hXL, hXU, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2⟩

theorem entrance_certificate (h1 : p1.Prime) (h2 : p2.Prime) (h3 : p3.Prime)
    (h4 : p4.Prime) (h5 : p5.Prime) : FivePrimeEntrance primes X := by
  have hf := fresh_primes h1 h2 h3 h4 h5
  refine ⟨rfl, ?_, entrance_logs hf, ⟨fun _ h => entrance_gates h, entrance_cost hf⟩,
    ⟨deficits_positive hf (by decide), rfl⟩⟩
  constructor
  · intro j hj hj'
    exact (hf (j-1) (by change j-1 < 5; omega)).1
  · intro j hj hj'
    omega

theorem counted_and_infinite (h1 : p1.Prime) (h2 : p2.Prime) (h3 : p3.Prime)
    (h4 : p4.Prime) (h5 : p5.Prime) (hTheta : SchoenfeldTheta)
    (hVar : PrimeOnlyVariance202) :
    (∀ k : ℕ, 13 ≤ k → ∃ m : ℕ, Erdos470.PrimitiveWeird m ∧ m.primeFactors.card=k) ∧
    Set.Infinite Erdos470.PrimitiveWeird := by
  have h := entrance_certificate h1 h2 h3 h4 h5
  exact ⟨fun _ hk => DeficientPrimeCount.primitiveWeird_with_count h hTheta hVar hk,
    DeficientPrimeCount.infinite_primitiveWeird h hTheta hVar⟩

#print axioms freshness
#print axioms fresh_primes
#print axioms sigma_replay
#print axioms core_deficit
#print axioms deficits_replay
#print axioms deficits_positive
#print axioms sigma_five
#print axioms deficit_five
#print axioms entrance_gap
#print axioms threshold_step
#print axioms entrance_gates
#print axioms step_cost
#print axioms entrance_cost
#print axioms fifth_ratio
#print axioms entrance_logs
#print axioms entrance_certificate
#print axioms counted_and_infinite

end DeficientLiteralEntrance
