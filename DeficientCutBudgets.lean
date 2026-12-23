module

public import DeficientPrefix
public import DeficientTagRatios

@[expose] public section

/-!
Numerical (DC5)–(DC6) on the ordered prime list. List position j is the
one-based entrant p_(j+1). The finite entrance and the audited logarithmic
growth data are explicit hypotheses.
-/

namespace DeficientCutBudgets

open Finset DeficientPrefix WeirdPrefixWindows

def core : ℕ := 2^13 * 36979 * 41729 * 99689
def cut : ℕ := 36979

def correction (ps : List ℕ) (i : ℕ) : ℚ :=
  ∏ j ∈ range i, (1 + 1 / (entrant ps j : ℚ))

noncomputable def ell (ps : List ℕ) (j : ℕ) : ℝ := Real.logb 10 (entrant ps j : ℝ)
noncomputable def G (ps : List ℕ) (j : ℕ) : ℝ := Real.logb 10 (C ps j : ℝ)

structure Entrance (ps : List ℕ) : Prop where
  gate : ∀ j < 5, (cut : ℚ) < C ps j
  cost : normalized core cut + ∑ j ∈ range 5, dc6Error core cut ps j < 113/250

structure Growth (ps : List ℕ) : Prop where
  length : 8 ≤ ps.length
  first : 10^17 < entrant ps 0
  double : ∀ j, j+1 < ps.length → 2 * entrant ps j ≤ entrant ps (j+1)
  g6 : 60 < G ps 5
  g7 : 60 < G ps 6
  g8 : 60 < G ps 7
  height : ∀ j, 6 ≤ j → j < ps.length → 735 ≤ ell ps j
  log_step : ∀ j, 6 ≤ j → j+1 < ps.length →
    |ell ps (j+1) - (13/8 : ℝ) * ell ps j| < 1

theorem sigma_core : sigma core = 2520346886620758000 := by
  have hc1 : (2^13 : ℕ).Coprime 36979 := by decide
  have hc2 : (2^13 * 36979 : ℕ).Coprime 41729 := by decide
  have hc3 : (2^13 * 36979 * 41729 : ℕ).Coprime 99689 := by decide
  have hp1 : Nat.Prime 36979 := by norm_num
  have hp2 : Nat.Prime 41729 := by norm_num
  have hp3 : Nat.Prime 99689 := by norm_num
  have hs : (∑ d ∈ (2^13 : ℕ).divisors, d) = 16383 := by
    rw [Nat.sum_divisors_prime_pow Nat.prime_two]
    decide
  unfold core sigma
  rw [hc3.sum_divisors_mul, hc2.sum_divisors_mul, hc1.sum_divisors_mul,
    hp1.sum_divisors, hp2.sum_divisors, hp3.sum_divisors, hs]
  norm_num

private theorem core_scale :
    100 * cut < sigma core ∧ sigma core < 10^14 * cut := by
  rw [sigma_core]
  decide

private theorem full_pos {ps : List ℕ} (hf : FreshPrimes core ps) {i : ℕ} (hi : i ≤ ps.length) :
    0 < fullProduct ps i := by
  unfold fullProduct
  exact prod_pos fun j hj => (hf j ((mem_range.mp hj).trans_le hi)).1.pos

private theorem chosen_pos {ps : List ℕ} (hf : FreshPrimes core ps)
    {i : ℕ} (hi : i ≤ ps.length) (f : ℕ → Bool) : 0 < chosenProduct ps f i := by
  unfold chosenProduct
  apply prod_pos
  intro j hj
  split_ifs
  · exact (hf j ((mem_range.mp hj).trans_le hi)).1.pos
  · decide

private theorem opp_pos {ps : List ℕ} (hf : FreshPrimes core ps) {j : ℕ} (hj : j ≤ ps.length) :
    0 < oppositeParityProduct ps j := chosen_pos hf hj _

private theorem c_pos {ps : List ℕ} (hf : FreshPrimes core ps) {j : ℕ} (hj : j < ps.length) :
    0 < C ps j :=
  div_pos (by exact_mod_cast (hf j hj).1.pos) (by exact_mod_cast opp_pos hf hj.le)

private theorem opp_step (ps : List ℕ) (j : ℕ) :
    oppositeParityProduct ps (j+2) = oppositeParityProduct ps j * entrant ps (j+1) := by
  have he : (j+2)%2 = j%2 := by omega
  have hne : (j+1)%2 ≠ j%2 := by omega
  simp [oppositeParityProduct, chosenProduct, prod_range_succ, he, hne]

theorem G_step {ps : List ℕ} (hf : FreshPrimes core ps) {j : ℕ} (hj : j+2 < ps.length) :
    G ps (j+2) - G ps j = ell ps (j+2) - ell ps (j+1) - ell ps j := by
  have hq (k : ℕ) (hk : k < ps.length) : (0 : ℝ) < entrant ps k := by
    exact_mod_cast (hf k hk).1.pos
  have ho : (0 : ℝ) < oppositeParityProduct ps j := by
    exact_mod_cast opp_pos hf (by omega : j ≤ ps.length)
  unfold G C ell
  push_cast
  rw [opp_step, Nat.cast_mul, Real.logb_div (hq _ hj).ne' (mul_pos ho (hq _ (by omega))).ne',
    Real.logb_div (hq _ (by omega)).ne' ho.ne', Real.logb_mul ho.ne' (hq _ (by omega)).ne']
  ring

theorem G_growth {ps : List ℕ} (hf : FreshPrimes core ps) (hg : Growth ps)
    {j : ℕ} (hj : 6 ≤ j) (hn : j+2 < ps.length) : 2 < G ps (j+2) - G ps j := by
  rw [G_step hf hn]
  have h0 := hg.height j hj (by omega)
  obtain ⟨hl1, hh1⟩ := abs_lt.mp (hg.log_step j hj (by omega))
  obtain ⟨hl2, hh2⟩ := abs_lt.mp (hg.log_step (j+1) (by omega) (by omega))
  linarith only [h0, hl1, hl2]

private theorem G_by_parity {ps : List ℕ} (hf : FreshPrimes core ps) (hg : Growth ps)
    {b : ℕ} (hb : b = 6 ∨ b = 7) {k : ℕ} (hk : b+2*k < ps.length) :
    60 + 2*(k : ℝ) < G ps (b+2*k) := by
  induction k with
  | zero =>
    rcases hb with rfl | rfl
    · simpa using hg.g7
    · simpa using hg.g8
  | succ k ih =>
    have hl := ih (by omega)
    have hnext := G_growth hf hg (j := b+2*k) (by omega) (by omega)
    rw [show b+2*(k+1) = b+2*k+2 by omega]
    push_cast
    linarith only [hl, hnext]

private theorem log_pow10 (k : ℕ) : Real.logb 10 ((10 : ℝ)^k) = k := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private theorem C_of_log {ps : List ℕ} (hf : FreshPrimes core ps)
    {j k : ℕ} (hj : j < ps.length) (hG : (k : ℝ) < G ps j) : (10 : ℚ)^k < C ps j := by
  have hc : (0 : ℝ) < (C ps j : ℝ) := by exact_mod_cast c_pos hf hj
  have hL : Real.logb 10 ((10 : ℝ)^k) < Real.logb 10 (C ps j : ℝ) := by
    rw [log_pow10]
    exact hG
  have h := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 10)
    (by positivity : 0 < (10 : ℝ)^k) hc).mp hL
  exact_mod_cast h

private theorem C_tail_first {ps : List ℕ} (hf : FreshPrimes core ps) (hg : Growth ps) :
    (10 : ℚ)^60 < C ps 5 := by
  exact C_of_log hf (by have := hg.length; omega) (by exact_mod_cast hg.g6)

theorem C_tail_growth {ps : List ℕ} (hf : FreshPrimes core ps) (hg : Growth ps)
    {r : ℕ} (hr : 6+r < ps.length) : (10 : ℚ)^60 * 100^(r/2) < C ps (6+r) := by
  let k := r/2
  let b := 6 + r%2
  have hb : b = 6 ∨ b = 7 := by dsimp [b]; omega
  have he : b+2*k = 6+r := by dsimp [b,k]; omega
  have hG := G_by_parity hf hg hb (k := k) (by rwa [he])
  rw [he] at hG
  have hv : ((60+2*k : ℕ) : ℝ) < G ps (6+r) := by exact_mod_cast hG
  have hc := C_of_log hf hr hv
  rw [pow_add, pow_mul] at hc
  norm_num only [show (10 : ℚ)^2 = 100 by norm_num] at hc
  exact hc

private theorem tail_C_large {ps : List ℕ} (hf : FreshPrimes core ps) (hg : Growth ps)
    {j : ℕ} (hj : j < ps.length) (h5 : 5 ≤ j) : (10 : ℚ)^60 < C ps j := by
  by_cases h : j = 5
  · simpa only [h] using C_tail_first hf hg
  have hz : 6+(j-6) = j := by omega
  have hpow : (1 : ℚ) ≤ 100^((j-6)/2) := one_le_pow₀ (by norm_num)
  have hc := C_tail_growth hf hg (r := j-6) (by rwa [hz])
  rw [hz] at hc
  exact (le_mul_of_one_le_right (by positivity) hpow).trans_lt hc

theorem gates {ps : List ℕ} (hf : FreshPrimes core ps) (he : Entrance ps) (hg : Growth ps) :
    ∀ j < ps.length, cut * oppositeParityProduct ps j < entrant ps j := by
  intro j hj
  have hC : (cut : ℚ) < C ps j := by
    by_cases h : j < 5
    · exact he.gate j h
    · exact (by norm_num [cut] : (cut : ℚ) ≤ (10 : ℚ)^60).trans_lt
        (tail_C_large hf hg hj (by omega))
  have ho : (0 : ℚ) < oppositeParityProduct ps j := by exact_mod_cast opp_pos hf hj.le
  exact_mod_cast (lt_div_iff₀ ho).mp hC

private theorem geom_budget {a : ℚ} (ha : 0 ≤ a) (ha1 : a < 1) (n : ℕ) :
    ∑ j ∈ range n, a^j ≤ 1/(1-a) := by
  apply (le_div_iff₀ (sub_pos.mpr ha1)).mpr
  rw [geom_sum_mul_neg]
  linarith only [pow_nonneg ha n]

private theorem doubling {ps : List ℕ} (hg : Growth ps) {j : ℕ} (hj : j < ps.length) :
    (10 : ℕ)^17 * 2^j ≤ entrant ps j := by
  induction j with
  | zero => simpa using hg.first.le
  | succ j ih =>
    calc
      _ = 2 * ((10 : ℕ)^17 * 2^j) := by rw [pow_succ]; ring
      _ ≤ 2 * entrant ps j := Nat.mul_le_mul_left _ (ih (by omega))
      _ ≤ _ := hg.double j hj

private theorem reciprocal_budget {ps : List ℕ} (hg : Growth ps)
    {i : ℕ} (hi : i ≤ ps.length) :
    ∑ j ∈ range i, 1/(entrant ps j : ℚ) ≤ 2/(10 : ℚ)^17 := by
  calc
    _ ≤ ∑ j ∈ range i, 1/((10 : ℚ)^17 * 2^j) := by
      apply sum_le_sum
      intro j hj
      have hh := doubling hg ((mem_range.mp hj).trans_le hi)
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hh)
    _ = (1/(10 : ℚ)^17) * ∑ j ∈ range i, (1/2 : ℚ)^j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      simp [one_div, inv_pow, mul_comm]
    _ ≤ _ := by
      have hh := geom_budget (a := (1/2 : ℚ)) (by norm_num) (by norm_num) i
      calc
        _ ≤ (1/(10 : ℚ)^17) * (1/(1-1/2)) :=
          mul_le_mul_of_nonneg_left hh (by positivity)
        _ = _ := by norm_num

private theorem prod_budget (f : ℕ → ℚ) (hf : ∀ j, 0 ≤ f j) (i : ℕ) :
    (∏ j ∈ range i, (1+f j)) * (1-∑ j ∈ range i, f j) ≤ 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [prod_range_succ, sum_range_succ, mul_assoc]
    have hsum : 0 ≤ ∑ j ∈ range i, f j := sum_nonneg fun j _ => hf j
    have hstep : (1+f i)*(1-((∑ j ∈ range i, f j)+f i)) ≤
        1-∑ j ∈ range i, f j := by
      nlinarith only [mul_nonneg (hf i) hsum, sq_nonneg (f i)]
    exact (mul_le_mul_of_nonneg_left hstep
      (prod_nonneg fun j _ => by linarith only [hf j])).trans ih

theorem correction_bounds {ps : List ℕ} (hg : Growth ps)
    {i : ℕ} (hi : i ≤ ps.length) : 1 ≤ correction ps i ∧ correction ps i < 2 := by
  have hz (j : ℕ) : 0 ≤ 1/(entrant ps j : ℚ) := by positivity
  have hlo : 1 ≤ correction ps i := one_le_prod₀ fun j _ => by linarith only [hz j]
  have hb := prod_budget (fun j => 1/(entrant ps j : ℚ)) hz i
  have hc : (1/2 : ℚ) < 1 - ∑ j ∈ range i, 1/(entrant ps j : ℚ) := by
    linarith only [reciprocal_budget hg hi]
  have hprod := mul_lt_mul_of_pos_left hc (show 0 < correction ps i by linarith only [hlo])
  change correction ps i * (1-∑ j ∈ range i, 1/(entrant ps j : ℚ)) ≤ 1 at hb
  exact ⟨hlo, by linarith only [hprod, hb]⟩

def tailUnit : ℚ := 2/(10 : ℚ)^46

private theorem error_bound {ps : List ℕ} (hf : FreshPrimes core ps) (hg : Growth ps)
    {j k : ℕ} (hj : j < ps.length) (hc : (10 : ℚ)^60 * 100^k ≤ C ps j) :
    dc6Error core cut ps j ≤ tailUnit * (1/100 : ℚ)^k := by
  have hs : (sigma core : ℚ) / cut ≤ (10 : ℚ)^14 := by
    apply (div_le_iff₀ (by norm_num [cut])).2
    exact_mod_cast core_scale.2.le
  have hc0 := c_pos hf hj
  have hD : (0 : ℚ) < (10 : ℚ)^60 * 100^k := by positivity
  have hfactor : (sigma core : ℚ) / ((cut : ℚ) * C ps j) ≤
      (10 : ℚ)^14 / ((10 : ℚ)^60 * 100^k) := calc
    _ = ((sigma core : ℚ)/cut) / C ps j := (div_div _ _ _).symm
    _ ≤ (10 : ℚ)^14 / C ps j := div_le_div_of_nonneg_right hs hc0.le
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hD hc
  have hcorr := correction_bounds hg hj.le
  calc
    _ ≤ ((10 : ℚ)^14 / ((10 : ℚ)^60 * 100^k)) * 2 :=
      mul_le_mul hfactor hcorr.2.le (by linarith only [hcorr.1]) (by positivity)
    _ = _ := by
      rw [show (1/100 : ℚ)^k = ((100 : ℚ)^k)⁻¹ by simp [one_div, inv_pow]]
      norm_num [tailUnit, div_eq_mul_inv, mul_inv_rev]
      ring

/-- Pair the two genuine parity bounds at each level of the tail. -/
private theorem paired_geom (a : ℚ) (n : ℕ) :
    ∑ r ∈ range (2*n), a^(r/2) = 2 * ∑ r ∈ range n, a^r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega, sum_range_succ, sum_range_succ, ih, sum_range_succ,
      show (2*n+1)/2=n by omega, show 2*n/2=n by omega]
    ring

private theorem parity_tail_bound (n : ℕ) :
    ∑ r ∈ range n, (1/100 : ℚ)^(r/2) ≤ 200/99 := by
  calc
    _ ≤ ∑ r ∈ range (2*n), (1/100 : ℚ)^(r/2) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by positivity)
    _ = 2 * ∑ r ∈ range n, (1/100 : ℚ)^r := paired_geom _ n
    _ ≤ _ := by
      have hh := geom_budget (a := (1/100 : ℚ)) (by norm_num) (by norm_num) n
      linarith only [hh]

theorem tail_budget {ps : List ℕ} (hf : FreshPrimes core ps) (hg : Growth ps) :
    ∑ r ∈ range (ps.length-5), dc6Error core cut ps (5+r) < 1/(10 : ℚ)^40 := by
  let f := dc6Error core cut ps
  have hn := hg.length
  have hsplit :
      ∑ r ∈ range (ps.length-5), f (5+r) =
        f 5 + ∑ r ∈ range (ps.length-6), f (6+r) := by
    rw [show ps.length-5=1+(ps.length-6) by omega, sum_range_add]
    simp only [sum_range_one, add_zero, ← Nat.add_assoc]
  have hfirst : f 5 ≤ tailUnit := by
    have hc := (C_tail_first hf hg).le
    have hh := error_bound hf hg (j := 5) (k := 0) (by omega)
      (by simpa only [pow_zero, mul_one] using hc)
    simpa only [pow_zero, mul_one] using hh
  have htail : ∑ r ∈ range (ps.length-6), f (6+r) ≤ tailUnit*(200/99) := calc
    _ ≤ ∑ r ∈ range (ps.length-6), tailUnit*(1/100 : ℚ)^(r/2) := by
      apply sum_le_sum
      intro r hr
      have hr' := mem_range.mp hr
      have hj : 6+r < ps.length := by omega
      exact error_bound hf hg hj (C_tail_growth hf hg hj).le
    _ = tailUnit * ∑ r ∈ range (ps.length-6), (1/100 : ℚ)^(r/2) := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (parity_tail_bound _) (by norm_num [tailUnit])
  change ∑ r ∈ range (ps.length-5), f (5+r) < _
  rw [hsplit]
  norm_num [tailUnit] at hfirst htail ⊢
  linarith only [hfirst, htail]

private theorem error_nonneg {ps : List ℕ} (hf : FreshPrimes core ps)
    {j : ℕ} (hj : j < ps.length) : 0 ≤ dc6Error core cut ps j := by
  have hc := c_pos hf hj
  unfold dc6Error
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hc.le))
    (prod_nonneg fun j _ => by positivity)

theorem total_budget {ps : List ℕ} (hf : FreshPrimes core ps) (he : Entrance ps)
    (hg : Growth ps) {i : ℕ} (hi : i ≤ ps.length) :
    normalized core cut + ∑ j ∈ range i, dc6Error core cut ps j < 23/50 := by
  have hn := hg.length
  have hs :
      ∑ j ∈ range ps.length, dc6Error core cut ps j =
        (∑ j ∈ range 5, dc6Error core cut ps j) +
          ∑ r ∈ range (ps.length-5), dc6Error core cut ps (5+r) := by
    nth_rewrite 1 [show ps.length = 5+(ps.length-5) by omega]
    exact sum_range_add _ _ _
  have hs' :
      ∑ j ∈ range i, dc6Error core cut ps j ≤ ∑ j ∈ range ps.length, dc6Error core cut ps j :=
    sum_le_sum_of_subset_of_nonneg (range_mono hi)
      (fun j hj _ => error_nonneg hf (mem_range.mp hj))
  rw [hs] at hs'
  have hshort : ∑ r ∈ range (ps.length-5), dc6Error core cut ps (5+r) < (1/1000 : ℚ) :=
    (tail_budget hf hg).trans_le (by norm_num)
  linarith only [hs', he.cost, hshort]

private theorem strict_of_normalized {m W : ℕ} (hW : 0 < W) (h : normalized m W < 23/50) :
    50*divisorPrefix m W < 23*W := by
  have h' : (divisorPrefix m W : ℚ) < (23/50)*(W : ℚ) :=
    (div_lt_iff₀ (by exact_mod_cast hW)).mp h
  have hlt : (50 : ℚ)*divisorPrefix m W < 23*(W : ℚ) := by linarith only [h']
  exact_mod_cast hlt

theorem prefix_budgets {ps : List ℕ} (hf : FreshPrimes core ps) (he : Entrance ps)
    (hg : Growth ps) {i : ℕ} (hi : i ≤ ps.length) :
    (0 < largeCut cut ps i ∧
      50*divisorPrefix (seedAt core ps i) (largeCut cut ps i) < 23*largeCut cut ps i) ∧
    ∀ e < 2, 0 < parityCut cut ps e i ∧
      50*divisorPrefix (seedAt core ps i) (parityCut cut ps e i) < 23*parityCut cut ps e i := by
  have hnorm := dc6_telescope (by decide : 0 < core) (by decide : 0 < cut) hf (gates hf he hg) hi
  have hbudget := total_budget hf he hg hi
  have hlu : 0 < largeCut cut ps i := Nat.mul_pos (by decide) (full_pos hf hi)
  refine ⟨⟨hlu, strict_of_normalized hlu (hnorm.1.trans_lt hbudget)⟩, ?_⟩
  intro e he'
  have hv : 0 < parityCut cut ps e i := Nat.mul_pos (by decide) (chosen_pos hf hi _)
  exact ⟨hv, strict_of_normalized hv ((hnorm.2 e he').trans_lt hbudget)⟩

theorem sigma_product_correction {ps : List ℕ} (hf : FreshPrimes core ps) {i : ℕ}
    (hi : i ≤ ps.length) :
    (sigma (seedAt core ps i) : ℚ) = (sigma core : ℚ) * ((fullProduct ps i : ℚ) * correction ps i) := by
  rw [sigma_seedAt hf hi, Nat.cast_mul]
  congr 1
  unfold fullProduct correction
  push_cast
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  have hp : (0 : ℚ) < entrant ps j := by
    exact_mod_cast (hf j ((mem_range.mp hj).trans_le hi)).1.pos
  field_simp [hp.ne']

theorem cut_scale {ps : List ℕ} (hf : FreshPrimes core ps) (hg : Growth ps)
    {i : ℕ} (hi : i ≤ ps.length) :
    largeCut cut ps i ≤ seedAt core ps i ∧
    5/(10 : ℚ)^15 < (largeCut cut ps i : ℚ) / sigma (seedAt core ps i) ∧
    (largeCut cut ps i : ℚ) / sigma (seedAt core ps i) < 1/100 := by
  have hF : (0 : ℚ) < fullProduct ps i := by exact_mod_cast full_pos hf hi
  have hS : (0 : ℚ) < sigma core := by rw [sigma_core]; norm_num
  have hP := correction_bounds hg hi
  have hden := mul_pos hS (show (0 : ℚ) < correction ps i by linarith only [hP.1])
  have heq : (largeCut cut ps i : ℚ) / sigma (seedAt core ps i) =
      (cut : ℚ) / ((sigma core : ℚ) * correction ps i) := by
    rw [sigma_product_correction hf hi, largeCut, Nat.cast_mul]
    field_simp [hF.ne', hS.ne', (show (0 : ℚ) < correction ps i by linarith only [hP.1]).ne']
  have hslo : (100 : ℚ)*cut < (sigma core : ℚ) := by exact_mod_cast core_scale.1
  have hshi : (sigma core : ℚ) < (10 : ℚ)^14*cut := by exact_mod_cast core_scale.2
  have hdenlo : (sigma core : ℚ) ≤ (sigma core : ℚ)*correction ps i :=
    le_mul_of_one_le_right hS.le hP.1
  have hdenhi : (sigma core : ℚ)*correction ps i < 2*((10 : ℚ)^14*cut) := calc
    _ < (sigma core : ℚ)*2 := mul_lt_mul_of_pos_left hP.2 hS
    _ < _ := by linarith only [hshi]
  refine ⟨Nat.mul_le_mul_right _ (by decide : cut ≤ core), ?_, ?_⟩
  · rw [heq]
    apply (lt_div_iff₀ hden).mpr
    linarith only [hdenhi]
  · rw [heq]
    apply (div_lt_iff₀ hden).mpr
    linarith only [hslo, hdenlo]

/-- At the final entrant j, the other parity cut already has its final
value and the two genuine parity products split the large cut. -/
theorem final_cut_split (ps : List ℕ) (j : ℕ) :
    largeCut cut ps (j+1) =
      sameParityProduct ps j * entrant ps j * parityCut cut ps (1-j%2) (j+1) := by
  have hpar (r : ℕ) : r%2 = 1-j%2 ↔ r%2 ≠ j%2 := by omega
  have hcut : parityCut cut ps (1-j%2) (j+1) = cut * oppositeParityProduct ps j := by
    have hf : (fun r : ℕ => decide (r%2=1-j%2)) = (fun r : ℕ => decide (r%2≠j%2)) := by
      funext r
      simp [hpar]
    unfold parityCut oppositeParityProduct
    rw [hf]
    simp [chosenProduct, prod_range_succ]
  rw [hcut, largeCut, fullProduct, prod_range_succ]
  change cut * (fullProduct ps j * entrant ps j) = _
  rw [← split_parity_products]
  ring

/-- Identify the one-based tag of (DC7) with the actual earlier same-parity
product at zero-based position j. -/
theorem tag_matches (ps : List ℕ) {j : ℕ} (hj : 1 ≤ j) :
    DeficientTagRatios.tag (fun k => entrant ps (k-1)) (j+1) =
      (sameParityProduct ps j : ℝ) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hidx : (1+i+1)-1 = i+1 := by omega
  have hright : 1+i=i+1 := by omega
  unfold DeficientTagRatios.tag sameParityProduct chosenProduct
  rw [hidx, prod_range_succ', hright, Nat.cast_prod, prod_range_succ]
  have hlast : i%2 ≠ (i+1)%2 := by omega
  simp only [lt_irrefl, false_and, if_false, mul_one, hlast, decide_false,
    Bool.false_eq_true, Nat.cast_one, Nat.add_sub_cancel]
  apply prod_congr rfl
  intro r _
  have hpar : (r+1)%2=(i+1+1)%2 ↔ r%2=(i+1)%2 := by omega
  simp [hpar]

theorem tag_at_least_two {ps : List ℕ} (hf : FreshPrimes core ps) {j : ℕ}
    (hj : 2 ≤ j) (hn : j ≤ ps.length) : 2 ≤ sameParityProduct ps j := by
  unfold sameParityProduct chosenProduct
  have hr : j%2 < j := by omega
  have hh := single_le_prod' (s := range j)
    (f := fun r => if decide (r%2=j%2) = true then entrant ps r else 1)
    (by
      intro r hr'
      split_ifs
      · exact (hf r ((mem_range.mp hr').trans_le hn)).1.one_lt.le
      · decide)
    (mem_range.mpr hr)
  have hterm : 2 ≤ entrant ps (j%2) := (hf _ (hr.trans_le hn)).1.two_le
  exact hterm.trans (by simpa using hh)

#print axioms sigma_core
#print axioms G_step
#print axioms G_growth
#print axioms C_tail_growth
#print axioms gates
#print axioms correction_bounds
#print axioms tail_budget
#print axioms total_budget
#print axioms prefix_budgets
#print axioms sigma_product_correction
#print axioms cut_scale
#print axioms final_cut_split
#print axioms tag_matches
#print axioms tag_at_least_two

end DeficientCutBudgets
