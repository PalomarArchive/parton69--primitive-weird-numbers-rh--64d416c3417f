module

public import DeficientCutBudgets

@[expose] public section

/-!
Derive the numerical growth inputs on the actual finite prime list,
including the last entrant in its tuned target.
-/

namespace DeficientChainGrowth

open Finset DeficientPrefix DeficientOverlap DeficientContinuation DeficientExceptional
open DeficientTagged DeficientTagRatios
open WeirdPrefixWindows

def oneBased (ps : List ℕ) (i : ℕ) : ℕ := entrant ps (i-1)

@[simp] theorem ell_succ (ps : List ℕ) (j : ℕ) :
    DeficientTagRatios.ell (oneBased ps) (j+1) = DeficientCutBudgets.ell ps j := by
  simp [DeficientTagRatios.ell, oneBased, DeficientCutBudgets.ell]

def InFinalTarget (ps : List ℕ) (X : ℕ → ℝ) : Prop :=
  (oneBased ps ps.length : ℝ) ∈ taggedTarget (X (ps.length-1)) (tag (oneBased ps) ps.length)

private theorem all_positive {ps : List ℕ} {X : ℕ → ℝ}
    (hP : Prefix (oneBased ps) X (ps.length-1)) (hLast : (oneBased ps ps.length).Prime)
    {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ ps.length) : 0 < oneBased ps i := by
  by_cases h : i = ps.length
  · simpa only [h] using hLast.pos
  exact (hP.prime i hi (by omega)).pos

theorem tuned_log {Z B q : ℝ} (hZ : (10 : ℝ)^12 ≤ Z) (hB : 0 < B)
    (hgap : Z/B ≤ Z ^ (3/5 : ℝ)) (hq : q ∈ taggedTarget Z B) :
    0 < Real.logb 10 q - Real.logb 10 Z ∧ Real.logb 10 q - Real.logb 10 Z < 1/100 := by
  have hz0 : 0 < Z := (by positivity : 0 < (10 : ℝ)^12).trans_le hZ
  have hroot : (100 : ℝ) ≤ Z ^ (2/5 : ℝ) := calc
    _ = ((10 : ℝ)^5) ^ (2/5 : ℝ) := by
      rw [← Real.rpow_natCast (10 : ℝ) 5, ← Real.rpow_mul (by norm_num),
        show ((5 : ℕ) : ℝ)*(2/5) = 2 by norm_num, Real.rpow_two]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity)
      ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by decide : 5 ≤ (12 : ℕ))).trans hZ)
      (by norm_num)
  have hprod := mul_le_mul_of_nonneg_left hroot (show 0 ≤ Z ^ (3/5 : ℝ) by positivity)
  rw [← Real.rpow_add hz0, show (3/5 : ℝ)+2/5=1 by norm_num, Real.rpow_one] at hprod
  have hgap0 : 0 < Z/B := div_pos hz0 hB
  have hlo : Z + (997/1000)*(Z/B) ≤ q := hq.1
  have hhi : q ≤ Z+Z/B := hq.2
  have hzq : Z < q := by linarith only [hgap0, hlo]
  have hqhi : q ≤ (101/100)*Z := by linarith only [hprod, hgap, hhi]
  have hll := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10) hz0 hzq
  have hlh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 10) (hz0.trans hzq) hqhi
  rw [Real.logb_mul (by norm_num) hz0.ne'] at hlh
  exact ⟨by linarith only [hll], by linarith only [hlh, log_upper_lt]⟩

private theorem target_height_and_tag {ps : List ℕ} {X : ℕ → ℝ} (hn : 8 ≤ ps.length)
    (hE : DeficientTagRatios.Entrance (oneBased ps) X)
    (hP : Prefix (oneBased ps) X (ps.length-1)) :
    (10 : ℝ)^12 ≤ X (ps.length-1) ∧ 0 < tag (oneBased ps) ps.length ∧
      (X (ps.length-1)) ^ (389/1000 : ℝ) ≤ X (ps.length-1) / tag (oneBased ps) ps.length ∧
      X (ps.length-1) / tag (oneBased ps) ps.length ≤ (X (ps.length-1)) ^ (3/5 : ℝ) :=
  ⟨size_on_prefix hE hP (by omega) le_rfl, realized_tag hE hP hn (by omega)⟩

theorem entrant_log_error {ps : List ℕ} {X : ℕ → ℝ} (hn : 8 ≤ ps.length)
    (hE : DeficientTagRatios.Entrance (oneBased ps) X)
    (hP : Prefix (oneBased ps) X (ps.length-1)) (hT : InFinalTarget ps X)
    {i : ℕ} (hi : 6 ≤ i) (hiN : i ≤ ps.length) :
    0 < DeficientTagRatios.ell (oneBased ps) i - d X (i-1) ∧
      DeficientTagRatios.ell (oneBased ps) i - d X (i-1) < 1/100 := by
  by_cases h : i = ps.length
  · subst i
    obtain ⟨hZ, hB, _, hgap⟩ := target_height_and_tag hn hE hP
    exact tuned_log hZ hB hgap hT
  exact band_log (size_on_prefix hE hP (by omega : 5 ≤ i-1) (by omega : i-1 ≤ ps.length-1))
    (exponent_cases i) (hP.step i hi (by omega)).1

theorem successive_log {ps : List ℕ} {X : ℕ → ℝ} (hn : 8 ≤ ps.length)
    (hE : DeficientTagRatios.Entrance (oneBased ps) X)
    (hP : Prefix (oneBased ps) X (ps.length-1)) (hT : InFinalTarget ps X)
    {i : ℕ} (hi : 7 ≤ i) (hiN : i+1 ≤ ps.length) :
    |DeficientTagRatios.ell (oneBased ps) (i+1) -
      (13/8 : ℝ) * DeficientTagRatios.ell (oneBased ps) i| < 1 := by
  obtain ⟨hl, hh⟩ := entrant_log_error hn hE hP hT (by omega : 6 ≤ i) (by omega : i ≤ ps.length)
  obtain ⟨hl', hh'⟩ := entrant_log_error hn hE hP hT (by omega : 6 ≤ i+1) hiN
  obtain ⟨hw, hex⟩ := hP.step i (by omega) (by omega)
  rw [show exponent i = t by simp [exponent, show i ≠ 6 by omega]] at hw
  obtain ⟨hlo, hhi⟩ := threshold_log
    (size_on_prefix hE hP (by omega : 5 ≤ i-1) (by omega : i-1 ≤ ps.length-1)) (Or.inl rfl) hw
  rw [← hex] at hlo hhi
  rw [show i+1-1=i by omega] at hl' hh'
  exact abs_lt.mpr ⟨by linarith only [hlo, hh, hl'], by linarith only [hhi, hl, hh']⟩

private theorem height {ps : List ℕ} {X : ℕ → ℝ} (hn : 8 ≤ ps.length)
    (hE : DeficientTagRatios.Entrance (oneBased ps) X)
    (hP : Prefix (oneBased ps) X (ps.length-1)) (hT : InFinalTarget ps X)
    {i : ℕ} (hi : 7 ≤ i) (hiN : i ≤ ps.length) :
    735 ≤ DeficientTagRatios.ell (oneBased ps) i := by
  have hd := (parity_invariant hE hP hi (by omega) (by omega)).1
  have hq := (entrant_log_error hn hE hP hT (by omega : 6 ≤ i) hiN).1
  linarith only [hd, hq]

private theorem early_logs {ps : List ℕ} {X : ℕ → ℝ} (hn : 8 ≤ ps.length)
    (hE : DeficientTagRatios.Entrance (oneBased ps) X)
    (hP : Prefix (oneBased ps) X (ps.length-1)) (hT : InFinalTarget ps X) :
    (502 < DeficientCutBudgets.ell ps 5 ∧ DeficientCutBudgets.ell ps 5 < 504) ∧
    (735 < DeficientCutBudgets.ell ps 6 ∧ DeficientCutBudgets.ell ps 6 < 741) ∧
    1193 < DeficientCutBudgets.ell ps 7 := by
  obtain ⟨hd5l, hd5h⟩ := d5_bounds hE
  obtain ⟨⟨_, _, hd6l, hd6h⟩, _, _, hd7l, _⟩ := entrance_parities hE hP (by omega)
  obtain ⟨h6l, h6h⟩ := entrant_log_error hn hE hP hT (by decide : 6 ≤ 6) (by omega : 6 ≤ ps.length)
  obtain ⟨h7l, h7h⟩ := entrant_log_error hn hE hP hT (by decide : 6 ≤ 7) (by omega : 7 ≤ ps.length)
  have h8l := (entrant_log_error hn hE hP hT (by decide : 6 ≤ 8) hn).1
  change 0 < DeficientCutBudgets.ell ps 5 - d X 5 at h6l
  change DeficientCutBudgets.ell ps 5 - d X 5 < 1/100 at h6h
  change 0 < DeficientCutBudgets.ell ps 6 - d X 6 at h7l
  change DeficientCutBudgets.ell ps 6 - d X 6 < 1/100 at h7h
  change 0 < DeficientCutBudgets.ell ps 7 - d X 7 at h8l
  exact ⟨⟨by linarith only [hd5l, h6l], by linarith only [hd5h, h6h]⟩,
    ⟨by linarith only [hd6l, h7l], by linarith only [hd6h, h7h]⟩, by linarith only [hd7l, h8l]⟩

theorem G_eq_log_opposite_sum (ps : List ℕ) (j : ℕ)
    (hp : ∀ i ≤ j, 0 < entrant ps i) :
    DeficientCutBudgets.G ps j = DeficientCutBudgets.ell ps j -
      ∑ i ∈ range j, if i%2 ≠ j%2 then DeficientCutBudgets.ell ps i else 0 := by
  have hprod : (oppositeParityProduct ps j : ℝ) =
      ∏ i ∈ range j, if i%2 ≠ j%2 then (entrant ps i : ℝ) else 1 := by
    simp [oppositeParityProduct, chosenProduct, Nat.cast_prod, Nat.cast_ite]
  have hpos : (0 : ℝ) < (oppositeParityProduct ps j : ℝ) := by
    rw [hprod]
    apply prod_pos
    intro i hi
    have hh := hp i (mem_range.mp hi).le
    split_ifs
    · exact_mod_cast hh
    · norm_num
  have hj : (0 : ℝ) < entrant ps j := by exact_mod_cast hp j le_rfl
  unfold DeficientCutBudgets.G C DeficientCutBudgets.ell
  push_cast
  rw [Real.logb_div hj.ne' hpos.ne', hprod, Real.logb_prod]
  · congr 1
    apply sum_congr rfl
    intro i hi
    split_ifs <;> simp
  · intro i hi
    have hh := hp i (mem_range.mp hi).le
    split_ifs
    · exact_mod_cast hh.ne'
    · norm_num

private theorem entrance_logs_zero_based {ps : List ℕ} {X : ℕ → ℝ}
    (hE : DeficientTagRatios.Entrance (oneBased ps) X) :
    17 < DeficientCutBudgets.ell ps 0 ∧ DeficientCutBudgets.ell ps 0 < 18 ∧
    33 < DeficientCutBudgets.ell ps 1 ∧ DeficientCutBudgets.ell ps 1 < 34 ∧
    64 < DeficientCutBudgets.ell ps 2 ∧ DeficientCutBudgets.ell ps 2 < 65 ∧
    126 < DeficientCutBudgets.ell ps 3 ∧ DeficientCutBudgets.ell ps 3 < 127 ∧
    252 < DeficientCutBudgets.ell ps 4 ∧ DeficientCutBudgets.ell ps 4 < 253 :=
  hE.2.2

theorem G_start {ps : List ℕ} {X : ℕ → ℝ} (hn : 8 ≤ ps.length)
    (hE : DeficientTagRatios.Entrance (oneBased ps) X)
    (hP : Prefix (oneBased ps) X (ps.length-1)) (hT : InFinalTarget ps X)
    (hLast : (oneBased ps ps.length).Prime) :
    60 < DeficientCutBudgets.G ps 5 ∧ 60 < DeficientCutBudgets.G ps 6 ∧ 60 < DeficientCutBudgets.G ps 7 := by
  have hpos (i : ℕ) (hi : i < ps.length) : 0 < entrant ps i := by
    simpa [oneBased] using all_positive hP hLast (i := i+1) (by omega) (by omega)
  have h5 := G_eq_log_opposite_sum ps 5 (fun i hi => hpos i (by omega))
  have h6 := G_eq_log_opposite_sum ps 6 (fun i hi => hpos i (by omega))
  have h7 := G_eq_log_opposite_sum ps 7 (fun i hi => hpos i (by omega))
  norm_num [Finset.sum_range_succ] at h5 h6 h7
  obtain ⟨_, h1h, _, h2h, _, h3h, _, h4h, _, h5h⟩ := entrance_logs_zero_based hE
  obtain ⟨⟨hl6, hh6⟩, ⟨hl7, hh7⟩, hl8⟩ := early_logs hn hE hP hT
  exact ⟨by linarith only [h5, hl6, h1h, h3h, h5h],
    by linarith only [h6, hl7, h2h, h4h, hh6],
    by linarith only [h7, hl8, h1h, h3h, h5h, hh7]⟩

theorem prime_doubling {ps : List ℕ} {X : ℕ → ℝ} (hn : 8 ≤ ps.length)
    (hE : DeficientTagRatios.Entrance (oneBased ps) X)
    (hP : Prefix (oneBased ps) X (ps.length-1)) (hT : InFinalTarget ps X)
    (hLast : (oneBased ps ps.length).Prime) {j : ℕ} (hj : j+1 < ps.length) :
    2 * entrant ps j ≤ entrant ps (j+1) := by
  have hstep : DeficientCutBudgets.ell ps j + 1 < DeficientCutBudgets.ell ps (j+1) := by
    by_cases h : j < 6
    · obtain ⟨_, h1h, h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h⟩ := entrance_logs_zero_based hE
      obtain ⟨⟨h6l, h6h⟩, ⟨h7l, _⟩, _⟩ := early_logs hn hE hP hT
      interval_cases j
      · linarith only [h1h, h2l]
      · linarith only [h2h, h3l]
      · linarith only [h3h, h4l]
      · linarith only [h4h, h5l]
      · linarith only [h5h, h6l]
      · linarith only [h6h, h7l]
    have hv := successive_log hn hE hP hT (i := j+1) (by omega) (by omega)
    have hl := height hn hE hP hT (i := j+1) (by omega) (by omega)
    simp only [ell_succ] at hv hl
    linarith only [(abs_lt.mp hv).1, hl]
  have hPos (i : ℕ) (hi : i < ps.length) : (0 : ℝ) < entrant ps i := by
    exact_mod_cast (show 0 < entrant ps i by
      simpa [oneBased] using all_positive hP hLast (i := i+1) (by omega) (by omega))
  have htwo : Real.logb 10 2 < 1 := by
    simpa only [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10)] using
      Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10) (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (2 : ℝ) < 10)
  have hc : Real.logb 10 (2*(entrant ps j : ℝ)) < Real.logb 10 (entrant ps (j+1) : ℝ) := by
    rw [Real.logb_mul (by norm_num) (hPos j (by omega)).ne']
    change Real.logb 10 2 + DeficientCutBudgets.ell ps j < DeficientCutBudgets.ell ps (j+1)
    linarith only [htwo, hstep]
  have h := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 10)
    (mul_pos (by norm_num) (hPos j (by omega))) (hPos _ hj)).mp hc
  exact_mod_cast h.le

theorem growth {ps : List ℕ} {X : ℕ → ℝ} (hn : 8 ≤ ps.length)
    (hE : DeficientTagRatios.Entrance (oneBased ps) X)
    (hP : Prefix (oneBased ps) X (ps.length-1)) (hT : InFinalTarget ps X)
    (hLast : (oneBased ps ps.length).Prime) : DeficientCutBudgets.Growth ps := by
  obtain ⟨h6, h7, h8⟩ := G_start hn hE hP hT hLast
  refine ⟨hn, ?_, ?_, h6, h7, h8, ?_, ?_⟩
  · have hlog : Real.logb 10 ((10 : ℝ)^17) < Real.logb 10 (entrant ps 0 : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      norm_num
      exact (entrance_logs_zero_based hE).1
    have hp : (0 : ℝ) < entrant ps 0 := by
      exact_mod_cast (show 0 < entrant ps 0 by simpa [oneBased] using hP.prime 1 (by omega) (by omega) |>.pos)
    exact_mod_cast (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 10) (by positivity) hp).mp hlog
  · exact fun _ hj => prime_doubling hn hE hP hT hLast hj
  · intro j hj hj'
    simpa only [ell_succ] using height hn hE hP hT (i := j+1) (by omega) (by omega)
  · intro j hj hj'
    simpa only [ell_succ] using successive_log hn hE hP hT (i := j+1) (by omega) (by omega)

theorem tag_at_labels (p : ℕ → ℕ) (N : ℕ) :
    DeficientTagRatios.labelTag p N (p (N+1) : ℤ) (p (N+2) : ℤ) = tag p (N+3) := by
  rw [DeficientTagRatios.label_tag_product]
  symm
  unfold tag
  have hchoose : 0 < N+1 ∧ (N+1)%2=(N+3)%2 := by omega
  rw [show N+3-1=(N+1)+1 by omega, prod_range_succ, if_pos hchoose, Int.toNat_natCast]

/-- Recover the final target and ratio bounds from the two labeled
ordinary entrants at the end of the actual list prefix. -/
theorem final_target_of_labels {ps : List ℕ} {X : ℕ → ℝ} {N : ℕ}
    (hN : 5 ≤ N) (hLen : N+3 = ps.length)
    (hE : DeficientTagRatios.Entrance (oneBased ps) X)
    (hP : Prefix (oneBased ps) X (ps.length-1))
    (hFirst : (oneBased ps (N+1) : ℤ) ∈ goodChildren (X N) (exponent (N+1)))
    (hSecond : (oneBased ps (N+2) : ℤ) ∈ secondPrimes (X N) (oneBased ps (N+1) : ℤ))
    (hT : (oneBased ps ps.length : ℝ) ∈ taggedTarget
      (secondThreshold (X N) (oneBased ps (N+1) : ℤ) (oneBased ps (N+2) : ℤ))
      (labelTag (oneBased ps) N (oneBased ps (N+1) : ℤ) (oneBased ps (N+2) : ℤ))) :
    InFinalTarget ps X ∧
      0 < tag (oneBased ps) ps.length ∧
      (X (ps.length-1)) ^ (389/1000 : ℝ) ≤ X (ps.length-1) / tag (oneBased ps) ps.length ∧
      X (ps.length-1) / tag (oneBased ps) ps.length ≤ (X (ps.length-1)) ^ (3/5 : ℝ) := by
  have hP₀ : Prefix (oneBased ps) X N :=
    ⟨fun i hi hiN => hP.prime i hi (by omega), fun i hi hiN => hP.step i hi (by omega)⟩
  have hBounds := label_tag_bounds hE hP₀ hN hFirst hSecond
  have h₁ := (hP.step (N+1) (by omega) (by omega)).2
  have h₂ := (hP.step (N+2) (by omega) (by omega)).2
  rw [show N+1-1=N by omega] at h₁
  rw [show N+2-1=N+1 by omega] at h₂
  have hX : secondThreshold (X N) (oneBased ps (N+1) : ℤ) (oneBased ps (N+2) : ℤ) =
      X (ps.length-1) := by
    rw [show ps.length-1=N+2 by omega, secondThreshold]
    simp only [Int.cast_natCast, ← h₁, ← h₂]
  rw [hX, tag_at_labels, hLen] at hT hBounds
  exact ⟨hT, hBounds⟩

theorem chain_cut_budgets {ps : List ℕ} {X : ℕ → ℝ} (hn : 8 ≤ ps.length)
    (hE : DeficientTagRatios.Entrance (oneBased ps) X)
    (hP : Prefix (oneBased ps) X (ps.length-1)) (hT : InFinalTarget ps X)
    (hLast : (oneBased ps ps.length).Prime)
    (hf : FreshPrimes DeficientCutBudgets.core ps) (he : DeficientCutBudgets.Entrance ps)
    {i : ℕ} (hi : i ≤ ps.length) :
    let m := seedAt DeficientCutBudgets.core ps i
    let U := largeCut DeficientCutBudgets.cut ps i
    (0 < U ∧ 50*divisorPrefix m U < 23*U) ∧
      (∀ e < 2, let W := parityCut DeficientCutBudgets.cut ps e i
        0 < W ∧ 50*divisorPrefix m W < 23*W) ∧
      U ≤ m ∧ 5/(10 : ℚ)^15 < (U : ℚ) / sigma m ∧ (U : ℚ) / sigma m < 1/100 := by
  have hg := growth hn hE hP hT hLast
  have hcuts := DeficientCutBudgets.prefix_budgets hf he hg hi
  exact ⟨hcuts.1, hcuts.2, DeficientCutBudgets.cut_scale hf hg hi⟩

#print axioms tuned_log
#print axioms entrant_log_error
#print axioms successive_log
#print axioms G_eq_log_opposite_sum
#print axioms G_start
#print axioms prime_doubling
#print axioms growth
#print axioms tag_at_labels
#print axioms final_target_of_labels
#print axioms chain_cut_budgets

end DeficientChainGrowth
