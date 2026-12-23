module

public import DeficientExceptional

@[expose] public section

/-!
# A rich threshold has a rich child

The proof uses the genuine closed prime bands at the two reciprocal
generations. The prime-only variance enters as a theorem hypothesis.
-/

namespace DeficientContinuation

open Finset MeasureTheory DeficientOverlap DeficientCollision DeficientMeasure DeficientExceptional

noncomputable abbrev t : ℝ := 3 / 8
noncomputable abbrev a : ℝ := 13 / 8

noncomputable def scaleU (X b : ℝ) : ℝ := X ^ (2 - b)
noncomputable def scaleV (X b : ℝ) : ℝ := (scaleU X b) ^ a

def intLabel : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩

noncomputable def primeBand (z b : ℝ) : Finset ℤ :=
  (closedPrimes (z + z ^ b) (z + 2 * z ^ b)).map intLabel

theorem mem_primeBand {z b : ℝ} (hz : 0 < z) {p : ℤ} :
    p ∈ primeBand z b ↔
      ∃ q : ℕ, (q : ℤ) = p ∧ q.Prime ∧ z + z ^ b ≤ (q : ℝ) ∧ (q : ℝ) ≤ z + 2 * z ^ b := by
  have hu : 0 ≤ z + 2 * z ^ b := by positivity
  simp only [primeBand, mem_map, intLabel,
    closedPrimes, mem_filter, Nat.mem_primesLE, Nat.le_floor_iff hu]
  tauto

theorem primeBand_location {z b : ℝ} (hz : 0 < z) {p : ℤ} (hp : p ∈ primeBand z b) :
    z + z ^ b ≤ (p : ℝ) ∧ (p : ℝ) ≤ z + 2 * z ^ b := by
  obtain ⟨q, rfl, _, h1, h2⟩ := (mem_primeBand hz).mp hp
  simpa only [Int.cast_natCast] using And.intro h1 h2

def Good (z : ℝ) : Prop :=
  testScale z / (10000 * Real.log z) ≤ ((primeBand z t).card : ℝ)

noncomputable def goodChildren (z b : ℝ) : Finset ℤ := by
  classical
  exact (primeBand z b).filter fun p => Good (threshold z p)

noncomputable def poorChildren (z : ℝ) : Finset ℤ := by
  classical
  exact (primeBand z t).filter fun p => ¬ Good (threshold z p)

def Rich (z : ℝ) : Prop :=
  testScale z / (20000 * Real.log z) ≤ ((goodChildren z t).card : ℝ)

theorem poorCenter_iff_not_good (z : ℝ) : PoorCenter z ↔ ¬ Good z := by
  simp only [PoorCenter, Good, primeBand, card_map, testScale, not_le]

private theorem mem_goodChildren {z b : ℝ} {p : ℤ} (hp : p ∈ goodChildren z b) :
    p ∈ primeBand z b ∧ Good (threshold z p) := by
  classical
  exact mem_filter.mp hp

private theorem mem_poorChildren {z : ℝ} {p : ℤ} (hp : p ∈ poorChildren z) :
    p ∈ primeBand z t ∧ ¬ Good (threshold z p) := by
  classical
  exact mem_filter.mp hp

theorem poor_count_of_good_not_rich {z : ℝ} (hg : Good z) (hnr : ¬ Rich z) :
    testScale z / (20000 * Real.log z) ≤ ((poorChildren z).card : ℝ) := by
  classical
  have h := card_filter_add_card_filter_not (s := primeBand z t) (p := fun p => Good (threshold z p))
  have hc : ((goodChildren z t).card : ℝ) + ((poorChildren z).card : ℝ) =
      ((primeBand z t).card : ℝ) := by exact_mod_cast h
  unfold Good at hg
  unfold Rich at hnr
  push Not at hnr
  have hd : testScale z / (10000 * Real.log z) = 2 * (testScale z / (20000 * Real.log z)) := by
    by_cases hz : Real.log z = 0
    · simp [hz]
    · field_simp [hz]
      ring
  linarith

private theorem fourth_root_large {X : ℝ} (hX : (10 : ℝ) ^ 12 ≤ X) :
    (1000 : ℝ) ≤ X ^ (1 / 4 : ℝ) := calc
  _ = ((1000 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast (1000 : ℝ) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1000),
      show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one]
  _ ≤ _ := Real.rpow_le_rpow (by positivity)
    ((by norm_num : (1000 : ℝ) ^ (4 : ℕ) ≤ 10 ^ 12).trans hX) (by norm_num)

private theorem outer_bounds {b : ℝ} (hb : b = t ∨ b = 8 / 15) :
    1 / 4 ≤ b ∧ b ≤ 3 / 4 := by rcases hb with rfl | rfl <;> norm_num

private theorem X_bounds {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X) :
    (10 : ℝ) ^ 13 ≤ X ∧ 1 < X := by
  have h : (10 : ℝ) ^ 13 ≤ X :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by decide : (13 : ℕ) ≤ 500)).trans hX
  exact ⟨h, (by norm_num : (1 : ℝ) < 10 ^ 13).trans_le h⟩

theorem threshold_range {X b p : ℝ} (hX : (10 : ℝ) ^ 12 ≤ X)
    (hb : b = t ∨ b = 8 / 15) (hp : X + X ^ b ≤ p) (hp' : p ≤ X + 2 * X ^ b) :
    scaleU X b / 2 ≤ threshold X p ∧ threshold X p ≤ 101 * scaleU X b / 100 := by
  let U := scaleU X b
  let P := X ^ b
  have hxbig : (1000 : ℝ) ≤ X := (by norm_num : (1000 : ℝ) ≤ 10 ^ 12).trans hX
  have hx1 : 1 ≤ X := by linarith only [hxbig]
  have hx : 0 < X := by linarith only [hxbig]
  have hU : 0 < U := by unfold U scaleU; positivity
  have hP : 0 < P := by unfold P; positivity
  have hd : 0 < p - X := by linarith
  have hUP : U * P = X ^ (2 : ℕ) := by
    unfold U scaleU P
    rw [← Real.rpow_add hx, show 2 - b + b = (2 : ℝ) by ring, Real.rpow_two]
  have hRatio : X / U ≤ 1 / 1000 := calc
    _ = X ^ ((1 : ℝ) - (2 - b)) := by unfold U scaleU; rw [Real.rpow_sub hx 1 (2 - b), Real.rpow_one]
    _ ≤ X ^ (-1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [(outer_bounds hb).2])
    _ = (X ^ (1 / 4 : ℝ))⁻¹ := by rw [← Real.rpow_neg hx.le]; norm_num
    _ ≤ _ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1000)
        (fourth_root_large hX)
  have hXu : X ≤ U / 1000 := calc
    X ≤ (1 / 1000 : ℝ) * U := (div_le_iff₀ hU).mp hRatio
    _ = _ := by ring
  have hlo : U / 2 ≤ X * (X + 1) / (p - X) := by
    apply (le_div_iff₀ hd).2
    calc
      _ ≤ (U / 2) * (2 * P) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = X ^ 2 := by rw [← hUP]; ring
      _ ≤ _ := by nlinarith only [hx.le]
  have hupper : X * (X + 1) / (p - X) ≤ U * (1 + 1 / X) := by
    calc
      _ ≤ X * (X + 1) / P := div_le_div_of_nonneg_left (by positivity) hP (by linarith)
      _ = _ := by
        apply (div_eq_iff hP.ne').2
        rw [show (U * (1 + 1 / X)) * P = (U * P) * (1 + 1 / X) by ring, hUP]
        field_simp [hx.ne']
  have hinv : 1 / X ≤ (1 / 1000 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hxbig
  have hh := mul_le_mul_of_nonneg_left (show 1 + 1 / X ≤ (1001 / 1000 : ℝ) by linarith) hU.le
  unfold threshold
  constructor <;> linarith

theorem second_threshold_range {X b p v : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hb : b = t ∨ b = 8 / 15) (hp : X + X ^ b ≤ p) (hp' : p ≤ X + 2 * X ^ b)
    (hv : threshold X p + (threshold X p) ^ t ≤ v)
    (hv' : v ≤ threshold X p + 2 * (threshold X p) ^ t) :
    threshold (threshold X p) v ∈ Set.Icc (scaleV X b / 8) (2 * scaleV X b) := by
  let U := scaleU X b
  let V := scaleV X b
  let Y := threshold X p
  obtain ⟨hX13, hX1⟩ := X_bounds hX
  have hX12 : (10 : ℝ) ^ 12 ≤ X := (by norm_num : (10 : ℝ) ^ 12 ≤ 10 ^ 13).trans hX13
  have hx : 0 < X := zero_lt_one.trans hX1
  have hU : 0 < U := by unfold U scaleU; positivity
  have hV : 0 < V := by unfold V scaleV; positivity
  obtain ⟨hylo, hyhi⟩ := threshold_range hX12 hb hp hp'
  have hylo' : U / 2 ≤ Y := hylo
  have hyhi' : Y ≤ 101 * U / 100 := hyhi
  have hXU : X ≤ U := by
    unfold U scaleU
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith [(outer_bounds hb).2] : (1 : ℝ) ≤ 2 - b)
  have hY12 : (10 : ℝ) ^ 12 ≤ Y := by norm_num at hX13 ⊢; linarith only [hX13, hXU, hylo']
  have hY0 : 0 < Y := (by positivity : 0 < U / 2).trans_le hylo'
  obtain ⟨hZlo, hZhi⟩ := threshold_range hY12 (Or.inl rfl : t = t ∨ t = 8 / 15) hv hv'
  have hYa : scaleU Y t = Y ^ a := by unfold scaleU; congr 1; norm_num
  rw [hYa] at hZlo hZhi
  have hl : V / 4 ≤ Y ^ a := calc
    _ = (1 / 4 : ℝ) * U ^ a := by unfold V scaleV; ring
    _ ≤ (1 / 2 : ℝ) ^ a * U ^ a := mul_le_mul_of_nonneg_right
      (by
        have h := Real.rpow_le_rpow_of_exponent_ge
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
          (by norm_num : a ≤ (2 : ℝ))
        norm_num [Real.rpow_two] at h
        exact h) (by positivity)
    _ = (U / 2) ^ a := by rw [show U / 2 = (1 / 2 : ℝ) * U by ring, Real.mul_rpow (by norm_num) hU.le]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hylo' (by norm_num)
  have h101 : (101 / 100 : ℝ) ^ a ≤ (101 / 100 : ℝ) ^ (2 : ℕ) := by
    have h := Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 101 / 100) (by norm_num : a ≤ (2 : ℝ))
    simpa only [Real.rpow_two] using h
  have hh : Y ^ a ≤ (101 / 100 : ℝ) ^ (2 : ℕ) * V := calc
    _ ≤ ((101 / 100 : ℝ) * U) ^ a := Real.rpow_le_rpow hY0.le (by linarith) (by norm_num)
    _ = (101 / 100 : ℝ) ^ a * V := by unfold V scaleV; rw [Real.mul_rpow (by norm_num) hU.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right h101 hV.le
  exact ⟨by linarith, by norm_num at hh; linarith only [hh, hZhi, hV.le]⟩

noncomputable def ordinaryStart (z : ℝ) : ℝ := z + (11 / 10) * testScale z

theorem ordinary_overlap {X b z z' : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hb : b = t ∨ b = 8 / 15)
    (hz : z ∈ Set.Icc (scaleV X b / 8) (2 * scaleV X b))
    (hz' : z' ∈ Set.Icc (scaleV X b / 8) (2 * scaleV X b))
    (hinter : (testInterval X b (ordinaryStart z) ∩ testInterval X b (ordinaryStart z')).Nonempty) :
    |z - z'| ≤ scaleU X b := by
  let U := scaleU X b
  let V := scaleV X b
  have hX1 := (X_bounds hX).2
  have hX12 : (10 : ℝ) ^ 12 ≤ X :=
    (by norm_num : (10 : ℝ) ^ 12 ≤ 10 ^ 13).trans (X_bounds hX).1
  have hXu : X ≤ U := by
    unfold U scaleU
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1.le
      (by linarith [(outer_bounds hb).2] : (1 : ℝ) ≤ 2 - b)
  have hU1 : 1 ≤ U := hX1.le.trans hXu
  have hU : 0 < U := zero_lt_one.trans_le hU1
  have hV : 0 < V := by unfold V scaleV; positivity
  have hroot := fourth_root_large (hX12.trans hXu)
  have ht : testScale V ≤ U ^ (3 / 4 : ℝ) := by
    unfold testScale V scaleV
    rw [← Real.rpow_mul hU.le]
    exact Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num)
  have hwidth : 3 * testScale V ≤ U := calc
    _ ≤ U ^ (1 / 4 : ℝ) * U ^ (3 / 4 : ℝ) :=
      mul_le_mul (by linarith only [hroot]) ht (by unfold testScale; positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hU, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one]
  have hsmall (z : ℝ) (hz : z ∈ Set.Icc (V / 8) (2 * V)) (y : ℝ)
      (hy : y ∈ testInterval X b (ordinaryStart z)) : z ≤ y ∧ y ≤ z + U := by
    have hz0 : 0 < z := (by positivity : 0 < V / 8).trans_le hz.1
    have htwo : (2 : ℝ) ^ t ≤ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : t ≤ 1)
      simpa only [Real.rpow_one] using h
    have htZ : testScale z ≤ 2 * testScale V := calc
      _ ≤ (2 * V) ^ t := Real.rpow_le_rpow hz0.le hz.2 (by norm_num)
      _ = (2 : ℝ) ^ t * testScale V := by unfold testScale; rw [Real.mul_rpow (by norm_num) hV.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        htwo (by unfold testScale; positivity)
    have hlo : z + (11 / 10) * testScale z ≤ y := hy.1
    have hhi : y ≤ z + (11 / 10) * testScale z + testScale V / 100 := hy.2
    have htZ0 : 0 < testScale z := by unfold testScale; positivity
    have htV0 : 0 < testScale V := by unfold testScale; positivity
    exact ⟨by linarith only [hlo, htZ0.le], by linarith only [hhi, htZ, htV0.le, hwidth]⟩
  obtain ⟨y, hy, hy'⟩ := hinter
  obtain ⟨h1, h2⟩ := hsmall z hz y hy
  obtain ⟨h3, h4⟩ := hsmall z' hz' y hy'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem half_count_lower {X b p : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hb : b = t ∨ b = 8 / 15) (hp : X + X ^ b ≤ p) (hp' : p ≤ X + 2 * X ^ b) :
    testScale (scaleU X b) / (80000 * Real.log X) ≤
      testScale (threshold X p) / (20000 * Real.log (threshold X p)) := by
  let U := scaleU X b
  let Y := threshold X p
  obtain ⟨hX13, hX1⟩ := X_bounds hX
  have hX12 : (10 : ℝ) ^ 12 ≤ X := (by norm_num : (10 : ℝ) ^ 12 ≤ 10 ^ 13).trans hX13
  have hx : 0 < X := zero_lt_one.trans hX1
  have hU : 0 < U := by unfold U scaleU; positivity
  obtain ⟨hYlo, hYhi⟩ := threshold_range hX12 hb hp hp'
  have hXU : X ≤ U := by
    unfold U scaleU
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith [(outer_bounds hb).2] : (1 : ℝ) ≤ 2 - b)
  have hY1 : 1 < Y := by norm_num at hX13; linarith only [hX13, hXU, hYlo]
  have hYlog : 0 < Real.log Y := Real.log_pos hY1
  have hXlog : 0 < Real.log X := Real.log_pos hX1
  have hYsq : Y ≤ X ^ (2 : ℝ) := calc
    _ ≤ (101 / 100 : ℝ) * U := by linarith [hYhi]
    _ ≤ X ^ (1 / 4 : ℝ) * X ^ (7 / 4 : ℝ) := mul_le_mul
      (by linarith [fourth_root_large hX12]) (Real.rpow_le_rpow_of_exponent_le hX1.le
        (by linarith [(outer_bounds hb).1] : 2 - b ≤ 7 / 4)) hU.le (by positivity)
    _ = _ := by rw [← Real.rpow_add hx]; norm_num
  have hlog : Real.log Y ≤ 2 * Real.log X := by
    simpa only [Real.log_rpow hx] using Real.log_le_log (zero_lt_one.trans hY1) hYsq
  have hhalf : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ t := by
    have h := Real.rpow_le_rpow_of_exponent_ge
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : t ≤ 1)
    simpa only [Real.rpow_one] using h
  have hpow : testScale U / 2 ≤ testScale Y := calc
    _ = (1 / 2 : ℝ) * U ^ t := by unfold testScale; ring
    _ ≤ (1 / 2 : ℝ) ^ t * U ^ t := mul_le_mul_of_nonneg_right hhalf (by positivity)
    _ = (U / 2) ^ t := by
      rw [show U / 2 = (1 / 2 : ℝ) * U by ring, Real.mul_rpow (by norm_num) hU.le]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hYlo (by norm_num)
  change testScale U / (80000 * Real.log X) ≤ testScale Y / (20000 * Real.log Y)
  calc
    _ = (testScale U / 2) / (40000 * Real.log X) := by
      field_simp [hXlog.ne']
      ring
    _ ≤ testScale Y / (40000 * Real.log X) := div_le_div_of_nonneg_right hpow (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by unfold testScale; positivity) (by positivity) (by linarith)

theorem lower_paired_count {X b : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X) (hb : b = t ∨ b = 8 / 15)
    (hfirst : X ^ b / (20000 * Real.log X) ≤ ((goodChildren X b).card : ℝ))
    (hNo : ∀ p ∈ goodChildren X b, ¬ Rich (threshold X p)) :
    lowerCount X b ≤ (((goodChildren X b).sigma (fun p => poorChildren (threshold X p))).card : ℝ) := by
  let P := goodChildren X b
  let labels (p : ℤ) := poorChildren (threshold X p)
  let W := testScale (scaleU X b)
  let L := Real.log X
  have hx := (X_bounds hX).2
  have hX0 : 0 < X := zero_lt_one.trans hx
  have hL : 0 < L := Real.log_pos hx
  have hW : 0 < W := by unfold W testScale scaleU; positivity
  have hrows (p : ℤ) (hp : p ∈ P) : W / (80000 * L) ≤ ((labels p).card : ℝ) := by
    obtain ⟨hp0, hpGood⟩ := mem_goodChildren hp
    obtain ⟨hl, hh⟩ := primeBand_location hX0 hp0
    exact (half_count_lower hX hb hl hh).trans (poor_count_of_good_not_rich hpGood (hNo p hp))
  change lowerCount X b ≤ ((P.sigma labels).card : ℝ)
  rw [card_sigma, Nat.cast_sum]
  calc
    _ ≤ (X ^ b / (20000 * L)) * (W / (80000 * L)) := by
      change (1 / (10 : ℝ) ^ (10 : ℕ)) * X ^ b * W / L ^ 2 ≤
        (X ^ b / (20000 * L)) * (W / (80000 * L))
      field_simp [hL.ne']
      nlinarith only [mul_nonneg (show 0 ≤ X ^ b by positivity) hW.le]
    _ ≤ (P.card : ℝ) * (W / (80000 * L)) := mul_le_mul_of_nonneg_right hfirst (by positivity)
    _ = ∑ _p ∈ P, W / (80000 * L) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum hrows

/-- Continuation at either first exponent, provided the first generation
contains the stipulated number of good thresholds. -/
theorem good_children_include_rich_restricted {X b : ℝ}
    (hX : (10 : ℝ) ^ 500 ≤ X) (hb : b = t ∨ b = 8 / 15)
    (hVar : RestrictedVariance202)
    (hfirst : X ^ b / (20000 * Real.log X) ≤ ((goodChildren X b).card : ℝ)) :
    ∃ p ∈ goodChildren X b, Rich (threshold X p) := by
  classical
  by_contra! hNo
  let U := scaleU X b
  let V := scaleV X b
  let P := goodChildren X b
  let labels (p : ℤ) := poorChildren (threshold X p)
  let Z (p v : ℤ) := threshold (threshold X p) v
  let start (p v : ℤ) := ordinaryStart (Z p v)
  have hX0 := zero_lt_one.trans (X_bounds hX).2
  have hX12 : (10 : ℝ) ^ 12 ≤ X :=
    (by norm_num : (10 : ℝ) ^ 12 ≤ 10 ^ 13).trans (X_bounds hX).1
  have hU : 0 < U := by unfold U scaleU; positivity
  have hP (p : ℤ) (hp : p ∈ P) : X + X ^ b ≤ (p : ℝ) ∧ (p : ℝ) ≤ X + 2 * X ^ b :=
    primeBand_location hX0 (mem_goodChildren hp).1
  have hinner (p : ℤ) (hp : p ∈ P) (v : ℤ) (hv : v ∈ labels p) :
      threshold X p + threshold X p ^ t ≤ (v : ℝ) ∧ (v : ℝ) ≤ threshold X p + 2 * threshold X p ^ t :=
    primeBand_location ((by positivity : 0 < U / 2).trans_le
      (threshold_range hX12 hb (hP p hp).1 (hP p hp).2).1) (mem_poorChildren hv).1
  have hZ (p : ℤ) (hp : p ∈ P) (v : ℤ) (hv : v ∈ labels p) : Z p v ∈ Set.Icc (V / 8) (2 * V) :=
    second_threshold_range hX hb (hP p hp).1 (hP p hp).2 (hinner p hp v hv).1 (hinner p hp v hv).2
  have hplacement (p : ℤ) (hp : p ∈ P) (q : ℤ) (hq : q ∈ P)
      (v : ℤ) (hv : v ∈ labels p) (w : ℤ) (hw : w ∈ labels q) :
      (testInterval X b (start p v) ∩ testInterval X b (start q w)).Nonempty →
        |Z p v - Z q w| ≤ U :=
    ordinary_overlap hX hb (hZ p hp v hv) (hZ q hq w hw)
  have hcount := lower_paired_count hX hb hfirst hNo
  have hlower : lowerCover X b ≤ volume.real (testCover X b P labels start) :=
    dc4_cover_lower P labels start hX hb hP hinner hplacement hcount
  have hupper : volume.real (testCover X b P labels start) ≤ dc2Allowance X b := by
    apply dc2_ordinary_at_scales_restricted (P.sigma labels) (fun pv => Z pv.1 pv.2) hX hb (Or.inr rfl) hVar
    · intro pv hpv
      obtain ⟨hp, hv⟩ := mem_sigma.mp hpv
      exact hZ pv.1 hp pv.2 hv
    · intro pv hpv
      obtain ⟨_, hv⟩ := mem_sigma.mp hpv
      exact (poorCenter_iff_not_good _).mpr (mem_poorChildren hv).2
  exact dc2_contradiction hX hb hlower hupper

/-- The rich-child implication for the original exponent (3/8), with a
natural prime witness on the actual closed band. -/
theorem rich_has_rich_child_restricted {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hVar : RestrictedVariance202) (hr : Rich X) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Icc (X + X ^ t) (X + 2 * X ^ t) ∧
      Good (threshold X p) ∧ Rich (threshold X p) := by
  have hX0 := zero_lt_one.trans (X_bounds hX).2
  obtain ⟨p, hp, hRich⟩ := good_children_include_rich_restricted hX (Or.inl rfl : t = t ∨ t = 8 / 15) hVar hr
  obtain ⟨hp0, hpGood⟩ := mem_goodChildren hp
  obtain ⟨q, rfl, hq, hl, hh⟩ := (mem_primeBand hX0).mp hp0
  exact ⟨q, hq, ⟨hl, hh⟩, by simpa only [Int.cast_natCast] using hpGood,
    by simpa only [Int.cast_natCast] using hRich⟩

theorem good_children_include_rich {X b : ℝ}
    (hX : (10 : ℝ) ^ 500 ≤ X) (hb : b = t ∨ b = 8 / 15)
    (hVar : PrimeOnlyVariance202)
    (hfirst : X ^ b / (20000 * Real.log X) ≤ ((goodChildren X b).card : ℝ)) :
    ∃ p ∈ goodChildren X b, Rich (threshold X p) :=
  good_children_include_rich_restricted hX hb hVar.restrict hfirst

theorem rich_has_rich_child {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hVar : PrimeOnlyVariance202) (hr : Rich X) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Icc (X + X ^ t) (X + 2 * X ^ t) ∧
      Good (threshold X p) ∧ Rich (threshold X p) :=
  rich_has_rich_child_restricted hX hVar.restrict hr

#print axioms mem_primeBand
#print axioms poor_count_of_good_not_rich
#print axioms threshold_range
#print axioms second_threshold_range
#print axioms ordinary_overlap
#print axioms lower_paired_count
#print axioms good_children_include_rich
#print axioms rich_has_rich_child

end DeficientContinuation
