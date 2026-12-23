/- Adapted for standalone verification of RH470. Only the imports were changed. -/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import DeficientContinuation

@[expose] public section

/-!
# The long-band entrance at exponent 8/15

The original Schoenfeld input and the prime-only interval variance are
two ways to supply the endpoint mass. The variance also controls the
poor first thresholds in either proof.
-/

namespace DeficientEntrance

open Finset MeasureTheory DeficientOverlap DeficientCollision DeficientMeasure
open DeficientExceptional DeficientContinuation
open scoped ENNReal

noncomputable abbrev b : ℝ := 8 / 15

def SchoenfeldTheta : Prop :=
  ∀ x : ℝ, 599 ≤ x →
    |Chebyshev.theta x - x| ≤ Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi)

private theorem base_le {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X) {n : ℕ} (hn : n ≤ 500) :
    (10 : ℝ) ^ n ≤ X :=
  (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hn).trans hX

private theorem large_rpow {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X) {k n : ℕ}
    (hn : 0 < n) (hkn : k * n ≤ 500) :
    (10 : ℝ) ^ k ≤ X ^ (1 / (n : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    _ = ((((10 : ℝ) ^ k) ^ n) ^ (1 / (n : ℝ))) := by
      rw [← Real.rpow_natCast ((10 : ℝ) ^ k) n, ← Real.rpow_mul (by positivity),
        show (n : ℝ) * (1 / (n : ℝ)) = 1 by field_simp [hnR.ne'], Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (by positivity)
      ((by rw [← pow_mul]; exact base_le hX hkn) : ((10 : ℝ) ^ k) ^ n ≤ X) (by positivity)

private theorem x_gt_one {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X) : 1 < X :=
  (by norm_num : (1 : ℝ) < 10 ^ 12).trans_le (base_le hX (by decide : (12 : ℕ) ≤ 500))

private theorem log_pow_le {X : ℝ} (hx : 1 < X) (k : ℕ) :
    (Real.log X) ^ k ≤ (256 : ℝ) ^ k * X ^ ((k : ℝ) / 256) := by
  have hx0 := zero_lt_one.trans hx
  have h := Real.log_le_sub_one_of_pos (show 0 < X ^ (1 / 256 : ℝ) by positivity)
  rw [Real.log_rpow hx0] at h
  have hlog : Real.log X ≤ 256 * X ^ (1 / 256 : ℝ) := by linarith [h]
  calc
    _ ≤ (256 * X ^ (1 / 256 : ℝ)) ^ k := pow_le_pow_left₀ (Real.log_nonneg hx.le) hlog k
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast (X ^ (1 / 256 : ℝ)) k, ← Real.rpow_mul hx0.le]
      congr 2
      ring

private theorem endpoint_log_budget {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X) :
    4 * (Real.log X) ^ 2 < X ^ (1 / 30 : ℝ) := by
  have hx := x_gt_one hX
  have hx0 := zero_lt_one.trans hx
  have hlarge := large_rpow hX (k := 7) (n := 64) (by decide) (by decide)
  calc
    _ ≤ 4 * ((256 : ℝ) ^ (2 : ℕ) * X ^ ((2 : ℕ) / (256 : ℝ))) :=
      mul_le_mul_of_nonneg_left (log_pow_le hx 2) (by norm_num)
    _ = (4 * (256 : ℝ) ^ (2 : ℕ)) * X ^ (1 / 128 : ℝ) := by
      norm_num
      ring
    _ < (10 : ℝ) ^ (7 : ℕ) * X ^ (1 / 128 : ℝ) :=
      mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ ≤ X ^ (1 / 64 : ℝ) * X ^ (1 / 128 : ℝ) :=
      mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)

private theorem poor_log_budget {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X) :
    8 * (10 : ℝ) ^ (12 : ℕ) * (Real.log X) ^ 3 < X ^ (1 / 6 : ℝ) := by
  have hx := x_gt_one hX
  have hx0 := zero_lt_one.trans hx
  have hlarge := large_rpow hX (k := 30) (n := 16) (by decide) (by decide)
  calc
    _ ≤ (8 * (10 : ℝ) ^ (12 : ℕ)) * ((256 : ℝ) ^ (3 : ℕ) * X ^ ((3 : ℕ) / (256 : ℝ))) :=
      mul_le_mul_of_nonneg_left (log_pow_le hx 3) (by positivity)
    _ = (8 * (10 : ℝ) ^ (12 : ℕ) * (256 : ℝ) ^ (3 : ℕ)) * X ^ (3 / 256 : ℝ) := by push_cast; ring
    _ < (10 : ℝ) ^ (30 : ℕ) * X ^ (3 / 256 : ℝ) :=
      mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ ≤ X ^ (1 / 16 : ℝ) * X ^ (3 / 256 : ℝ) :=
      mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)

private theorem band_right_le {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X) :
    X + 2 * X ^ b ≤ 2 * X := by
  have hx := x_gt_one hX
  have hx0 := zero_lt_one.trans hx
  have hlarge := large_rpow hX (k := 3) (n := 4) (by decide) (by decide)
  have h : 2 * X ^ b ≤ X := calc
    _ ≤ X ^ (1 / 4 : ℝ) * X ^ b := mul_le_mul_of_nonneg_right (by linarith only [hlarge]) (by positivity)
    _ ≤ X ^ (1 : ℝ) := by
      rw [← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
    _ = _ := Real.rpow_one X
  linarith

private theorem endpoint_error {X y : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X) (hS : SchoenfeldTheta)
    (hl : X ≤ y) (hu : y ≤ 2 * X) :
    |Chebyshev.theta y - y| ≤ Real.sqrt X * (Real.log X) ^ 2 := by
  have hX2 : 2 ≤ X := (by norm_num : (2 : ℝ) ≤ 10 ^ 12).trans
    (base_le hX (by decide : (12 : ℕ) ≤ 500))
  have hx : 0 < X := by linarith only [hX2]
  have hY : 599 ≤ y :=
    ((by norm_num : (599 : ℝ) ≤ 10 ^ 12).trans (base_le hX (by decide : (12 : ℕ) ≤ 500))).trans hl
  have hsqrt : Real.sqrt y ≤ 2 * Real.sqrt X := calc
    _ ≤ Real.sqrt (4 * X) := Real.sqrt_le_sqrt (by linarith only [hu, hx.le])
    _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hYsq : y ≤ X ^ (2 : ℕ) := by
    have h := mul_nonneg hx.le (show 0 ≤ X - 2 by linarith only [hX2])
    nlinarith only [h, hu]
  have hlog : Real.log y ≤ 2 * Real.log X := by
    simpa [Real.log_pow] using Real.log_le_log (hx.trans_le hl) hYsq
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith only [hY])
  have hnum : Real.sqrt y * (Real.log y) ^ 2 ≤ (2 * Real.sqrt X) * (2 * Real.log X) ^ 2 :=
    mul_le_mul hsqrt (pow_le_pow_left₀ hlog0 hlog 2) (by positivity) (by positivity)
  calc
    _ ≤ Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi) := hS y hY
    _ ≤ ((2 * Real.sqrt X) * (2 * Real.log X) ^ 2) / (8 * Real.pi) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ ((2 * Real.sqrt X) * (2 * Real.log X) ^ 2) / 8 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [Real.pi_gt_three])
    _ = _ := by ring

theorem long_endpoint_theta {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X) (hS : SchoenfeldTheta) :
    X ^ b / 2 < Chebyshev.theta (X + 2 * X ^ b) - Chebyshev.theta (X + X ^ b) := by
  have hx := zero_lt_one.trans (x_gt_one hX)
  have hP : 0 < X ^ b := by positivity
  have hRight := band_right_le hX
  have h1 := endpoint_error hX hS (y := X + X ^ b)
    (by linarith only [hP.le]) (by linarith only [hP.le, hRight])
  have h2 := endpoint_error hX hS (y := X + 2 * X ^ b) (by linarith only [hP.le]) hRight
  have hsmall : 4 * Real.sqrt X * (Real.log X) ^ 2 < X ^ b := calc
    _ = Real.sqrt X * (4 * (Real.log X) ^ 2) := by ring
    _ < Real.sqrt X * X ^ (1 / 30 : ℝ) :=
      mul_lt_mul_of_pos_left (endpoint_log_budget hX) (Real.sqrt_pos.mpr hx)
    _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]; congr 1; norm_num
  linarith only [(abs_le.mp h1).2, (abs_le.mp h2).1, hsmall]

/-- The prime-only variance supplies the original long-band endpoint mass. -/
theorem long_endpoint_theta_of_restricted_variance {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hVar : RestrictedVariance202) :
    X ^ b / 2 < Chebyshev.theta (X + 2 * X ^ b) - Chebyshev.theta (X + X ^ b) := by
  let H := X ^ b
  let A := X + H
  let B := X + 2 * H
  have hx := x_gt_one hX
  have hx0 := zero_lt_one.trans hx
  have hH : 0 < H := by unfold H; positivity
  have hBA : B - A = H := by unfold B A; ring
  have hXA : X ≤ A := le_add_of_nonneg_right hH.le
  have hAB : A < B := by linarith only [hBA, hH]
  have hXB : X ≤ B := hXA.trans hAB.le
  have hB1 : 1 ≤ B := hx.le.trans hXB
  have hB13 : (10 : ℝ) ^ 13 ≤ B := (base_le hX (by decide : (13 : ℕ) ≤ 500)).trans hXB
  have hB0 : 0 < B := hx0.trans_le hXB
  have hsmall : (10 : ℝ) ^ 13 * H ≤ X := calc
    _ ≤ X ^ (7 / 15 : ℝ) * H := by
      apply mul_le_mul_of_nonneg_right _ hH.le
      have h := large_rpow hX (k := 13) (n := 3) (by decide) (by decide)
      exact h.trans (Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num))
    _ = X := by
      unfold H
      rw [← Real.rpow_add hx0, show (7 / 15 : ℝ) + b = 1 by norm_num, Real.rpow_one]
  have hnear : 5 * B / 6 ≤ A := by dsimp [B, A]; linarith only [hsmall, hH]
  have hshort : 3 * (B - A) / (4 * B) ≤ 1 / (10 : ℝ) ^ 13 := by
    rw [hBA, div_le_div_iff₀ (by positivity : 0 < 4 * B) (by positivity : (0 : ℝ) < 10 ^ 13)]
    linarith only [hsmall, hXB, hx0]
  have hB2 : B ≤ 2 * X := band_right_le hX
  have hBsq : B ≤ X ^ (2 : ℕ) := by
    have hX2 : 2 ≤ X := (by norm_num : (2 : ℝ) ≤ 10 ^ 8).trans
      (base_le hX (by decide : (8 : ℕ) ≤ 500))
    nlinarith only [hB2, mul_nonneg hx0.le (sub_nonneg.mpr hX2)]
  have hlog : Real.log B ≤ 2 * Real.log X := by
    simpa [Real.log_pow] using Real.log_le_log hB0 hBsq
  have hlarge : (77568 : ℝ) ≤ X ^ (1 / 30 : ℝ) := by
    have h := large_rpow hX (k := 5) (n := 30) (by decide) (by decide)
    exact (by norm_num : (77568 : ℝ) ≤ 10 ^ 5).trans h
  have hbudget : 310272 * (Real.log X) ^ 2 < X ^ (1 / 15 : ℝ) := calc
    _ = 77568 * (4 * (Real.log X) ^ 2) := by ring
    _ < 77568 * X ^ (1 / 30 : ℝ) := mul_lt_mul_of_pos_left (endpoint_log_budget hX) (by norm_num)
    _ ≤ X ^ (1 / 30 : ℝ) * X ^ (1 / 30 : ℝ) :=
      mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = _ := by rw [← Real.rpow_add hx0]; norm_num
  have hwide : 38784 * B * (Real.log B) ^ 2 < (B - A) ^ 2 := calc
    _ ≤ 38784 * (2 * X) * (2 * Real.log X) ^ 2 := by
      have hh := pow_le_pow_left₀ (Real.log_nonneg hB1) hlog 2
      exact mul_le_mul (mul_le_mul_of_nonneg_left hB2 (by norm_num)) hh (by positivity) (by positivity)
    _ = X * (310272 * (Real.log X) ^ 2) := by ring
    _ < X * X ^ (1 / 15 : ℝ) := mul_lt_mul_of_pos_left hbudget hx0
    _ = X ^ (1 : ℝ) * X ^ (1 / 15 : ℝ) := by rw [Real.rpow_one]
    _ = (B - A) ^ 2 := by
      rw [hBA]
      unfold H
      rw [← Real.rpow_two (X ^ b), ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
      congr 1
      norm_num
  have hFour : (4 : ℝ) ≤ H := by
    have hr := large_rpow hX (k := 1) (n := 3) (by decide) (by decide)
    exact ((by norm_num : (4 : ℝ) ≤ 10 ^ 1).trans hr).trans
      (Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num))
  have hδ : 0 < 3 * (B - A) / (4 * B) := by rw [hBA]; positivity
  have hδB : (3 * (B - A) / (4 * B)) * B = 3 * H / 4 := by
    rw [hBA]
    field_simp [hB0.ne']
  have hmass : 3 ≤ (3 * (B - A) / (4 * B)) * B := by rw [hδB]; linarith only [hFour]
  have hm := theta_mass_of_variance_at (hVar B _ hB13 hδ hshort hmass)
    (hx.le.trans hXA) hAB hnear hwide
  rw [hBA] at hm
  exact hm

private theorem long_prime_count_of_mass {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hMass : X ^ b / 2 < Chebyshev.theta (X + 2 * X ^ b) - Chebyshev.theta (X + X ^ b)) :
    X ^ b / (4 * Real.log X) ≤ ((primeBand X b).card : ℝ) := by
  classical
  let l := X + X ^ b
  let u := X + 2 * X ^ b
  let halfOpen := (Nat.primesLE ⌊u⌋₊).filter (fun p : ℕ => l < (p : ℝ))
  let whole := closedPrimes l u
  have hx := x_gt_one hX
  have hx0 := zero_lt_one.trans hx
  have hP : 0 < X ^ b := by positivity
  have hl : 0 ≤ l := by unfold l; positivity
  have hlu : l ≤ u := by unfold l u; linarith
  have hu : 0 ≤ u := hl.trans hlu
  have hθ : Chebyshev.theta u - Chebyshev.theta l =
      ∑ p ∈ halfOpen, Real.log (p : ℝ) := theta_sub_eq_sum_interval hl hlu
  have hsub : halfOpen ⊆ whole := by
    intro p hp
    obtain ⟨hp0, hp1⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp0, hp1.le⟩
  have hX2 : 2 ≤ X := (by norm_num : (2 : ℝ) ≤ 10 ^ 12).trans
    (base_le hX (by decide : (12 : ℕ) ≤ 500))
  have huX : u ≤ X ^ (2 : ℕ) := by
    have h := mul_nonneg hx0.le (show 0 ≤ X - 2 by linarith only [hX2])
    have hu2 : u ≤ 2 * X := band_right_le hX
    nlinarith only [h, hu2]
  have hlogp (p : ℕ) (hp : p ∈ whole) : Real.log (p : ℝ) ≤ 2 * Real.log X := by
    have hmem : p ∈ Nat.primesLE ⌊u⌋₊ := (mem_filter.mp hp).1
    obtain ⟨hpu, hp0⟩ := Nat.mem_primesLE.mp hmem
    have hple : (p : ℝ) ≤ u := (Nat.le_floor_iff hu).mp hpu
    have hpos : (0 : ℝ) < p := by exact_mod_cast hp0.pos
    simpa [Real.log_pow] using Real.log_le_log hpos (hple.trans huX)
  have hbound : Chebyshev.theta u - Chebyshev.theta l ≤ (whole.card : ℝ) * (2 * Real.log X) := calc
    _ = ∑ p ∈ halfOpen, Real.log (p : ℝ) := hθ
    _ ≤ ∑ p ∈ whole, Real.log (p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => Real.log_natCast_nonneg p)
    _ ≤ ∑ _p ∈ whole, 2 * Real.log X := sum_le_sum hlogp
    _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hstrong : X ^ b / 2 < Chebyshev.theta u - Chebyshev.theta l := hMass
  have hcard : (primeBand X b).card = whole.card := by simp only [primeBand, card_map, whole, l, u]
  rw [hcard]
  have hlog := Real.log_pos hx
  apply (div_le_iff₀ (by positivity : 0 < 4 * Real.log X)).2
  linarith only [hbound, hstrong]

theorem long_prime_count {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X) (hS : SchoenfeldTheta) :
    X ^ b / (4 * Real.log X) ≤ ((primeBand X b).card : ℝ) :=
  long_prime_count_of_mass hX (long_endpoint_theta hX hS)

theorem long_prime_count_of_restricted_variance {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hVar : RestrictedVariance202) :
    X ^ b / (4 * Real.log X) ≤ ((primeBand X b).card : ℝ) :=
  long_prime_count_of_mass hX (long_endpoint_theta_of_restricted_variance hX hVar)

theorem long_threshold_separation {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    {p q : ℤ} (hp : p ∈ primeBand X b) (hq : q ∈ primeBand X b) (hpq : p < q) :
    testScale (scaleU X b) < threshold X p - threshold X q := by
  let U := scaleU X b
  let P := X ^ b
  have hx := x_gt_one hX
  have hx0 := zero_lt_one.trans hx
  have hU : 0 < U := by unfold U scaleU; positivity
  have hP : 0 < P := by unfold P; positivity
  obtain ⟨hlp, hhp⟩ := primeBand_location hx0 hp
  obtain ⟨hlq, hhq⟩ := primeBand_location hx0 hq
  have hp0 : X < p := by linarith
  have hq0 : X < q := by linarith
  have hpq1 : (1 : ℝ) ≤ (q : ℝ) - p := by
    exact_mod_cast (show (1 : ℤ) ≤ q - p by omega)
  have hUP : U * P = X ^ (2 : ℕ) := by
    unfold U scaleU P
    rw [← Real.rpow_add hx0, show 2 - b + b = (2 : ℝ) by ring, Real.rpow_two]
  have hden : 0 < ((p : ℝ) - X) * ((q : ℝ) - X) := mul_pos (sub_pos.mpr hp0) (sub_pos.mpr hq0)
  have hdenMax : ((p : ℝ) - X) * ((q : ℝ) - X) ≤ (2 * P) * (2 * P) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  have hdiff : U / (4 * P) ≤ threshold X p - threshold X q := by
    rw [threshold_difference X p q hp0 hq0]
    apply (div_le_div_iff₀ (by positivity : 0 < 4 * P) hden).2
    calc
      _ ≤ U * ((2 * P) * (2 * P)) := mul_le_mul_of_nonneg_left hdenMax hU.le
      _ = (U * P) * (4 * P) := by ring
      _ ≤ (((q : ℝ) - p) * (X * (X + 1))) * (4 * P) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [hUP]
        calc
          _ ≤ X * (X + 1) := by nlinarith only [hx0.le]
          _ ≤ _ := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hpq1 (by positivity : 0 ≤ X * (X + 1))
  have hroot := large_rpow hX (k := 3) (n := 4) (by decide) (by decide)
  have hgap : 4 * P < U ^ (5 / 8 : ℝ) := calc
    _ < X ^ (1 / 4 : ℝ) * P := mul_lt_mul_of_pos_right (by linarith only [hroot]) hP
    _ ≤ _ := by
      unfold U scaleU P
      rw [← Real.rpow_add hx0, ← Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
  have hW : 0 < testScale U := by unfold testScale; positivity
  have hgap' : testScale U < U / (4 * P) := by
    apply (lt_div_iff₀ (by positivity : 0 < 4 * P)).2
    calc
      _ < testScale U * U ^ (5 / 8 : ℝ) := mul_lt_mul_of_pos_left hgap hW
      _ = U := by
        unfold testScale
        rw [← Real.rpow_add hU, show (3 / 8 : ℝ) + 5 / 8 = 1 by norm_num, Real.rpow_one]
  exact hgap'.trans_le hdiff

theorem long_tests_disjoint {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    {p q : ℤ} (hp : p ∈ primeBand X b) (hq : q ∈ primeBand X b) (hne : p ≠ q) :
    Disjoint (ordinaryTest (scaleU X b) (threshold X p)) (ordinaryTest (scaleU X b) (threshold X q)) := by
  have hx := zero_lt_one.trans (x_gt_one hX)
  have hX12 := base_le hX (by decide : (12 : ℕ) ≤ 500)
  have hU : 0 < scaleU X b := by unfold scaleU; positivity
  have hW : 0 < testScale (scaleU X b) := by unfold testScale; positivity
  have hordered (r s : ℤ) (hr : r ∈ primeBand X b) (hs : s ∈ primeBand X b) (hlt : r < s) :
      Disjoint (ordinaryTest (scaleU X b) (threshold X r)) (ordinaryTest (scaleU X b) (threshold X s)) := by
    have hsep := long_threshold_separation hX hr hs hlt
    obtain ⟨hl, hh⟩ := primeBand_location hx hs
    have hYs : 0 ≤ threshold X s := (by positivity : 0 ≤ scaleU X b / 2).trans
      (threshold_range hX12 (Or.inr rfl : b = t ∨ b = 8 / 15) hl hh).1
    have hmono : testScale (threshold X s) ≤ testScale (threshold X r) :=
      Real.rpow_le_rpow hYs (by linarith only [hsep, hW]) (by norm_num)
    apply Set.disjoint_left.mpr
    intro y hyR hyS
    have hl := hyR.1
    have hh := hyS.2
    change threshold X r + (11 / 10) * testScale (threshold X r) ≤ y at hl
    change y ≤ threshold X s + (11 / 10) * testScale (threshold X s) +
      testScale (scaleU X b) / 100 at hh
    linarith only [hl, hh, hsep, hmono, hW]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hordered p q hp hq hlt
  · exact (hordered q p hq hp hgt).symm

noncomputable def poorFirst (X : ℝ) : Finset ℤ := by
  classical
  exact (primeBand X b).filter fun p => ¬ Good (threshold X p)

/-- Failed first thresholds are counted by the sum of their disjoint
ordinary tests, with the original (U^t/100) interval width. -/
theorem poor_first_count_restricted {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X) (hVar : RestrictedVariance202) :
    ((poorFirst X).card : ℝ) ≤ (10 : ℝ) ^ (12 : ℕ) * (scaleU X b) ^ (1 / 4 : ℝ) * (Real.log X) ^ 2 := by
  classical
  let U := scaleU X b
  let W := testScale U
  let J (p : ℤ) := ordinaryTest U (threshold X p)
  let S := poorFirst X
  have hx := zero_lt_one.trans (x_gt_one hX)
  have hX12 := base_le hX (by decide : (12 : ℕ) ≤ 500)
  have hU : 0 < U := by unfold U scaleU; positivity
  have hW : 0 < W := by unfold W testScale; positivity
  have hband (p : ℤ) (hp : p ∈ S) : p ∈ primeBand X b := (mem_filter.mp hp).1
  have hpairs : Set.PairwiseDisjoint (S : Set ℤ) J := by
    intro p hp q hq hne
    exact long_tests_disjoint hX (hband p hp) (hband q hq) hne
  have hcount : volume.real (cover S J) = (S.card : ℝ) * (W / 100) := by
    unfold cover
    rw [measureReal_biUnion_finset hpairs (fun _ _ => measurableSet_Icc)
      (fun p _ => Real.volume_Icc.trans_ne ENNReal.ofReal_ne_top)]
    calc
      _ = ∑ _p ∈ S, W / 100 := by
        refine sum_congr rfl fun p _ => ?_
        have hwidth : 0 ≤ W / 100 := by positivity
        unfold J ordinaryTest
        rw [Real.volume_real_Icc_of_le (by exact le_add_of_nonneg_right hwidth), add_sub_cancel_left]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hbound : volume.real (cover S J) ≤
      (10 : ℝ) ^ (10 : ℕ) * U ^ (5 / 8 : ℝ) * (Real.log X) ^ 2 := by
    apply dc2_ordinary_at_scales_restricted S (fun p : ℤ => threshold X p) hX
      (Or.inr rfl : b = t ∨ b = 8 / 15) (Or.inl rfl) hVar
    · intro p hp
      obtain ⟨hl, hh⟩ := primeBand_location hx (hband p hp)
      obtain ⟨hlo, hhi⟩ := threshold_range hX12 (Or.inr rfl : b = t ∨ b = 8 / 15) hl hh
      have hlo' : U / 2 ≤ threshold X p := hlo
      have hhi' : threshold X p ≤ 101 * U / 100 := hhi
      change threshold X p ∈ Set.Icc (U / 8) (2 * U)
      exact ⟨by linarith only [hlo', hU.le], by linarith only [hhi', hU.le]⟩
    · intro p hp
      exact (poorCenter_iff_not_good _).mpr (mem_filter.mp hp).2
  rw [hcount] at hbound
  have hUW : U ^ (1 / 4 : ℝ) * W = U ^ (5 / 8 : ℝ) := by
    unfold W testScale
    rw [← Real.rpow_add hU]
    norm_num
  apply le_of_mul_le_mul_right _ (show 0 < W / 100 by positivity)
  calc
    _ ≤ (10 : ℝ) ^ (10 : ℕ) * U ^ (5 / 8 : ℝ) * (Real.log X) ^ 2 := hbound
    _ = _ := by rw [← hUW]; ring

theorem poor_count_budget {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X) :
    (10 : ℝ) ^ (12 : ℕ) * (scaleU X b) ^ (1 / 4 : ℝ) * (Real.log X) ^ 2 <
      X ^ b / (8 * Real.log X) := by
  have hx := x_gt_one hX
  have hx0 := zero_lt_one.trans hx
  have hL := Real.log_pos hx
  let Q := (scaleU X b) ^ (1 / 4 : ℝ)
  have hQ : 0 < Q := by unfold Q scaleU; positivity
  have hprod : X ^ (1 / 6 : ℝ) * Q = X ^ b := by
    unfold Q scaleU
    rw [← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    congr 1
    norm_num
  apply (lt_div_iff₀ (by positivity : 0 < 8 * Real.log X)).2
  calc
    _ = (8 * (10 : ℝ) ^ (12 : ℕ) * (Real.log X) ^ 3) * Q := by unfold Q; ring
    _ < X ^ (1 / 6 : ℝ) * Q := mul_lt_mul_of_pos_right (poor_log_budget hX) hQ
    _ = _ := hprod

private theorem good_first_count_of_card {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hVar : RestrictedVariance202) (h1 : X ^ b / (4 * Real.log X) ≤ ((primeBand X b).card : ℝ)) :
    X ^ b / (8 * Real.log X) ≤ ((goodChildren X b).card : ℝ) := by
  classical
  have h2 := (poor_first_count_restricted hX hVar).trans_lt (poor_count_budget hX)
  have hsplit : ((goodChildren X b).card : ℝ) + ((poorFirst X).card : ℝ) =
      ((primeBand X b).card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := primeBand X b)
      (fun p => Good (threshold X p))
  have hL := Real.log_pos (x_gt_one hX)
  have hconst : X ^ b / (4 * Real.log X) = 2 * (X ^ b / (8 * Real.log X)) := by
    field_simp [hL.ne']
    ring
  linarith only [h1, h2, hsplit, hconst]

theorem good_first_count {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hS : SchoenfeldTheta) (hVar : PrimeOnlyVariance202) :
    X ^ b / (8 * Real.log X) ≤ ((goodChildren X b).card : ℝ) :=
  good_first_count_of_card hX hVar.restrict (long_prime_count hX hS)

theorem good_first_count_of_restricted_variance {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hVar : RestrictedVariance202) :
    X ^ b / (8 * Real.log X) ≤ ((goodChildren X b).card : ℝ) :=
  good_first_count_of_card hX hVar (long_prime_count_of_restricted_variance hX hVar)

private theorem long_has_rich_child_of_good_count {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hVar : RestrictedVariance202)
    (hCount : X ^ b / (8 * Real.log X) ≤ ((goodChildren X b).card : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Icc (X + X ^ b) (X + 2 * X ^ b) ∧
      Good (threshold X p) ∧ Rich (threshold X p) := by
  have hL := Real.log_pos (x_gt_one hX)
  have hx := zero_lt_one.trans (x_gt_one hX)
  have hfirst : X ^ b / (20000 * Real.log X) ≤ ((goodChildren X b).card : ℝ) :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < 8 * Real.log X)
      (by linarith only [hL])).trans hCount
  obtain ⟨p, hp, hRich⟩ := good_children_include_rich_restricted hX (Or.inr rfl : b = t ∨ b = 8 / 15) hVar hfirst
  have hpdata : p ∈ primeBand X b ∧ Good (threshold X p) := by
    classical
    exact mem_filter.mp hp
  obtain ⟨q, rfl, hq, hl, hh⟩ := (mem_primeBand hx).mp hpdata.1
  exact ⟨q, hq, ⟨hl, hh⟩, by simpa only [Int.cast_natCast] using hpdata.2,
    by simpa only [Int.cast_natCast] using hRich⟩

/-- A first rich threshold at the long exponent from the two
prime-only estimates. -/
theorem long_has_rich_child {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hS : SchoenfeldTheta) (hVar : PrimeOnlyVariance202) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Icc (X + X ^ b) (X + 2 * X ^ b) ∧
      Good (threshold X p) ∧ Rich (threshold X p) :=
  long_has_rich_child_of_good_count hX hVar.restrict (good_first_count hX hS hVar)

theorem long_has_rich_child_of_restricted_variance {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hVar : RestrictedVariance202) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Icc (X + X ^ b) (X + 2 * X ^ b) ∧
      Good (threshold X p) ∧ Rich (threshold X p) :=
  long_has_rich_child_of_good_count hX hVar (good_first_count_of_restricted_variance hX hVar)

theorem long_endpoint_theta_of_variance {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hVar : PrimeOnlyVariance202) :
    X ^ b / 2 < Chebyshev.theta (X + 2 * X ^ b) - Chebyshev.theta (X + X ^ b) :=
  long_endpoint_theta_of_restricted_variance hX hVar.restrict

theorem long_prime_count_of_variance {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hVar : PrimeOnlyVariance202) :
    X ^ b / (4 * Real.log X) ≤ ((primeBand X b).card : ℝ) :=
  long_prime_count_of_restricted_variance hX hVar.restrict

theorem good_first_count_of_variance {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hVar : PrimeOnlyVariance202) :
    X ^ b / (8 * Real.log X) ≤ ((goodChildren X b).card : ℝ) :=
  good_first_count_of_restricted_variance hX hVar.restrict

theorem long_has_rich_child_of_variance {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hVar : PrimeOnlyVariance202) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Icc (X + X ^ b) (X + 2 * X ^ b) ∧
      Good (threshold X p) ∧ Rich (threshold X p) :=
  long_has_rich_child_of_restricted_variance hX hVar.restrict

theorem poor_first_count {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X) (hVar : PrimeOnlyVariance202) :
    ((poorFirst X).card : ℝ) ≤ (10 : ℝ) ^ (12 : ℕ) * (scaleU X b) ^ (1 / 4 : ℝ) * (Real.log X) ^ 2 :=
  poor_first_count_restricted hX hVar.restrict

#print axioms long_endpoint_theta
#print axioms theta_mass_of_variance
#print axioms long_endpoint_theta_of_variance
#print axioms long_prime_count
#print axioms long_prime_count_of_variance
#print axioms long_threshold_separation
#print axioms long_tests_disjoint
#print axioms poor_first_count
#print axioms poor_count_budget
#print axioms good_first_count
#print axioms good_first_count_of_variance
#print axioms long_has_rich_child
#print axioms long_has_rich_child_of_variance

end DeficientEntrance
