module

public import DeficientEntrance
public import DeficientTerminal

@[expose] public section

/-!
The final prime in (DC9), using the exact middle half. Either the
Schoenfeld estimate or the prime-only variance supplies the prime.
The two strict divisor-prefix bounds are inputs.
-/

namespace DeficientFinalPrime

open DeficientEntrance DeficientExceptional WeirdPrefixWindows

noncomputable def lower (S D U : ℝ) : ℝ := (S - (99/100)*U) / D
noncomputable def upper (S D U : ℝ) : ℝ := (S - (97/100)*U) / D
noncomputable def middleLower (S D U : ℝ) : ℝ :=
  lower S D U + (upper S D U - lower S D U) / 4
noncomputable def middleUpper (S D U : ℝ) : ℝ :=
  upper S D U - (upper S D U - lower S D U) / 4

private theorem scale_floor {X : ℝ} (hX : (10 : ℝ)^500 ≤ X) {n : ℕ} (hn : n ≤ 500) :
    (10 : ℝ)^n ≤ X :=
  (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hn).trans hX

private theorem scale_small {X : ℝ} (hX : (10 : ℝ)^500 ≤ X) : (10 : ℝ)^12 ≤ X :=
  scale_floor hX (by decide)

private theorem scale_pos {X : ℝ} (hX : (10 : ℝ)^500 ≤ X) : 0 < X :=
  (by positivity : 0 < (10 : ℝ)^12).trans_le (scale_small hX)

/-- The endpoints are kept in deficit coordinates. The inner width is
strictly greater than half of the uniform lower bound for the full width. -/
theorem geometry {S D U : ℝ} (hS : 0 < S) (hD : 0 < D)
    (hu0 : 5/(10 : ℝ)^15 < U/S) (hu1 : U/S < 1/100) :
    (9901/10000 : ℝ)*(S/D) < lower S D U ∧
    lower S D U < middleLower S D U ∧
    (S/D) / (2*(10 : ℝ)^16) < middleUpper S D U - middleLower S D U ∧
    middleUpper S D U < upper S D U ∧ upper S D U < S/D := by
  have hUlo := (lt_div_iff₀ hS).mp hu0
  have hUhi := (div_lt_iff₀ hS).mp hu1
  have hU : 0 < U := (by positivity : 0 < (5/(10 : ℝ)^15)*S).trans hUlo
  have hSpan : lower S D U < upper S D U := by
    unfold lower upper
    exact div_lt_div_of_pos_right (by linarith only [hU]) hD
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right (by linarith only [hUhi]) hD
  · unfold middleLower
    linarith only [hSpan]
  · have heq : middleUpper S D U - middleLower S D U = (U/100)/D := by
      unfold middleUpper middleLower lower upper
      ring
    rw [heq]
    calc
      _ = ((5/(10 : ℝ)^15)*S/100)/D := by ring
      _ < _ := div_lt_div_of_pos_right (by linarith only [hUlo]) hD
  · unfold middleUpper
    linarith only [hSpan]
  · exact div_lt_div_of_pos_right (by linarith only [hU]) hD

/-- Twice the common endpoint error allowance fits inside the middle
half at every permitted threshold. -/
theorem endpoint_budget {X : ℝ} (hX : (10 : ℝ)^500 ≤ X) :
    2 * Real.sqrt X * (Real.log X)^2 < X / (2*(10 : ℝ)^16) := by
  have hx := scale_pos hX
  have hx1 : 1 ≤ X := (by norm_num : (1 : ℝ) ≤ 10^12).trans (scale_small hX)
  have hlog0 := Real.log_nonneg hx1
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1/8 : ℝ))
  rw [Real.log_rpow hx] at hlog
  have hlog8 : Real.log X ≤ 8 * X ^ (1/8 : ℝ) := by linarith only [hlog]
  have hlog2 : (Real.log X)^2 ≤ 64 * X ^ (1/4 : ℝ) := calc
    _ ≤ (8 * X ^ (1/8 : ℝ))^2 := pow_le_pow_left₀ hlog0 hlog8 2
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast (X ^ (1/8 : ℝ)) 2, ← Real.rpow_mul hx.le]
      norm_num
  have hroot : (10 : ℝ)^20 ≤ X ^ (1/4 : ℝ) := calc
    _ = (((10 : ℝ)^20)^4) ^ (1/4 : ℝ) := by
      rw [← Real.rpow_natCast ((10 : ℝ)^20) 4, ← Real.rpow_mul (by positivity),
        show ((4 : ℕ) : ℝ) * (1/4) = 1 by norm_num, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (by positivity)
      (by rw [← pow_mul]; exact scale_floor hX (by decide)) (by norm_num)
  calc
    _ ≤ (2 * Real.sqrt X) * (64 * X ^ (1/4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog2 (by positivity)
    _ = 128 * X ^ (3/4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, show (3/4 : ℝ) = 1/2+1/4 by norm_num, Real.rpow_add hx]
      ring
    _ < (10 : ℝ)^20 / (2*(10 : ℝ)^16) * X ^ (3/4 : ℝ) :=
      mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ ≤ X ^ (1/4 : ℝ) / (2*(10 : ℝ)^16) * X ^ (3/4 : ℝ) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hroot (by positivity)) (by positivity)
    _ = _ := by
      rw [div_mul_eq_mul_div, ← Real.rpow_add hx,
        show (1/4 : ℝ)+3/4=1 by norm_num, Real.rpow_one]

private theorem endpoint_error {X y : ℝ} (hS : SchoenfeldTheta)
    (hy : 599 ≤ y) (hyX : y ≤ X) :
    |Chebyshev.theta y-y| ≤ Real.sqrt X * (Real.log X)^2 := by
  have hy0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith only [hy])
  have hylog := Real.log_le_log (by linarith only [hy] : 0 < y) hyX
  have hnum := mul_le_mul (Real.sqrt_le_sqrt hyX) (pow_le_pow_left₀ hy0 hylog 2)
    (by positivity) (Real.sqrt_nonneg X)
  have hpi : (1 : ℝ) ≤ 8 * Real.pi := by linarith only [Real.pi_gt_three]
  calc
    _ ≤ Real.sqrt y * (Real.log y)^2 / (8 * Real.pi) := hS y hy
    _ ≤ Real.sqrt X * (Real.log X)^2 / (8 * Real.pi) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ _ := (div_le_iff₀ (by positivity : 0 < 8 * Real.pi)).mpr
      (le_mul_of_one_le_right (by positivity) hpi)

theorem theta_positive_middle {S D U : ℝ} (hD : 0 < D)
    (hX : (10 : ℝ)^500 ≤ S/D) (hTheta : SchoenfeldTheta)
    (hu0 : 5/(10 : ℝ)^15 < U/S) (hu1 : U/S < 1/100) :
    0 < Chebyshev.theta (middleUpper S D U) - Chebyshev.theta (middleLower S D U) := by
  have hSZ := (lt_div_iff₀ hD).mp (scale_pos hX)
  rw [zero_mul] at hSZ
  obtain ⟨hnear, hleft, hwidth, hright, hfar⟩ := geometry hSZ hD hu0 hu1
  have hXL := scale_small hX
  have hA : 599 ≤ middleLower S D U := by linarith only [hXL, hnear, hleft]
  have hMid : middleLower S D U ≤ middleUpper S D U := by
    have hPos : 0 < (S/D) / (2*(10 : ℝ)^16) := by positivity
    linarith only [hwidth, hPos]
  have h1 := endpoint_error hTheta hA (hMid.trans (hright.trans hfar).le)
  have h2 := endpoint_error hTheta (hA.trans hMid) (hright.trans hfar).le
  linarith only [(abs_le.mp h1).2, (abs_le.mp h2).1, endpoint_budget hX, hwidth]

theorem prime_in_middle {S D U : ℝ} (hD : 0 < D)
    (hX : (10 : ℝ)^500 ≤ S/D) (hTheta : SchoenfeldTheta)
    (hu0 : 5/(10 : ℝ)^15 < U/S) (hu1 : U/S < 1/100) :
    ∃ q : ℕ, q.Prime ∧ (q : ℝ) ∈ Set.Icc (middleLower S D U) (middleUpper S D U) := by
  by_contra hn
  have hSZ := (lt_div_iff₀ hD).mp (scale_pos hX)
  rw [zero_mul] at hSZ
  obtain ⟨hnear, hleft, hwidth, _, _⟩ := geometry hSZ hD hu0 hu1
  have hA : 0 ≤ middleLower S D U := by linarith only [scale_pos hX, hnear, hleft]
  have hMid : middleLower S D U ≤ middleUpper S D U := by
    have hPos : 0 < (S/D) / (2*(10 : ℝ)^16) := by positivity
    linarith only [hwidth, hPos]
  have hz := theta_sub_zero_of_prime_free hA hMid le_rfl le_rfl
    (fun p hp hmem => hn ⟨p, hp, hmem⟩)
  exact (theta_positive_middle hD hX hTheta hu0 hu1).ne' hz

/-- The prime-only variance supplies a prime in the same middle half.
Cap the tested width so that the mean-square estimate applies. -/
theorem prime_in_middle_of_restricted_variance {S D U : ℝ} (hD : 0 < D)
    (hX : (10 : ℝ)^500 ≤ S/D) (hVar : RestrictedVariance202)
    (hu0 : 5/(10 : ℝ)^15 < U/S) (hu1 : U/S < 1/100) :
    ∃ q : ℕ, q.Prime ∧ (q : ℝ) ∈ Set.Icc (middleLower S D U) (middleUpper S D U) := by
  let X := S / D
  let A := middleLower S D U
  let H := min (middleUpper S D U - A) (X / (10 : ℝ)^14)
  let B := A + H
  have hX' : (10 : ℝ)^500 ≤ X := hX
  have hx : 0 < X := scale_pos hX'
  have hS := (lt_div_iff₀ hD).mp hx
  rw [zero_mul] at hS
  obtain ⟨hnear, hleft, hwidth, hright, hfar⟩ := geometry hS hD hu0 hu1
  have hXA : (9901/10000 : ℝ)*X < A := hnear.trans hleft
  have hHlo : X / (2*(10 : ℝ)^16) < H := by
    exact lt_min hwidth (by linarith only [hx])
  have hHhi : H ≤ X / (10 : ℝ)^14 := min_le_right _ _
  have hH : 0 < H := (by positivity : 0 < X / (2*(10 : ℝ)^16)).trans hHlo
  have hBA : B - A = H := by unfold B; ring
  have hAB : A < B := sub_pos.mp (hBA ▸ hH)
  have hMid : B ≤ middleUpper S D U := by
    have h := min_le_left (middleUpper S D U - A) (X / (10 : ℝ)^14)
    exact le_sub_iff_add_le'.mp h
  have hBX : B < X := hMid.trans_lt (hright.trans hfar)
  have hXB : (9901/10000 : ℝ)*X < B := hXA.trans hAB
  have hA1 : 1 ≤ A := by linarith only [hXA, scale_small hX']
  have hX20 : (10 : ℝ)^20 ≤ X := scale_floor hX' (by decide)
  have hB13 : (10 : ℝ)^13 ≤ B := by linarith only [hXB, hX20]
  have hB0 : 0 < B := (zero_lt_one.trans_le hA1).trans hAB
  have hB1 : 1 ≤ B := hA1.trans hAB.le
  have hNear : 5 * B / 6 ≤ A := by linarith only [hx, hBX, hXA]
  have hShort : 3 * (B - A) / (4 * B) ≤ 1 / (10 : ℝ)^13 := by
    rw [hBA, div_le_div_iff₀ (by positivity : 0 < 4 * B) (by positivity : (0 : ℝ) < 10 ^ 13)]
    linarith only [hx, hHhi, hXB]
  have hLog : Real.log B ≤ Real.log X := Real.log_le_log hB0 hBX.le
  have hRootPos := Real.sqrt_pos.mpr hx
  have hLogBudget : (Real.log X)^2 < Real.sqrt X / (4*(10 : ℝ)^16) := by
    apply (lt_div_iff₀ (by positivity : 0 < 4*(10 : ℝ)^16)).mpr
    apply lt_of_mul_lt_mul_right _ hRootPos.le
    nlinarith only [endpoint_budget hX', Real.sq_sqrt hx.le]
  have hRoot : 38784*(10 : ℝ)^16 ≤ Real.sqrt X := calc
    _ = Real.sqrt ((38784*(10 : ℝ)^16)^2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ _ := Real.sqrt_le_sqrt
      ((by norm_num : (38784*(10 : ℝ)^16)^2 ≤ 10^50).trans (scale_floor hX' (by decide)))
  have hWide : 38784 * B * (Real.log B)^2 < (B - A)^2 := calc
    _ ≤ 38784 * X * (Real.log X)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hBX.le (by norm_num))
        (pow_le_pow_left₀ (Real.log_nonneg hB1) hLog 2) (by positivity) (by positivity)
    _ < 38784 * X * (Real.sqrt X / (4*(10 : ℝ)^16)) :=
      mul_lt_mul_of_pos_left hLogBudget (by positivity)
    _ = (38784*(10 : ℝ)^16) * (Real.sqrt X * X) / ((2*(10 : ℝ)^16)^2) := by ring
    _ ≤ Real.sqrt X * (Real.sqrt X * X) / ((2*(10 : ℝ)^16)^2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hRoot (by positivity)) (by positivity)
    _ = (X / (2*(10 : ℝ)^16))^2 := by
      rw [← mul_assoc, ← pow_two, Real.sq_sqrt hx.le, div_pow, pow_two]
      rw [pow_two X]
    _ < _ := by
      rw [hBA, pow_two, pow_two]
      exact (mul_lt_mul_of_pos_left hHlo (by positivity)).trans (mul_lt_mul_of_pos_right hHlo hH)
  have hFour : (4 : ℝ) ≤ H := by linarith only [hHlo, hX20]
  have hδ : 0 < 3 * (B - A) / (4 * B) := by rw [hBA]; positivity
  have hδB : (3 * (B - A) / (4 * B)) * B = 3 * H / 4 := by
    rw [hBA]
    field_simp [hB0.ne']
  have hmass : 3 ≤ (3 * (B - A) / (4 * B)) * B := by rw [hδB]; linarith only [hFour]
  have hm := theta_mass_of_variance_at (hVar B _ hB13 hδ hShort hmass) hA1 hAB hNear hWide
  by_contra hn
  have hz := theta_sub_zero_of_prime_free (zero_le_one.trans hA1) hAB.le le_rfl le_rfl
    (fun q hq hmem => hn ⟨q, hq, hmem.1, hmem.2.trans hMid⟩)
  linarith only [hm, hz, hBA, hH]

/-- The arithmetic supplied by (DC9), including the exact natural excess. -/
structure ExcessData (m D U V p q : ℕ) : Prop where
  prime : q.Prime
  middle : (q : ℝ) ∈ Set.Icc (middleLower (sigma m) D U) (middleUpper (sigma m) D U)
  above_old : p < q
  above_two_power : 16383 < q
  exact_excess : (sigma m-D*q) + D*q = sigma m
  excess_lower : 97*U < 100*(sigma m-D*q)
  excess_upper : 100*(sigma m-D*q) < 99*U
  excess_below_scaled_cut : sigma m-D*q < q*V
  scaled_cut_cap : 1000*(q*V) < 1004*U

private theorem final_prime_of_middle {m D U V B p : ℕ} (hD : 0 < D) (hp : p.Prime) (hB : 2 ≤ B)
    (hX : (10 : ℝ)^500 ≤ (sigma m : ℝ)/D)
    (hU : U = B*p*V) (hu0 : 5/(10 : ℝ)^15 < (U : ℝ)/sigma m)
    (hu1 : (U : ℝ)/sigma m < 1/100)
    (htune : (1 : ℝ) ≤ ((sigma m : ℝ)/D)/((B : ℝ)*p) ∧
      ((sigma m : ℝ)/D)/((B : ℝ)*p) < 251/250)
    (hprime : ∃ q : ℕ, q.Prime ∧
      (q : ℝ) ∈ Set.Icc (middleLower (sigma m) D U) (middleUpper (sigma m) D U)) :
    ∃ q : ℕ, ExcessData m D U V p q := by
  let S : ℝ := sigma m
  let X : ℝ := S/D
  have hp0 : 0 < p := hp.pos
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hS0 : 0 < S := by
    have h := (lt_div_iff₀ hDR).mp (scale_pos hX)
    simpa only [zero_mul] using h
  have hBp0 : (0 : ℝ) < (B : ℝ)*p := mul_pos
    (by exact_mod_cast (show 0 < B by omega)) (by exact_mod_cast hp0)
  have hU0 : (0 : ℝ) < U := (by positivity : 0 < (5/(10 : ℝ)^15)*S).trans
    ((lt_div_iff₀ hS0).mp hu0)
  have hUe : (U : ℝ) = (B : ℝ)*p*V := by exact_mod_cast hU
  have hV0 : (0 : ℝ) < V := by
    by_contra! h
    have hz : (V : ℝ) = 0 := le_antisymm h (by positivity)
    rw [hz, mul_zero] at hUe
    linarith only [hUe, hU0]
  have hBX : (B : ℝ)*p ≤ X := by
    simpa only [one_mul] using (le_div_iff₀ hBp0).mp htune.1
  have hXB : X < (251/250 : ℝ)*((B : ℝ)*p) := (div_lt_iff₀ hBp0).mp htune.2
  obtain ⟨q, hq, hmid⟩ := hprime
  obtain ⟨hnear, hleft, _, hright, hfar⟩ := geometry hS0 hDR hu0 hu1
  have hqL : lower S D U < (q : ℝ) := hleft.trans_le hmid.1
  have hqU : (q : ℝ) < upper S D U := hmid.2.trans_lt hright
  have hqNear : (9901/10000 : ℝ)*X < (q : ℝ) := hnear.trans hqL
  have hqFar : (q : ℝ) < X := hqU.trans hfar
  have hqP : p < q := by
    have hBR : (2 : ℝ) ≤ B := by exact_mod_cast hB
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
    have hTwo := mul_le_mul_of_nonneg_right hBR hpR.le
    have hcoeff := mul_lt_mul_of_pos_right (by norm_num : (1 : ℝ) < (9901/10000)*2) hpR
    have hscale := mul_le_mul_of_nonneg_left (hTwo.trans hBX) (by norm_num : (0 : ℝ) ≤ 9901/10000)
    have hlt : (p : ℝ) < q := by linarith only [hcoeff, hscale, hqNear]
    exact_mod_cast hlt
  have hqBig : 16383 < q := by
    have hXL : (10 : ℝ)^12 ≤ X := scale_small hX
    have hlt : (16383 : ℝ) < q := by linarith only [hqNear, hXL]
    exact_mod_cast hlt
  have hEy : (97/100 : ℝ)*U < S - (D : ℝ)*q := by
    have h := (lt_div_iff₀ hDR).mp hqU
    linarith only [h, mul_comm (q : ℝ) (D : ℝ)]
  have hEz : S - (D : ℝ)*q < (99/100 : ℝ)*U := by
    have h := (div_lt_iff₀ hDR).mp hqL
    linarith only [h, mul_comm (q : ℝ) (D : ℝ)]
  have hDq : D*q ≤ sigma m := by
    have hsl : (0 : ℝ) < (97/100 : ℝ)*U := by positivity
    have hlt : (D : ℝ)*q ≤ (sigma m : ℝ) := by
      change (D : ℝ)*q ≤ S
      linarith only [hEy, hsl]
    exact_mod_cast hlt
  let E := sigma m - D*q
  have hEq : E+D*q=sigma m := Nat.sub_add_cancel hDq
  have hEqR : (E : ℝ)+(D : ℝ)*q=S := by
    change (E : ℝ)+(D : ℝ)*q=(sigma m : ℝ)
    exact_mod_cast hEq
  have hCutLo : (99/100 : ℝ)*U < (q : ℝ)*V := by
    have hx : (99/100 : ℝ)*((B : ℝ)*p) ≤ (9901/10000)*X := calc
      _ ≤ (99/100)*X := mul_le_mul_of_nonneg_left hBX (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (scale_pos hX).le
    have hv := mul_lt_mul_of_pos_right (hx.trans_lt hqNear) hV0
    rw [mul_assoc, ← hUe] at hv
    exact hv
  have hCutHi : (q : ℝ)*V < (251/250 : ℝ)*U := by
    have hv := mul_lt_mul_of_pos_right (hqFar.trans hXB) hV0
    rw [mul_assoc, ← hUe] at hv
    exact hv
  refine ⟨q, hq, hmid, hqP, hqBig, hEq, ?_, ?_, ?_, ?_⟩
  · have hlt : (97 : ℝ)*U < 100*(E : ℝ) := by linarith only [hEy, hEqR]
    exact_mod_cast hlt
  · have hlt : (100 : ℝ)*E < 99*(U : ℝ) := by linarith only [hEz, hEqR]
    exact_mod_cast hlt
  · have hlt : (E : ℝ) < (q : ℝ)*V := by linarith only [hCutLo, hEz, hEqR]
    exact_mod_cast hlt
  · have hlt : (1000 : ℝ)*((q : ℝ)*V) < 1004*(U : ℝ) := by linarith only [hCutHi]
    exact_mod_cast hlt

theorem final_prime {m D U V B p : ℕ} (hD : 0 < D) (hp : p.Prime) (hB : 2 ≤ B)
    (hX : (10 : ℝ)^500 ≤ (sigma m : ℝ)/D) (hTheta : SchoenfeldTheta)
    (hU : U = B*p*V) (hu0 : 5/(10 : ℝ)^15 < (U : ℝ)/sigma m)
    (hu1 : (U : ℝ)/sigma m < 1/100)
    (htune : (1 : ℝ) ≤ ((sigma m : ℝ)/D)/((B : ℝ)*p) ∧
      ((sigma m : ℝ)/D)/((B : ℝ)*p) < 251/250) :
    ∃ q : ℕ, ExcessData m D U V p q :=
  final_prime_of_middle hD hp hB hX hU hu0 hu1 htune
    (prime_in_middle (by exact_mod_cast hD) hX hTheta hu0 hu1)

theorem final_prime_of_restricted_variance {m D U V B p : ℕ} (hD : 0 < D) (hp : p.Prime) (hB : 2 ≤ B)
    (hX : (10 : ℝ)^500 ≤ (sigma m : ℝ)/D) (hVar : RestrictedVariance202)
    (hU : U = B*p*V) (hu0 : 5/(10 : ℝ)^15 < (U : ℝ)/sigma m)
    (hu1 : (U : ℝ)/sigma m < 1/100)
    (htune : (1 : ℝ) ≤ ((sigma m : ℝ)/D)/((B : ℝ)*p) ∧
      ((sigma m : ℝ)/D)/((B : ℝ)*p) < 251/250) :
    ∃ q : ℕ, ExcessData m D U V p q :=
  final_prime_of_middle hD hp hB hX hU hu0 hu1 htune
    (prime_in_middle_of_restricted_variance (by exact_mod_cast hD) hX hVar hu0 hu1)

private theorem primitiveWeird_of_excess_data {m D U V p q : ℕ}
    (hm : 0 < m) (hD : 0 < D) (hdef : sigma m+D = 2*m)
    (hcut : U ≤ m) (hprefixU : 50*divisorPrefix m U < 23*U)
    (hprefixV : 50*divisorPrefix m V < 23*V)
    (htwo : m.factorization 2 = 13)
    (hold : ∀ r : ℕ, r.Prime → r ∣ m → r ≠ 2 → m.factorization r = 1 ∧ r ≤ p)
    (hq : ExcessData m D U V p q) :
    ¬q ∣ m ∧ Erdos470.PrimitiveWeird (m*q) := by
  have hfresh : ¬q ∣ m := by
    intro hd
    exact (not_le_of_gt hq.above_old) (hold q hq.prime hd (by have := hq.above_two_power; omega)).2
  have hE : sigma m-D*q < 2*m := by
    have hh := hq.excess_upper
    omega
  have hold' (r : ℕ) (hr : r.Prime) (hd : r ∣ m) (hn : r ≠ 2) :
      m.factorization r = 1 ∧ r < q := by
    obtain ⟨hf, hle⟩ := hold r hr hd hn
    exact ⟨hf, hle.trans_lt hq.above_old⟩
  have hdel := DeficientTerminal.deletionTests_of_exponent_profile hE
    (by have := hq.above_two_power; omega) htwo hold'
  exact ⟨hfresh, DeficientTerminal.primitiveWeird_of_two_prefixes hm hq.prime hfresh
    hD hdef hq.exact_excess hprefixU hprefixV hq.excess_lower hq.excess_upper
    hq.excess_below_scaled_cut hq.scaled_cut_cap hdel⟩

theorem primitiveWeird_of_final_prime {m D U V B p : ℕ}
    (hm : 0 < m) (hD : 0 < D) (hdef : sigma m+D = 2*m) (hp : p.Prime) (hB : 2 ≤ B)
    (hX : (10 : ℝ)^500 ≤ (sigma m : ℝ)/D) (hTheta : SchoenfeldTheta)
    (hU : U = B*p*V) (hu0 : 5/(10 : ℝ)^15 < (U : ℝ)/sigma m)
    (hu1 : (U : ℝ)/sigma m < 1/100)
    (htune : (1 : ℝ) ≤ ((sigma m : ℝ)/D)/((B : ℝ)*p) ∧
      ((sigma m : ℝ)/D)/((B : ℝ)*p) < 251/250)
    (hcut : U ≤ m) (hprefixU : 50*divisorPrefix m U < 23*U)
    (hprefixV : 50*divisorPrefix m V < 23*V)
    (htwo : m.factorization 2 = 13)
    (hold : ∀ r : ℕ, r.Prime → r ∣ m → r ≠ 2 → m.factorization r = 1 ∧ r ≤ p) :
    ∃ q : ℕ, ExcessData m D U V p q ∧ ¬q ∣ m ∧ Erdos470.PrimitiveWeird (m*q) := by
  obtain ⟨q, hq⟩ := final_prime hD hp hB hX hTheta hU hu0 hu1 htune
  exact ⟨q, hq, primitiveWeird_of_excess_data hm hD hdef hcut hprefixU hprefixV htwo hold hq⟩

theorem primitiveWeird_of_final_prime_of_restricted_variance {m D U V B p : ℕ}
    (hm : 0 < m) (hD : 0 < D) (hdef : sigma m+D = 2*m) (hp : p.Prime) (hB : 2 ≤ B)
    (hX : (10 : ℝ)^500 ≤ (sigma m : ℝ)/D) (hVar : RestrictedVariance202)
    (hU : U = B*p*V) (hu0 : 5/(10 : ℝ)^15 < (U : ℝ)/sigma m)
    (hu1 : (U : ℝ)/sigma m < 1/100)
    (htune : (1 : ℝ) ≤ ((sigma m : ℝ)/D)/((B : ℝ)*p) ∧
      ((sigma m : ℝ)/D)/((B : ℝ)*p) < 251/250)
    (hcut : U ≤ m) (hprefixU : 50*divisorPrefix m U < 23*U)
    (hprefixV : 50*divisorPrefix m V < 23*V)
    (htwo : m.factorization 2 = 13)
    (hold : ∀ r : ℕ, r.Prime → r ∣ m → r ≠ 2 → m.factorization r = 1 ∧ r ≤ p) :
    ∃ q : ℕ, ExcessData m D U V p q ∧ ¬q ∣ m ∧ Erdos470.PrimitiveWeird (m*q) := by
  obtain ⟨q, hq⟩ := final_prime_of_restricted_variance hD hp hB hX hVar hU hu0 hu1 htune
  exact ⟨q, hq, primitiveWeird_of_excess_data hm hD hdef hcut hprefixU hprefixV htwo hold hq⟩

theorem prime_in_middle_of_variance {S D U : ℝ} (hD : 0 < D)
    (hX : (10 : ℝ)^500 ≤ S/D) (hVar : PrimeOnlyVariance202)
    (hu0 : 5/(10 : ℝ)^15 < U/S) (hu1 : U/S < 1/100) :
    ∃ q : ℕ, q.Prime ∧ (q : ℝ) ∈ Set.Icc (middleLower S D U) (middleUpper S D U) :=
  prime_in_middle_of_restricted_variance hD hX hVar.restrict hu0 hu1

theorem final_prime_of_variance {m D U V B p : ℕ} (hD : 0 < D) (hp : p.Prime) (hB : 2 ≤ B)
    (hX : (10 : ℝ)^500 ≤ (sigma m : ℝ)/D) (hVar : PrimeOnlyVariance202)
    (hU : U = B*p*V) (hu0 : 5/(10 : ℝ)^15 < (U : ℝ)/sigma m)
    (hu1 : (U : ℝ)/sigma m < 1/100)
    (htune : (1 : ℝ) ≤ ((sigma m : ℝ)/D)/((B : ℝ)*p) ∧
      ((sigma m : ℝ)/D)/((B : ℝ)*p) < 251/250) :
    ∃ q : ℕ, ExcessData m D U V p q :=
  final_prime_of_restricted_variance hD hp hB hX hVar.restrict hU hu0 hu1 htune

theorem primitiveWeird_of_final_prime_of_variance {m D U V B p : ℕ}
    (hm : 0 < m) (hD : 0 < D) (hdef : sigma m+D = 2*m) (hp : p.Prime) (hB : 2 ≤ B)
    (hX : (10 : ℝ)^500 ≤ (sigma m : ℝ)/D) (hVar : PrimeOnlyVariance202)
    (hU : U = B*p*V) (hu0 : 5/(10 : ℝ)^15 < (U : ℝ)/sigma m)
    (hu1 : (U : ℝ)/sigma m < 1/100)
    (htune : (1 : ℝ) ≤ ((sigma m : ℝ)/D)/((B : ℝ)*p) ∧
      ((sigma m : ℝ)/D)/((B : ℝ)*p) < 251/250)
    (hcut : U ≤ m) (hprefixU : 50*divisorPrefix m U < 23*U)
    (hprefixV : 50*divisorPrefix m V < 23*V)
    (htwo : m.factorization 2 = 13)
    (hold : ∀ r : ℕ, r.Prime → r ∣ m → r ≠ 2 → m.factorization r = 1 ∧ r ≤ p) :
    ∃ q : ℕ, ExcessData m D U V p q ∧ ¬q ∣ m ∧ Erdos470.PrimitiveWeird (m*q) :=
  primitiveWeird_of_final_prime_of_restricted_variance hm hD hdef hp hB hX hVar.restrict hU hu0 hu1 htune
    hcut hprefixU hprefixV htwo hold

#print axioms geometry
#print axioms endpoint_budget
#print axioms theta_positive_middle
#print axioms prime_in_middle
#print axioms prime_in_middle_of_variance
#print axioms final_prime
#print axioms final_prime_of_variance
#print axioms primitiveWeird_of_final_prime
#print axioms primitiveWeird_of_final_prime_of_variance

end DeficientFinalPrime
