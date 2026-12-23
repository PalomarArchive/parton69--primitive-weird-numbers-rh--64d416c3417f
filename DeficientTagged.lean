module

public import DeficientEntrance

@[expose] public section

/-!
# Tagged two-generation prime supply (DC7)–(DC8)

The tag is attached to each genuine ordered pair of prime labels. The
chain that supplies the two tag-ratio bounds is a separate input.
-/

namespace DeficientTagged

open Finset MeasureTheory DeficientOverlap DeficientCollision DeficientMeasure
open DeficientExceptional DeficientContinuation

noncomputable def secondPrimes (X : ℝ) (p : ℤ) : Finset ℤ :=
  primeBand (threshold X p) t

noncomputable def secondThreshold (X : ℝ) (p v : ℤ) : ℝ :=
  threshold (threshold X p) v

noncomputable def taggedStart (Z B : ℝ) : ℝ := Z + (998 / 1000) * (Z / B)

private theorem base_le {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X) {n : ℕ} (hn : n ≤ 500) :
    (10 : ℝ) ^ n ≤ X :=
  (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hn).trans hX

private theorem x_gt_one {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X) : 1 < X :=
  (by norm_num : (1 : ℝ) < 10 ^ 12).trans_le (base_le hX (by decide : (12 : ℕ) ≤ 500))

private theorem first_location {X b : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    {p : ℤ} (hp : p ∈ goodChildren X b) :
    X + X ^ b ≤ (p : ℝ) ∧ (p : ℝ) ≤ X + 2 * X ^ b := by
  classical
  exact primeBand_location (zero_lt_one.trans (x_gt_one hX)) (mem_filter.mp hp).1

private theorem second_location {X b : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X) (hb : b = t ∨ b = 8 / 15)
    {p v : ℤ} (hp : p ∈ goodChildren X b) (hv : v ∈ secondPrimes X p) :
    threshold X p + threshold X p ^ t ≤ (v : ℝ) ∧
      (v : ℝ) ≤ threshold X p + 2 * threshold X p ^ t := by
  have hl := first_location hX hp
  have hX12 := base_le hX (by decide : (12 : ℕ) ≤ 500)
  have hU : 0 < scaleU X b := by
    have hx := zero_lt_one.trans (x_gt_one hX)
    unfold scaleU
    positivity
  exact primeBand_location ((by positivity : 0 < scaleU X b / 2).trans_le
    (threshold_range hX12 hb hl.1 hl.2).1) hv

theorem tagged_center_range {X b : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X) (hb : b = t ∨ b = 8 / 15)
    {p v : ℤ} (hp : p ∈ goodChildren X b) (hv : v ∈ secondPrimes X p) :
    secondThreshold X p v ∈ Set.Icc (scaleV X b / 8) (2 * scaleV X b) := by
  obtain ⟨hl, hh⟩ := first_location hX hp
  obtain ⟨vl, vh⟩ := second_location hX hb hp hv
  exact second_threshold_range hX hb hl hh vl vh

/-- Every genuine second prime over the good first labels contributes. -/
theorem lower_all_second_count {X b : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hb : b = t ∨ b = 8 / 15)
    (hfirst : X ^ b / (20000 * Real.log X) ≤ ((goodChildren X b).card : ℝ)) :
    lowerCount X b ≤ (((goodChildren X b).sigma (secondPrimes X)).card : ℝ) := by
  classical
  let P := goodChildren X b
  let W := testScale (scaleU X b)
  let L := Real.log X
  have hx := x_gt_one hX
  have hx0 := zero_lt_one.trans hx
  have hL : 0 < L := Real.log_pos hx
  have hW : 0 < W := by unfold W testScale scaleU; positivity
  have hrow (p : ℤ) (hp : p ∈ P) : W / (80000 * L) ≤ ((secondPrimes X p).card : ℝ) := by
    obtain ⟨hp0, hgood⟩ := mem_filter.mp hp
    obtain ⟨hl, hu⟩ := primeBand_location hx0 hp0
    have hhalf := half_count_lower hX hb hl hu
    let Y := threshold X p
    have hg : testScale Y / (10000 * Real.log Y) ≤ ((secondPrimes X p).card : ℝ) := hgood
    have hnon : 0 ≤ testScale Y / (20000 * Real.log Y) :=
      (by positivity : 0 ≤ W / (80000 * L)).trans hhalf
    have heq : testScale Y / (10000 * Real.log Y) =
        2 * (testScale Y / (20000 * Real.log Y)) := by
      by_cases hz : Real.log Y = 0
      · simp [hz]
      · field_simp [hz]
        ring
    have hstep : testScale Y / (20000 * Real.log Y) ≤ ((secondPrimes X p).card : ℝ) := by
      linarith only [hnon, hg, heq]
    exact hhalf.trans hstep
  rw [card_sigma, Nat.cast_sum]
  calc
    _ ≤ (X ^ b / (20000 * L)) * (W / (80000 * L)) := by
      change (1 / (10 : ℝ) ^ (10 : ℕ)) * X ^ b * W / L ^ 2 ≤
        (X ^ b / (20000 * L)) * (W / (80000 * L))
      field_simp [hL.ne']
      nlinarith only [mul_nonneg (show 0 ≤ X ^ b by positivity) hW.le]
    _ ≤ (P.card : ℝ) * (W / (80000 * L)) := mul_le_mul_of_nonneg_right hfirst (by positivity)
    _ = ∑ _p ∈ P, W / (80000 * L) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum hrow

private theorem U_large {X b : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X) (hb : b = t ∨ b = 8 / 15) :
    (10 : ℝ) ^ 500 ≤ scaleU X b := by
  have h := Real.rpow_le_rpow_of_exponent_le (x_gt_one hX).le
    (show (1 : ℝ) ≤ 2 - b by rcases hb with rfl | rfl <;> norm_num)
  exact hX.trans (by simpa only [Real.rpow_one, scaleU] using h)

private theorem fortieth_root {U : ℝ} (hU : (10 : ℝ) ^ 500 ≤ U) :
    (1000 : ℝ) ≤ U ^ (1 / 40 : ℝ) := calc
  _ = ((1000 : ℝ) ^ (40 : ℕ)) ^ (1 / 40 : ℝ) := by
    rw [← Real.rpow_natCast (1000 : ℝ) 40,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1000),
      show ((40 : ℕ) : ℝ) * (1 / 40) = 1 by norm_num, Real.rpow_one]
  _ ≤ _ := Real.rpow_le_rpow (by positivity)
    (by rw [show (1000 : ℝ) = 10 ^ (3 : ℕ) by norm_num, ← pow_mul]; exact base_le hU (by decide))
    (by norm_num)

/-- A tagged test lies within one common (U)-length displacement of
its own threshold. The tag is local to this interval. -/
theorem tagged_test_displacement {X b Z B y : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hb : b = t ∨ b = 8 / 15) (hB : 0 < B)
    (hZ : Z ∈ Set.Icc (scaleV X b / 8) (2 * scaleV X b))
    (hupper : Z / B ≤ Z ^ (3 / 5 : ℝ))
    (hy : y ∈ testInterval X b (taggedStart Z B)) :
    Z ≤ y ∧ y ≤ Z + scaleU X b := by
  let U := scaleU X b
  let V := scaleV X b
  have hUbig := U_large hX hb
  have hU1 : 1 < U := x_gt_one hUbig
  have hU : 0 < U := zero_lt_one.trans hU1
  have hV : 0 < V := by unfold V scaleV; positivity
  have hZ0 : 0 < Z := (by positivity : 0 < V / 8).trans_le hZ.1
  have hgap : 0 < Z / B := div_pos hZ0 hB
  have hVpow : V ^ (3 / 5 : ℝ) = U ^ (39 / 40 : ℝ) := by
    change (U ^ a) ^ (3 / 5 : ℝ) = _
    rw [← Real.rpow_mul hU.le]
    congr 1
    norm_num
  have hZpow : Z / B ≤ 2 * U ^ (39 / 40 : ℝ) := calc
    _ ≤ Z ^ (3 / 5 : ℝ) := hupper
    _ ≤ (2 * V) ^ (3 / 5 : ℝ) := Real.rpow_le_rpow hZ0.le hZ.2 (by norm_num)
    _ = (2 : ℝ) ^ (3 / 5 : ℝ) * V ^ (3 / 5 : ℝ) := Real.mul_rpow (by norm_num) hV.le
    _ ≤ 2 * V ^ (3 / 5 : ℝ) := mul_le_mul_of_nonneg_right
      (by
        have h := Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3 / 5 : ℝ) ≤ 1)
        simpa only [Real.rpow_one] using h) (by positivity)
    _ = _ := by rw [hVpow]
  have hW : testScale V ≤ U ^ (39 / 40 : ℝ) := by
    change (U ^ a) ^ t ≤ _
    rw [← Real.rpow_mul hU.le]
    exact Real.rpow_le_rpow_of_exponent_le hU1.le (by norm_num)
  have hcap : 3 * U ^ (39 / 40 : ℝ) ≤ U := calc
    _ ≤ U ^ (1 / 40 : ℝ) * U ^ (39 / 40 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [fortieth_root hUbig]) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hU, show (1 / 40 : ℝ) + 39 / 40 = 1 by norm_num, Real.rpow_one]
  have hsmall : 0 < U ^ (39 / 40 : ℝ) := by positivity
  have hylo : Z + (998 / 1000) * (Z / B) ≤ y := hy.1
  have hyhi : y ≤ Z + (998 / 1000) * (Z / B) + testScale V / 100 := hy.2
  exact ⟨by linarith only [hylo, hgap], by linarith only [hyhi, hZpow, hW, hcap, hsmall]⟩

theorem tagged_overlap {X b Z Z' B B' : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hb : b = t ∨ b = 8 / 15) (hB : 0 < B) (hB' : 0 < B')
    (hZ : Z ∈ Set.Icc (scaleV X b / 8) (2 * scaleV X b))
    (hZ' : Z' ∈ Set.Icc (scaleV X b / 8) (2 * scaleV X b))
    (hupper : Z / B ≤ Z ^ (3 / 5 : ℝ)) (hupper' : Z' / B' ≤ Z' ^ (3 / 5 : ℝ))
    (hinter : (testInterval X b (taggedStart Z B) ∩ testInterval X b (taggedStart Z' B')).Nonempty) :
    |Z - Z'| ≤ scaleU X b := by
  obtain ⟨y, hy, hy'⟩ := hinter
  obtain ⟨hl, hh⟩ := tagged_test_displacement hX hb hB hZ hupper hy
  obtain ⟨hl', hh'⟩ := tagged_test_displacement hX hb hB' hZ' hupper' hy'
  exact abs_le.mpr ⟨by linarith only [hl', hh], by linarith only [hl, hh']⟩

theorem tagged_target_has_prime_restricted {X b : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hb : b = t ∨ b = 8 / 15) (hVar : RestrictedVariance202)
    (B : ℤ → ℤ → ℝ)
    (hfirst : X ^ b / (20000 * Real.log X) ≤ ((goodChildren X b).card : ℝ))
    (hB : ∀ p ∈ goodChildren X b, ∀ v ∈ secondPrimes X p, 0 < B p v)
    (hlower : ∀ p ∈ goodChildren X b, ∀ v ∈ secondPrimes X p,
      (secondThreshold X p v) ^ (389 / 1000 : ℝ) ≤ secondThreshold X p v / B p v)
    (hupper : ∀ p ∈ goodChildren X b, ∀ v ∈ secondPrimes X p,
      secondThreshold X p v / B p v ≤ (secondThreshold X p v) ^ (3 / 5 : ℝ)) :
    ∃ p ∈ goodChildren X b, ∃ v ∈ secondPrimes X p, ∃ q : ℕ, q.Prime ∧
      (q : ℝ) ∈ taggedTarget (secondThreshold X p v) (B p v) := by
  classical
  by_contra hNo
  let P := goodChildren X b
  let labels := secondPrimes X
  let Z := secondThreshold X
  let start (p v : ℤ) := taggedStart (Z p v) (B p v)
  have hplacement (p : ℤ) (hp : p ∈ P) (p' : ℤ) (hp' : p' ∈ P)
      (v : ℤ) (hv : v ∈ labels p) (v' : ℤ) (hv' : v' ∈ labels p') :
      (testInterval X b (start p v) ∩ testInterval X b (start p' v')).Nonempty →
        |Z p v - Z p' v'| ≤ scaleU X b :=
    tagged_overlap hX hb (hB p hp v hv) (hB p' hp' v' hv')
      (tagged_center_range hX hb hp hv) (tagged_center_range hX hb hp' hv')
      (hupper p hp v hv) (hupper p' hp' v' hv')
  have hcount := lower_all_second_count hX hb hfirst
  have hmeasure : lowerCover X b ≤ volume.real (testCover X b P labels start) :=
    dc4_cover_lower P labels start hX hb (fun _ hp => first_location hX hp)
      (fun _ hp _ hv => second_location hX hb hp hv) hplacement hcount
  have hDC2 : volume.real (testCover X b P labels start) ≤ dc2Allowance X b := by
    apply dc2_tagged_at_V_restricted (P.sigma labels) (fun pv => Z pv.1 pv.2) (fun pv => B pv.1 pv.2)
      hX hb rfl hVar
    · intro pv hpv
      obtain ⟨hp, hv⟩ := mem_sigma.mp hpv
      exact tagged_center_range hX hb hp hv
    · intro pv hpv
      obtain ⟨hp, hv⟩ := mem_sigma.mp hpv
      exact hlower pv.1 hp pv.2 hv
    · intro pv hpv
      obtain ⟨hp, hv⟩ := mem_sigma.mp hpv
      exact hupper pv.1 hp pv.2 hv
    · intro pv hpv q hq hmem
      obtain ⟨hp, hv⟩ := mem_sigma.mp hpv
      exact hNo ⟨pv.1, hp, pv.2, hv, q, hq, hmem⟩
  exact dc2_contradiction hX hb hmeasure hDC2

/-- Every point of the exact target obeys the tuned reciprocal ratio,
including either closed endpoint. -/
theorem tuned_ratio {Z B q : ℝ} (hZ : 2000 ≤ Z) (hB : 0 < B)
    (hq : q ∈ taggedTarget Z B) :
    Z < q ∧ (1 : ℝ) ≤ threshold Z q / (B * q) ∧
      threshold Z q / (B * q) < 251 / 250 := by
  have hZ0 : 0 < Z := by linarith
  have hGapPos : 0 < Z / B := div_pos hZ0 hB
  have hleft : Z + (997 / 1000) * (Z / B) ≤ q := hq.1
  have hright : q ≤ Z + Z / B := hq.2
  have hqZ : Z < q := by linarith only [hGapPos, hleft]
  have hq0 : 0 < q := hZ0.trans hqZ
  have hd : 0 < q - Z := sub_pos.mpr hqZ
  let C := B * (q - Z)
  have hC : 0 < C := mul_pos hB hd
  have hlo : (997 / 1000) * Z ≤ C := calc
    _ = B * ((997 / 1000) * (Z / B)) := by field_simp [hB.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hleft]) hB.le
  have hhi : C ≤ Z := calc
    _ ≤ B * (Z / B) := mul_le_mul_of_nonneg_left (by linarith only [hright]) hB.le
    _ = _ := by field_simp [hB.ne']
  have hIdentity : threshold Z q / (B * q) = ((1 + 1 / q) * Z) / C := by
    unfold threshold C
    field_simp [hB.ne', hq0.ne', hd.ne']
    ring
  have hone : Z ≤ (1 + 1 / q) * Z := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 / q by positivity) : 1 ≤ 1 + 1 / q) hZ0.le
  have hinv : (1 : ℝ) / q ≤ 1 / 2000 :=
    one_div_le_one_div_of_le (by norm_num) (hZ.trans hqZ.le)
  have hcoef : 1 + 1 / q < (251 / 250 : ℝ) * (997 / 1000) := by linarith only [hinv]
  refine ⟨hqZ, ?_, ?_⟩
  · rw [hIdentity, le_div_iff₀ hC, one_mul]
    exact hhi.trans hone
  · rw [hIdentity, div_lt_iff₀ hC]
    calc
      _ < ((251 / 250 : ℝ) * (997 / 1000)) * Z := mul_lt_mul_of_pos_right hcoef hZ0
      _ = (251 / 250 : ℝ) * ((997 / 1000) * Z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by norm_num)

theorem tagged_prime_supply_restricted {X b : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hb : b = t ∨ b = 8 / 15) (hVar : RestrictedVariance202)
    (B : ℤ → ℤ → ℝ)
    (hfirst : X ^ b / (20000 * Real.log X) ≤ ((goodChildren X b).card : ℝ))
    (hB : ∀ p ∈ goodChildren X b, ∀ v ∈ secondPrimes X p, 0 < B p v)
    (hlower : ∀ p ∈ goodChildren X b, ∀ v ∈ secondPrimes X p,
      (secondThreshold X p v) ^ (389 / 1000 : ℝ) ≤ secondThreshold X p v / B p v)
    (hupper : ∀ p ∈ goodChildren X b, ∀ v ∈ secondPrimes X p,
      secondThreshold X p v / B p v ≤ (secondThreshold X p v) ^ (3 / 5 : ℝ)) :
    ∃ p ∈ goodChildren X b, ∃ v ∈ secondPrimes X p, ∃ q : ℕ, q.Prime ∧
      (q : ℝ) ∈ taggedTarget (secondThreshold X p v) (B p v) ∧
      secondThreshold X p v < (q : ℝ) ∧
      (1 : ℝ) ≤ threshold (secondThreshold X p v) q / (B p v * q) ∧
      threshold (secondThreshold X p v) q / (B p v * q) < 251 / 250 := by
  obtain ⟨p, hp, v, hv, q, hq, hmem⟩ :=
    tagged_target_has_prime_restricted hX hb hVar B hfirst hB hlower hupper
  have hZ := (tagged_center_range hX hb hp hv).1
  have hV : (10 : ℝ) ^ 1000 ≤ scaleV X b := tagged_scale_large hX hb
  have hV12 : (10 : ℝ) ^ 12 ≤ scaleV X b :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by decide : (12 : ℕ) ≤ 1000)).trans hV
  have hZ2 : 2000 ≤ secondThreshold X p v := by
    norm_num at hV12
    linarith only [hV12, hZ]
  exact ⟨p, hp, v, hv, q, hq, hmem, tuned_ratio hZ2 (hB p hp v hv) hmem⟩

theorem tagged_target_has_prime {X b : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hb : b = t ∨ b = 8 / 15) (hVar : PrimeOnlyVariance202)
    (B : ℤ → ℤ → ℝ)
    (hfirst : X ^ b / (20000 * Real.log X) ≤ ((goodChildren X b).card : ℝ))
    (hB : ∀ p ∈ goodChildren X b, ∀ v ∈ secondPrimes X p, 0 < B p v)
    (hlower : ∀ p ∈ goodChildren X b, ∀ v ∈ secondPrimes X p,
      (secondThreshold X p v) ^ (389 / 1000 : ℝ) ≤ secondThreshold X p v / B p v)
    (hupper : ∀ p ∈ goodChildren X b, ∀ v ∈ secondPrimes X p,
      secondThreshold X p v / B p v ≤ (secondThreshold X p v) ^ (3 / 5 : ℝ)) :
    ∃ p ∈ goodChildren X b, ∃ v ∈ secondPrimes X p, ∃ q : ℕ, q.Prime ∧
      (q : ℝ) ∈ taggedTarget (secondThreshold X p v) (B p v) :=
  tagged_target_has_prime_restricted hX hb hVar.restrict B hfirst hB hlower hupper

theorem tagged_prime_supply {X b : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hb : b = t ∨ b = 8 / 15) (hVar : PrimeOnlyVariance202)
    (B : ℤ → ℤ → ℝ)
    (hfirst : X ^ b / (20000 * Real.log X) ≤ ((goodChildren X b).card : ℝ))
    (hB : ∀ p ∈ goodChildren X b, ∀ v ∈ secondPrimes X p, 0 < B p v)
    (hlower : ∀ p ∈ goodChildren X b, ∀ v ∈ secondPrimes X p,
      (secondThreshold X p v) ^ (389 / 1000 : ℝ) ≤ secondThreshold X p v / B p v)
    (hupper : ∀ p ∈ goodChildren X b, ∀ v ∈ secondPrimes X p,
      secondThreshold X p v / B p v ≤ (secondThreshold X p v) ^ (3 / 5 : ℝ)) :
    ∃ p ∈ goodChildren X b, ∃ v ∈ secondPrimes X p, ∃ q : ℕ, q.Prime ∧
      (q : ℝ) ∈ taggedTarget (secondThreshold X p v) (B p v) ∧
      secondThreshold X p v < (q : ℝ) ∧
      (1 : ℝ) ≤ threshold (secondThreshold X p v) q / (B p v * q) ∧
      threshold (secondThreshold X p v) q / (B p v * q) < 251 / 250 :=
  tagged_prime_supply_restricted hX hb hVar.restrict B hfirst hB hlower hupper

#print axioms tagged_center_range
#print axioms lower_all_second_count
#print axioms tagged_test_displacement
#print axioms tagged_overlap
#print axioms tagged_target_has_prime
#print axioms tuned_ratio
#print axioms tagged_prime_supply

end DeficientTagged
