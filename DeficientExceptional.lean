module

public import DeficientMeasure

@[expose] public section

/-!
# Exceptional test intervals from the prime-only variance (DC2)

The published variance estimate is an explicit hypothesis. The proof uses
the closed union of labeled starts and the half-open prime increments.
-/

namespace DeficientExceptional

open Finset MeasureTheory
open scoped ENNReal Interval

noncomputable def testScale (A : ℝ) : ℝ := A ^ (3 / 8 : ℝ)

noncomputable def shortRatio (A : ℝ) : ℝ := testScale A / (100 * A)

noncomputable def thetaIncrement (δ y : ℝ) : ℝ :=
  Chebyshev.theta (y + δ * y) - Chebyshev.theta y

noncomputable def errorSq (δ y : ℝ) : ℝ := (thetaIncrement δ y - δ * y) ^ 2

/-- The weak inequality supplied by Cully-Hugill–Dudek, Theorem 1 (RH).
The absolute square in the paper equals this real square. -/
def PrimeOnlyVariance202 : Prop :=
  ∀ x δ : ℝ, (10 : ℝ) ^ 8 ≤ x → 0 < δ → δ ≤ 1 / (10 : ℝ) ^ 8 →
    (∫ y in (1 : ℝ)..x, errorSq δ y) ≤ 202 * δ * x ^ 2 * (Real.log x) ^ 2

/-- The same bound at one fixed aperture. -/
def Variance202At (x δ : ℝ) : Prop :=
  (∫ y in (1 : ℝ)..x, errorSq δ y) ≤ 202 * δ * x ^ 2 * (Real.log x) ^ 2

/-- Only the variance at these parameters is needed by the chain. -/
def RestrictedVariance202 : Prop :=
  ∀ x δ : ℝ, (10 : ℝ) ^ 13 ≤ x → 0 < δ → δ ≤ 1 / (10 : ℝ) ^ 13 →
    3 ≤ δ * x → Variance202At x δ

theorem PrimeOnlyVariance202.restrict (h : PrimeOnlyVariance202) : RestrictedVariance202 := by
  intro x δ hx hδ hδmax _
  exact h x δ ((by norm_num : (10 : ℝ)^8 ≤ 10^13).trans hx) hδ
    (hδmax.trans (by norm_num))

noncomputable def intervalPrimes (a b : ℝ) : Finset ℕ := by
  classical
  exact (Nat.primesLE ⌊b⌋₊).filter fun p => a < (p : ℝ)

noncomputable def closedPrimes (a b : ℝ) : Finset ℕ := by
  classical
  exact (Nat.primesLE ⌊b⌋₊).filter fun p => a ≤ (p : ℝ)

private theorem mem_intervalPrimes {a b : ℝ} (hb : 0 ≤ b) (p : ℕ) :
    p ∈ intervalPrimes a b ↔ p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b := by
  simp only [intervalPrimes, mem_filter, Nat.mem_primesLE, Nat.le_floor_iff hb]
  tauto

private theorem mem_closedPrimes {a b : ℝ} (hb : 0 ≤ b) (p : ℕ) :
    p ∈ closedPrimes a b ↔ p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) ≤ b := by
  simp only [closedPrimes, mem_filter, Nat.mem_primesLE, Nat.le_floor_iff hb]
  tauto

/-- Exact change of the prime-only Chebyshev function, including the
upper endpoint and excluding the lower endpoint. -/
theorem theta_sub_eq_sum_interval {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Chebyshev.theta b - Chebyshev.theta a =
      ∑ p ∈ intervalPrimes a b, Real.log (p : ℝ) := by
  classical
  have hb : 0 ≤ b := ha.trans hab
  have hlo : (Nat.primesLE ⌊b⌋₊).filter (fun p : ℕ => ¬ a < (p : ℝ)) = Nat.primesLE ⌊a⌋₊ := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE, Nat.le_floor_iff ha, Nat.le_floor_iff hb, not_lt]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hab, h.2⟩, h.1⟩⟩
  have h := sum_filter_add_sum_filter_not (Nat.primesLE ⌊b⌋₊)
    (fun p : ℕ => a < (p : ℝ)) (fun p : ℕ => Real.log (p : ℝ))
  rw [hlo, ← Chebyshev.theta_eq_sum_primesLE, ← Chebyshev.theta_eq_sum_primesLE] at h
  unfold intervalPrimes
  linarith

theorem theta_sub_zero_of_prime_free {a b l u : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hl : l ≤ a) (hu : b ≤ u)
    (hfree : ∀ p : ℕ, p.Prime → ¬ (p : ℝ) ∈ Set.Icc l u) :
    Chebyshev.theta b - Chebyshev.theta a = 0 := by
  rw [theta_sub_eq_sum_interval ha hab]
  apply sum_eq_zero
  intro p hp
  obtain ⟨hp0, hpa, hpb⟩ := (mem_intervalPrimes (ha.trans hab) p).mp hp
  exact (hfree p hp0 ⟨hl.trans hpa.le, hpb.trans hu⟩).elim

private theorem errorSq_integrableOn {δ x : ℝ} (hδ : 0 ≤ δ) :
    IntegrableOn (errorSq δ) (Set.Icc 1 x) volume := by
  have hθ : Measurable Chebyshev.theta := Chebyshev.theta_mono.measurable
  have hδy : Measurable (fun y : ℝ => δ * y) := measurable_const.mul measurable_id
  have hc : Measurable (fun y : ℝ => y + δ * y) := measurable_id.add hδy
  have he : Measurable (errorSq δ) := (((hθ.comp hc).sub hθ).sub hδy).pow_const 2
  refine Measure.integrableOn_of_bounded
    (Real.volume_Icc.trans_ne ENNReal.ofReal_ne_top) he.aestronglyMeasurable
    (M := (Chebyshev.theta (x + δ * x) + δ * x) ^ 2) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (1 : ℝ)) (b := x))]
    with y hy
  have hdy : 0 ≤ δ * y := mul_nonneg hδ (by linarith [hy.1])
  have hdx : δ * y ≤ δ * x := mul_le_mul_of_nonneg_left hy.2 hδ
  have hi : 0 ≤ thetaIncrement δ y := sub_nonneg.mpr (Chebyshev.theta_mono (by linarith))
  have hb : thetaIncrement δ y ≤ Chebyshev.theta (x + δ * x) := by
    have h := Chebyshev.theta_mono (add_le_add hy.2 hdx)
    unfold thetaIncrement
    linarith [Chebyshev.theta_nonneg y]
  have ha : |thetaIncrement δ y - δ * y| ≤ Chebyshev.theta (x + δ * x) + δ * x :=
    abs_le.mpr ⟨by linarith [Chebyshev.theta_nonneg (x + δ * x)], by linarith⟩
  rw [Real.norm_eq_abs, errorSq, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ha 2

/-- The prime-only variance forces theta mass in a band wider than its
square-root times logarithm scale, with the displayed effective constant. -/
theorem theta_mass_of_variance_at {A B : ℝ} (hVar : Variance202At B (3 * (B - A) / (4 * B)))
    (hA : 1 ≤ A) (hAB : A < B) (hnear : 5 * B / 6 ≤ A)
    (hwide : 38784 * B * (Real.log B) ^ 2 < (B - A) ^ 2) :
    (B - A) / 2 < Chebyshev.theta B - Chebyshev.theta A := by
  let H := B - A
  let δ := 3 * H / (4 * B)
  let J := Set.Icc A (A + H / 4)
  have hH : 0 < H := sub_pos.mpr hAB
  have hB0 : 0 < B := by linarith only [hA, hAB]
  have hB1 : 1 ≤ B := hA.trans hAB.le
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδB : δ * B = 3 * H / 4 := by dsimp [δ]; field_simp [hB0.ne']
  have hSub : J ⊆ Set.Icc 1 B := by
    intro y hy
    change A ≤ y ∧ y ≤ A + H / 4 at hy
    exact ⟨hA.trans hy.1, by linarith only [hy.2, hH, show H = B - A from rfl]⟩
  have hInt : IntegrableOn (errorSq δ) (Set.Icc 1 B) volume := errorSq_integrableOn hδ.le
  have hJ : MeasurableSet J := measurableSet_Icc
  have hFinite : volume J ≠ ∞ := Real.volume_Icc.trans_ne ENNReal.ofReal_ne_top
  have hvol : volume.real J = H / 4 := by
    unfold J
    rw [Real.volume_real_Icc_of_le (by linarith only [hH] : A ≤ A + H / 4)]
    ring
  by_contra! hmass
  have hArea : H ^ 3 / 256 ≤ ∫ y in J, errorSq δ y := calc
    _ = (H / 8) ^ 2 * volume.real J := by rw [hvol]; ring
    _ ≤ _ := by
      apply setIntegral_ge_of_const_le_real hJ hFinite ?_ (hInt.mono_set hSub)
      intro y hy
      have hylo : A ≤ y := hy.1
      have hyhi : y ≤ A + H / 4 := hy.2
      have hExpected : 5 * H / 8 ≤ δ * y := calc
        _ = (5 / 6 : ℝ) * (δ * B) := by rw [hδB]; ring
        _ ≤ _ := by
          rw [show (5 / 6 : ℝ) * (δ * B) = δ * (5 * B / 6) by ring]
          exact mul_le_mul_of_nonneg_left (hnear.trans hylo) hδ.le
      have hδupper := mul_le_mul_of_nonneg_left (hSub hy).2 hδ.le
      have hend : y + δ * y ≤ B := by
        linarith only [hyhi, hδupper, hδB, show H = B - A from rfl]
      have hIncr : thetaIncrement δ y ≤ H / 2 := by
        unfold thetaIncrement
        linarith only [hmass, Chebyshev.theta_mono hend, Chebyshev.theta_mono hylo]
      have hsquare := pow_le_pow_left₀ (show 0 ≤ H / 8 by positivity)
        (show H / 8 ≤ δ * y - thetaIncrement δ y by linarith only [hExpected, hIncr]) 2
      rwa [show δ * y - thetaIncrement δ y = -(thetaIncrement δ y - δ * y) by ring, neg_sq]
        at hsquare
  have hIncl : (∫ y in J, errorSq δ y) ≤ ∫ y in Set.Icc 1 B, errorSq δ y :=
    setIntegral_mono_set hInt (Filter.Eventually.of_forall (fun y => sq_nonneg _))
      (Filter.Eventually.of_forall hSub)
  have hVar' : (∫ y in Set.Icc 1 B, errorSq δ y) ≤ 202 * δ * B ^ 2 * (Real.log B) ^ 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hB1]
    exact hVar
  have hUpper : 202 * δ * B ^ 2 * (Real.log B) ^ 2 < H ^ 3 / 256 := calc
    _ = (38784 * B * (Real.log B) ^ 2) * (H / 256) := by
      calc
        _ = 202 * (δ * B) * B * (Real.log B) ^ 2 := by ring
        _ = _ := by rw [hδB]; ring
    _ < H ^ 2 * (H / 256) := mul_lt_mul_of_pos_right hwide (by positivity)
    _ = _ := by ring
  exact (hArea.trans (hIncl.trans hVar')).not_gt hUpper

theorem theta_mass_of_variance {A B : ℝ} (hVar : PrimeOnlyVariance202)
    (hA : 1 ≤ A) (hAB : A < B) (hnear : 5 * B / 6 ≤ A)
    (hB : (10 : ℝ) ^ 8 ≤ B)
    (hshort : 3 * (B - A) / (4 * B) ≤ 1 / (10 : ℝ) ^ 8)
    (hwide : 38784 * B * (Real.log B) ^ 2 < (B - A) ^ 2) :
    (B - A) / 2 < Chebyshev.theta B - Chebyshev.theta A :=
  theta_mass_of_variance_at
    (hVar B _ hB (div_pos (mul_pos (by norm_num) (sub_pos.mpr hAB))
      (mul_pos (by norm_num) (by linarith only [hA, hAB]))) hshort) hA hAB hnear hwide

theorem shortRatio_range {A : ℝ} (hA : (10 : ℝ) ^ 12 ≤ A) :
    0 < shortRatio A ∧ shortRatio A ≤ 1 / (10 : ℝ) ^ 8 ∧
      testScale A ≤ A / 4 ∧ (10 : ℝ) ^ 8 ≤ 3 * A := by
  have hA1 : (1 : ℝ) ≤ A := (by norm_num : (1 : ℝ) ≤ 10 ^ 12).trans hA
  have hA0 : 0 < A := zero_lt_one.trans_le hA1
  have hmin : (10 : ℝ) ^ (6 : ℕ) ≤ A ^ (5 / 8 : ℝ) := calc
    _ = ((((10 : ℝ) ^ (6 : ℕ)) ^ (2 : ℕ)) ^ (1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast ((10 : ℝ) ^ (6 : ℕ)) 2, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
    _ ≤ A ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity)
      ((by rw [← pow_mul]; exact hA) : ((10 : ℝ) ^ (6 : ℕ)) ^ (2 : ℕ) ≤ A) (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
  have hprod : testScale A * A ^ (5 / 8 : ℝ) = A := by
    unfold testScale
    rw [← Real.rpow_add hA0, show (3 / 8 : ℝ) + 5 / 8 = 1 by norm_num, Real.rpow_one]
  have hT : 0 < testScale A := by unfold testScale; positivity
  have hmul := mul_le_mul_of_nonneg_left hmin hT.le
  rw [hprod] at hmul
  refine ⟨by unfold shortRatio; positivity, ?_, ?_, ?_⟩
  · unfold shortRatio
    apply (div_le_iff₀ (by positivity : 0 < 100 * A)).2
    norm_num at hmul ⊢
    linarith
  · norm_num at hmul
    linarith
  · norm_num at hA ⊢
    linarith

open DeficientMeasure

/-- An upper bound for the actual measurable union, with no disjointness
assumption on the test intervals. -/
private theorem dc2_variance_at {A : ℝ} (hA : (10 : ℝ) ^ 12 ≤ A)
    (hVar : PrimeOnlyVariance202) : Variance202At (3 * A) (shortRatio A) :=
  have ⟨hδ, hδmax, _, h3A⟩ := shortRatio_range hA
  hVar _ _ h3A hδ hδmax

private theorem dc2_of_pointwise_at {ι : Type*} (S : Finset ι) (I : ι → Set ℝ)
    {X A : ℝ} (hA : (10 : ℝ) ^ 12 ≤ A) (hlog : Real.log (3 * A) ≤ 3 * Real.log X)
    (hVar : Variance202At (3 * A) (shortRatio A))
    (hMeas : ∀ i ∈ S, MeasurableSet (I i))
    (hBox : ∀ i ∈ S, ∀ y ∈ I i, y ∈ Set.Icc (A / 8) (3 * A))
    (hMass : ∀ i ∈ S, ∀ y ∈ I i, thetaIncrement (shortRatio A) y ≤ testScale A / 2500) :
    volume.real (cover S I) ≤ (10 : ℝ) ^ (10 : ℕ) * A ^ (5 / 8 : ℝ) * (Real.log X) ^ 2 := by
  let T := testScale A
  let δ := shortRatio A
  let J := cover S I
  have hA0 : 0 < A := by norm_num at hA; linarith
  have hA8 : 1 ≤ A / 8 := by norm_num at hA; linarith
  have hT : 0 < T := by unfold T testScale; positivity
  obtain ⟨hδ, _, _, _⟩ := shortRatio_range hA
  have hJ : MeasurableSet J :=
    MeasurableSet.biUnion S.finite_toSet.countable (fun i hi => hMeas i hi)
  have hSub : J ⊆ Set.Icc 1 (3 * A) := by
    intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    obtain ⟨hiS, hyI⟩ := Set.mem_iUnion.mp hi
    obtain ⟨hl, hh⟩ := hBox i hiS y hyI
    exact ⟨hA8.trans hl, hh⟩
  have hJfinite : volume J ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono hSub) (Real.volume_Icc.trans_lt ENNReal.ofReal_lt_top)).ne
  have hInt : IntegrableOn (errorSq δ) (Set.Icc 1 (3 * A)) volume :=
    errorSq_integrableOn hδ.le
  have hArea : volume.real J * (T / 1250) ^ 2 ≤ ∫ y in J, errorSq δ y := by
    rw [mul_comm]
    apply setIntegral_ge_of_const_le_real hJ hJfinite ?_ (hInt.mono_set hSub)
    intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    obtain ⟨hiS, hyI⟩ := Set.mem_iUnion.mp hi
    have hm := hMass i hiS y hyI
    have hleft := (hBox i hiS y hyI).1
    have hExpected : T / 800 ≤ δ * y := calc
      _ = δ * (A / 8) := by unfold δ shortRatio T; field_simp [hA0.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hleft hδ.le
    have h := pow_le_pow_left₀ (show 0 ≤ T / 1250 by positivity)
      (show T / 1250 ≤ δ * y - thetaIncrement δ y by linarith only [hm, hExpected, hT]) 2
    rwa [show δ * y - thetaIncrement δ y = -(thetaIncrement δ y - δ * y) by ring, neg_sq] at h
  have hIncl : (∫ y in J, errorSq δ y) ≤ ∫ y in Set.Icc 1 (3 * A), errorSq δ y :=
    setIntegral_mono_set hInt (Filter.Eventually.of_forall (fun y => sq_nonneg _))
      (Filter.Eventually.of_forall hSub)
  have hVar' : (∫ y in Set.Icc 1 (3 * A), errorSq δ y) ≤
      202 * δ * (3 * A) ^ 2 * (Real.log (3 * A)) ^ 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : 1 ≤ 3 * A)]
    exact hVar
  have hlog0 : 0 ≤ Real.log (3 * A) := Real.log_nonneg (by linarith)
  have hbound := (hArea.trans hIncl).trans (hVar'.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hlog0 hlog 2) (by positivity)))
  have hScale : T * A ^ (5 / 8 : ℝ) = A := by
    unfold T testScale
    rw [← Real.rpow_add hA0, show (3 / 8 : ℝ) + 5 / 8 = 1 by norm_num, Real.rpow_one]
  have hcancel : 0 < (T / 1250) ^ 2 := by positivity
  apply le_of_mul_le_mul_right _ hcancel
  calc
    _ ≤ 202 * δ * (3 * A) ^ 2 * (3 * Real.log X) ^ 2 := hbound
    _ = 255656250 * (A ^ (5 / 8 : ℝ)) * (Real.log X) ^ 2 * (T / 1250) ^ 2 := by
      have hδA : δ * A = T / 100 := by
        unfold δ shortRatio T
        field_simp [hA0.ne']
      calc
        _ = (202 * (δ * A)) * A * 81 * (Real.log X) ^ 2 := by ring
        _ = (202 * (T / 100)) * (T * A ^ (5 / 8 : ℝ)) * 81 * (Real.log X) ^ 2 := by
          rw [hδA, hScale]
        _ = _ := by ring
    _ ≤ _ := by
      have hnon : 0 ≤ (A ^ (5 / 8 : ℝ)) * (Real.log X) ^ 2 * (T / 1250) ^ 2 := by positivity
      nlinarith only [hnon]

theorem dc2_of_pointwise {ι : Type*} (S : Finset ι) (I : ι → Set ℝ)
    {X A : ℝ} (hA : (10 : ℝ) ^ 12 ≤ A) (hlog : Real.log (3 * A) ≤ 3 * Real.log X)
    (hVar : PrimeOnlyVariance202)
    (hMeas : ∀ i ∈ S, MeasurableSet (I i))
    (hBox : ∀ i ∈ S, ∀ y ∈ I i, y ∈ Set.Icc (A / 8) (3 * A))
    (hMass : ∀ i ∈ S, ∀ y ∈ I i, thetaIncrement (shortRatio A) y ≤ testScale A / 2500) :
    volume.real (cover S I) ≤ (10 : ℝ) ^ (10 : ℕ) * A ^ (5 / 8 : ℝ) * (Real.log X) ^ 2 :=
  dc2_of_pointwise_at S I hA hlog (dc2_variance_at hA hVar) hMeas hBox hMass

noncomputable def ordinaryTest (A z : ℝ) : Set ℝ :=
  Set.Icc (z + (11 / 10) * testScale z) (z + (11 / 10) * testScale z + testScale A / 100)

def PoorCenter (z : ℝ) : Prop :=
  ((closedPrimes (z + testScale z) (z + 2 * testScale z)).card : ℝ) <
    testScale z / (10000 * Real.log z)

private theorem testScale_bounds {A z : ℝ} (hA : 0 < A) (hz : z ∈ Set.Icc (A / 8) (2 * A)) :
    testScale A / 8 ≤ testScale z ∧ testScale z ≤ 2 * testScale A := by
  have hlo : (1 / 8 : ℝ) ≤ (1 / 8 : ℝ) ^ (3 / 8 : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) ≤ 1) (by norm_num : (3 / 8 : ℝ) ≤ 1)
  have hhi : (2 : ℝ) ^ (3 / 8 : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3 / 8 : ℝ) ≤ 1)
  unfold testScale
  constructor
  · calc
      _ = (1 / 8 : ℝ) * A ^ (3 / 8 : ℝ) := by ring
      _ ≤ (1 / 8 : ℝ) ^ (3 / 8 : ℝ) * A ^ (3 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right hlo (by positivity)
      _ = (A / 8) ^ (3 / 8 : ℝ) := by
        rw [show A / 8 = (1 / 8 : ℝ) * A by ring, Real.mul_rpow (by norm_num) hA.le]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hz.1 (by norm_num)
  · calc
      _ ≤ (2 * A) ^ (3 / 8 : ℝ) :=
        Real.rpow_le_rpow ((by positivity : 0 ≤ A / 8).trans hz.1) hz.2 (by norm_num)
      _ = (2 : ℝ) ^ (3 / 8 : ℝ) * A ^ (3 / 8 : ℝ) := Real.mul_rpow (by norm_num) hA.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hhi (by positivity)

theorem ordinary_placement {A z y : ℝ} (hA : (10 : ℝ) ^ 12 ≤ A)
    (hz : z ∈ Set.Icc (A / 8) (2 * A)) (hy : y ∈ ordinaryTest A z) :
    y ∈ Set.Icc (A / 8) (3 * A) ∧
      z + testScale z ≤ y ∧ y + shortRatio A * y ≤ z + 2 * testScale z := by
  have hA0 : 0 < A := by norm_num at hA; linarith
  have hz0 : 0 < z := (by positivity : 0 < A / 8).trans_le hz.1
  have hzt : 0 < testScale z := by unfold testScale; positivity
  obtain ⟨hlo, hhi⟩ := testScale_bounds hA0 hz
  obtain ⟨hδ, _, hT, _⟩ := shortRatio_range hA
  have hylo : z + (11 / 10) * testScale z ≤ y := hy.1
  have hyhi : y ≤ z + (11 / 10) * testScale z + testScale A / 100 := hy.2
  have hymax : y ≤ 3 * A := by linarith [hz.2]
  have hδy : shortRatio A * y ≤ (3 / 100) * testScale A := calc
    _ ≤ shortRatio A * (3 * A) := mul_le_mul_of_nonneg_left hymax hδ.le
    _ = _ := by unfold shortRatio; field_simp [hA0.ne']
  exact ⟨⟨by linarith [hz.1], hymax⟩, by linarith, by linarith⟩

theorem ordinary_mass_le {A z y : ℝ} (hA : (10 : ℝ) ^ 12 ≤ A)
    (hz : z ∈ Set.Icc (A / 8) (2 * A)) (hp : PoorCenter z) (hy : y ∈ ordinaryTest A z) :
    thetaIncrement (shortRatio A) y ≤ testScale A / 2500 := by
  have hA0 : 0 < A := by norm_num at hA; linarith
  have hz3 : 3 ≤ z := by
    have hlo := hz.1
    norm_num at hA
    linarith only [hlo, hA]
  have hz0 : 0 < z := by linarith
  have hzlog : 0 < Real.log z := Real.log_pos (by linarith)
  have hzt : 0 < testScale z := by unfold testScale; positivity
  have hztle : testScale z ≤ z := by
    simpa only [testScale, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ z) (by norm_num : (3 / 8 : ℝ) ≤ 1)
  obtain ⟨hyBox, hlo, hhi⟩ := ordinary_placement hA hz hy
  have hy0 : 0 ≤ y := (by positivity : 0 ≤ A / 8).trans hyBox.1
  have hδ : 0 ≤ shortRatio A := (shortRatio_range hA).1.le
  have hy' : y ≤ y + shortRatio A * y := le_add_of_nonneg_right (mul_nonneg hδ hy0)
  have hzupper : 0 ≤ z + 2 * testScale z := by positivity
  have hsub : intervalPrimes y (y + shortRatio A * y) ⊆
      closedPrimes (z + testScale z) (z + 2 * testScale z) := by
    intro p hp
    obtain ⟨hp0, hpl, hpu⟩ := (mem_intervalPrimes (hy0.trans hy') p).mp hp
    exact (mem_closedPrimes hzupper p).mpr ⟨hp0, hlo.trans hpl.le, hpu.trans hhi⟩
  have hlogp (p : ℕ) (hp : p ∈ closedPrimes (z + testScale z) (z + 2 * testScale z)) :
      Real.log (p : ℝ) ≤ 2 * Real.log z := by
    obtain ⟨hp0, _, hpu⟩ := (mem_closedPrimes hzupper p).mp hp
    have hpos : (0 : ℝ) < p := by exact_mod_cast hp0.pos
    have hsq : z + 2 * testScale z ≤ z ^ 2 := by
      nlinarith only [hztle, mul_nonneg hz0.le (show 0 ≤ z - 3 by linarith)]
    simpa [Real.log_pow] using Real.log_le_log hpos (hpu.trans hsq)
  unfold PoorCenter at hp
  calc
    _ = ∑ p ∈ intervalPrimes y (y + shortRatio A * y), Real.log (p : ℝ) :=
      theta_sub_eq_sum_interval hy0 hy'
    _ ≤ ∑ p ∈ closedPrimes (z + testScale z) (z + 2 * testScale z), Real.log (p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => Real.log_natCast_nonneg p)
    _ ≤ ∑ _p ∈ closedPrimes (z + testScale z) (z + 2 * testScale z), 2 * Real.log z :=
      sum_le_sum hlogp
    _ ≤ (testScale z / (10000 * Real.log z)) * (2 * Real.log z) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hp.le (by positivity)
    _ = testScale z / 5000 := by field_simp [hzlog.ne']; ring
    _ ≤ _ := by linarith only [(testScale_bounds hA0 hz).2]

private theorem dc2_ordinary_of_bound {ι : Type*} (S : Finset ι) (center : ι → ℝ)
    {X A : ℝ} (hA : (10 : ℝ) ^ 12 ≤ A) (hlog : Real.log (3 * A) ≤ 3 * Real.log X)
    (hVar : Variance202At (3 * A) (shortRatio A)) (hcenter : ∀ i ∈ S, center i ∈ Set.Icc (A / 8) (2 * A))
    (hpoor : ∀ i ∈ S, PoorCenter (center i)) :
    volume.real (cover S (fun i => ordinaryTest A (center i))) ≤
      (10 : ℝ) ^ (10 : ℕ) * A ^ (5 / 8 : ℝ) * (Real.log X) ^ 2 :=
  dc2_of_pointwise_at S _ hA hlog hVar (fun _ _ => measurableSet_Icc)
    (fun i hi _ hy => (ordinary_placement hA (hcenter i hi) hy).1)
    (fun i hi _ hy => ordinary_mass_le hA (hcenter i hi) (hpoor i hi) hy)

theorem dc2_ordinary {ι : Type*} (S : Finset ι) (center : ι → ℝ)
    {X A : ℝ} (hA : (10 : ℝ) ^ 12 ≤ A) (hlog : Real.log (3 * A) ≤ 3 * Real.log X)
    (hVar : PrimeOnlyVariance202) (hcenter : ∀ i ∈ S, center i ∈ Set.Icc (A / 8) (2 * A))
    (hpoor : ∀ i ∈ S, PoorCenter (center i)) :
    volume.real (cover S (fun i => ordinaryTest A (center i))) ≤
      (10 : ℝ) ^ (10 : ℕ) * A ^ (5 / 8 : ℝ) * (Real.log X) ^ 2 :=
  dc2_ordinary_of_bound S center hA hlog (dc2_variance_at hA hVar) hcenter hpoor

/-- The prime target stays closed and the increment itself is half-open. -/
def taggedTarget (Z B : ℝ) : Set ℝ :=
  Set.Icc (Z + (997 / 1000) * (Z / B)) (Z + Z / B)

noncomputable def taggedTest (A Z B : ℝ) : Set ℝ :=
  Set.Icc (Z + (998 / 1000) * (Z / B)) (Z + (998 / 1000) * (Z / B) + testScale A / 100)

theorem tagged_placement {A Z B y : ℝ} (hA : (10 : ℝ) ^ 12 ≤ A)
    (hZ : Z ∈ Set.Icc (A / 8) (2 * A))
    (hgap : 40 * testScale A ≤ Z / B) (hcap : Z / B ≤ A / 2)
    (hy : y ∈ taggedTest A Z B) :
    y ∈ Set.Icc (A / 8) (3 * A) ∧ Set.Ioc y (y + shortRatio A * y) ⊆ taggedTarget Z B := by
  have hA0 : 0 < A := by norm_num at hA; linarith
  have hT0 : 0 < testScale A := by unfold testScale; positivity
  obtain ⟨hδ, _, hT, _⟩ := shortRatio_range hA
  have hylo : Z + (998 / 1000) * (Z / B) ≤ y := hy.1
  have hyhi : y ≤ Z + (998 / 1000) * (Z / B) + testScale A / 100 := hy.2
  have hymax : y ≤ 3 * A := by linarith [hZ.2]
  have hδy : shortRatio A * y ≤ (3 / 100) * testScale A := calc
    _ ≤ shortRatio A * (3 * A) := mul_le_mul_of_nonneg_left hymax hδ.le
    _ = _ := by unfold shortRatio; field_simp [hA0.ne']
  refine ⟨⟨by linarith [hZ.1], hymax⟩, ?_⟩
  intro u hu
  exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

theorem tagged_mass_zero {A Z B y : ℝ} (hA : (10 : ℝ) ^ 12 ≤ A)
    (hZ : Z ∈ Set.Icc (A / 8) (2 * A))
    (hgap : 40 * testScale A ≤ Z / B) (hcap : Z / B ≤ A / 2)
    (hfree : ∀ p : ℕ, p.Prime → ¬ (p : ℝ) ∈ taggedTarget Z B) (hy : y ∈ taggedTest A Z B) :
    thetaIncrement (shortRatio A) y = 0 := by
  have hA0 : 0 < A := by norm_num at hA; linarith
  have hT : 0 < testScale A := by unfold testScale; positivity
  obtain ⟨hybox, hsub⟩ := tagged_placement hA hZ hgap hcap hy
  have hy0 : 0 < y := (by positivity : 0 < A / 8).trans_le hybox.1
  have hδ := (shortRatio_range hA).1
  have hupper := mul_pos hδ hy0
  have hlo : Z + (997 / 1000) * (Z / B) ≤ y :=
    by have h : Z + (998 / 1000) * (Z / B) ≤ y := hy.1; linarith
  have hhi : y + shortRatio A * y ≤ Z + Z / B :=
    (hsub (show y + shortRatio A * y ∈ Set.Ioc y (y + shortRatio A * y) from
      ⟨by linarith, le_rfl⟩)).2
  exact theta_sub_zero_of_prime_free hy0.le (by linarith) hlo hhi hfree

/-- The two scalar displacement bounds here are exactly the audited
tagged margins. The family can keep a different tag at every label. -/
private theorem dc2_tagged_of_bound {ι : Type*} (S : Finset ι) (Z B : ι → ℝ)
    {X A : ℝ} (hA : (10 : ℝ) ^ 12 ≤ A) (hlog : Real.log (3 * A) ≤ 3 * Real.log X)
    (hVar : Variance202At (3 * A) (shortRatio A))
    (hcenter : ∀ i ∈ S, Z i ∈ Set.Icc (A / 8) (2 * A))
    (hgap : ∀ i ∈ S, 40 * testScale A ≤ Z i / B i)
    (hcap : ∀ i ∈ S, Z i / B i ≤ A / 2)
    (hfree : ∀ i ∈ S, ∀ p : ℕ, p.Prime → ¬ (p : ℝ) ∈ taggedTarget (Z i) (B i)) :
    volume.real (cover S (fun i => taggedTest A (Z i) (B i))) ≤
      (10 : ℝ) ^ (10 : ℕ) * A ^ (5 / 8 : ℝ) * (Real.log X) ^ 2 := by
  have hA0 : 0 < A := by norm_num at hA; linarith
  apply dc2_of_pointwise_at S _ hA hlog hVar (fun _ _ => measurableSet_Icc)
    (fun i hi _ hy => (tagged_placement hA (hcenter i hi) (hgap i hi) (hcap i hi) hy).1)
  intro i hi y hy
  rw [tagged_mass_zero hA (hcenter i hi) (hgap i hi) (hcap i hi) (hfree i hi) hy]
  unfold testScale
  positivity

theorem dc2_tagged {ι : Type*} (S : Finset ι) (Z B : ι → ℝ)
    {X A : ℝ} (hA : (10 : ℝ) ^ 12 ≤ A) (hlog : Real.log (3 * A) ≤ 3 * Real.log X)
    (hVar : PrimeOnlyVariance202)
    (hcenter : ∀ i ∈ S, Z i ∈ Set.Icc (A / 8) (2 * A))
    (hgap : ∀ i ∈ S, 40 * testScale A ≤ Z i / B i)
    (hcap : ∀ i ∈ S, Z i / B i ≤ A / 2)
    (hfree : ∀ i ∈ S, ∀ p : ℕ, p.Prime → ¬ (p : ℝ) ∈ taggedTarget (Z i) (B i)) :
    volume.real (cover S (fun i => taggedTest A (Z i) (B i))) ≤
      (10 : ℝ) ^ (10 : ℕ) * A ^ (5 / 8 : ℝ) * (Real.log X) ^ 2 :=
  dc2_tagged_of_bound S Z B hA hlog (dc2_variance_at hA hVar) hcenter hgap hcap hfree

private theorem dc2_scale_and_log {X b A : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hb : b = 3 / 8 ∨ b = 8 / 15)
    (hA : A = X ^ (2 - b) ∨ A = (X ^ (2 - b)) ^ (13 / 8 : ℝ)) :
    X ≤ A ∧ Real.log (3 * A) ≤ 3 * Real.log X := by
  have hX12 : (10 : ℝ) ^ 12 ≤ X :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by decide : (12 : ℕ) ≤ 500)).trans hX
  have hX1 : 1 ≤ X := (by norm_num : (1 : ℝ) ≤ 10 ^ 12).trans hX12
  have hx : 0 < X := zero_lt_one.trans_le hX1
  have hXle : X ≤ A := by
    rcases hA with rfl | rfl
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1
        (by rcases hb with rfl | rfl <;> norm_num : (1 : ℝ) ≤ 2 - b)
    · rw [← Real.rpow_mul hx.le]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1
        (by rcases hb with rfl | rfl <;> norm_num : (1 : ℝ) ≤ (2 - b) * (13 / 8))
  have hAle : A ≤ X ^ (11 / 4 : ℝ) := by
    rcases hA with rfl | rfl
    · apply Real.rpow_le_rpow_of_exponent_le hX1
      rcases hb with rfl | rfl <;> norm_num
    · rw [← Real.rpow_mul hx.le]
      apply Real.rpow_le_rpow_of_exponent_le hX1
      rcases hb with rfl | rfl <;> norm_num
  have h3 : (3 : ℝ) ≤ X ^ (1 / 4 : ℝ) := calc
    (3 : ℝ) = ((3 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast (3 : ℝ) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
        show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (by positivity)
      ((by norm_num : (3 : ℝ) ^ (4 : ℕ) ≤ 10 ^ 12).trans hX12) (by norm_num)
  have hthreeA : 3 * A ≤ X ^ (3 : ℝ) := calc
    _ ≤ X ^ (1 / 4 : ℝ) * X ^ (11 / 4 : ℝ) := mul_le_mul h3 hAle
      (zero_le_one.trans (hX1.trans hXle)) (by positivity)
    _ = _ := by rw [← Real.rpow_add hx]; norm_num
  refine ⟨hXle, ?_⟩
  simpa only [Real.log_rpow hx] using Real.log_le_log
    (mul_pos (by norm_num : (0 : ℝ) < 3) (hx.trans_le hXle)) hthreeA

theorem dc2_scale_inputs {X b A : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hb : b = 3 / 8 ∨ b = 8 / 15)
    (hA : A = X ^ (2 - b) ∨ A = (X ^ (2 - b)) ^ (13 / 8 : ℝ)) :
    (10 : ℝ) ^ 12 ≤ A ∧ Real.log (3 * A) ≤ 3 * Real.log X :=
  let h := dc2_scale_and_log hX hb hA
  ⟨(pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by decide : (12 : ℕ) ≤ 500)).trans
    (hX.trans h.1), h.2⟩

theorem tagged_gap_inputs {A Z B : ℝ} (hA : (10 : ℝ) ^ 1000 ≤ A)
    (hZ : Z ∈ Set.Icc (A / 8) (2 * A))
    (hlo : Z ^ (389 / 1000 : ℝ) ≤ Z / B) (hhi : Z / B ≤ Z ^ (3 / 5 : ℝ)) :
    40 * testScale A ≤ Z / B ∧ Z / B ≤ A / 2 := by
  have hA12 : (10 : ℝ) ^ 12 ≤ A :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by decide : (12 : ℕ) ≤ 1000)).trans hA
  have hA0 : 0 < A := by norm_num at hA12; linarith only [hA12]
  have hA1 : 1 ≤ A := by norm_num at hA12; linarith only [hA12]
  have hZ0 : 0 < Z := (by positivity : 0 < A / 8).trans_le hZ.1
  have hZ300 : (10 : ℝ) ^ 300 ≤ Z := by
    have h : (10 : ℝ) ^ (300 : ℕ) * 8 ≤ A := calc
      _ ≤ (10 : ℝ) ^ (300 : ℕ) * (10 : ℝ) ^ (1 : ℕ) :=
        mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (10 : ℝ) ^ (301 : ℕ) := (pow_add _ _ _).symm
      _ ≤ (10 : ℝ) ^ (1000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
      _ ≤ _ := hA
    exact ((le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr h).trans hZ.1
  have hZ1 : 1 ≤ Z := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)).trans hZ300
  have hZroot : (1000 : ℝ) ≤ Z ^ (1 / 100 : ℝ) := calc
    _ = (((1000 : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ)) := by
      rw [← Real.rpow_natCast (1000 : ℝ) 100, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1000),
        show ((100 : ℕ) : ℝ) * (1 / 100) = 1 by norm_num, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (by positivity)
      (by rw [show (1000 : ℝ) = 10 ^ (3 : ℕ) by norm_num, ← pow_mul]; exact hZ300)
      (by norm_num)
  have hloT := (testScale_bounds hA0 hZ).1
  have hT0 : 0 < testScale A := by unfold testScale; positivity
  have hsmall : 4 ≤ A ^ (2 / 5 : ℝ) := calc
    (4 : ℝ) = ((4 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast (4 : ℝ) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
        show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one]
    _ ≤ A ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity)
      ((by norm_num : (4 : ℝ) ^ (4 : ℕ) ≤ 10 ^ 12).trans hA12) (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
  have htA : A ^ (3 / 5 : ℝ) * A ^ (2 / 5 : ℝ) = A := by
    rw [← Real.rpow_add hA0, show (3 / 5 : ℝ) + 2 / 5 = 1 by norm_num, Real.rpow_one]
  constructor
  · calc
      40 * testScale A ≤ (testScale A / 8) * 1000 := by linarith
      _ ≤ testScale Z * Z ^ (1 / 100 : ℝ) := mul_le_mul hloT hZroot (by norm_num) (by unfold testScale; positivity)
      _ = Z ^ ((3 / 8 : ℝ) + 1 / 100) := by unfold testScale; rw [Real.rpow_add hZ0]
      _ ≤ Z ^ (389 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num)
      _ ≤ _ := hlo
  · have h2 : (2 : ℝ) ^ (3 / 5 : ℝ) ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3 / 5 : ℝ) ≤ 1)
    calc
      _ ≤ Z ^ (3 / 5 : ℝ) := hhi
      _ ≤ (2 * A) ^ (3 / 5 : ℝ) := Real.rpow_le_rpow hZ0.le hZ.2 (by norm_num)
      _ = (2 : ℝ) ^ (3 / 5 : ℝ) * A ^ (3 / 5 : ℝ) := Real.mul_rpow (by norm_num) hA0.le
      _ ≤ 2 * A ^ (3 / 5 : ℝ) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ A / 2 := by
        have h := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ A ^ (3 / 5 : ℝ) by positivity)
        rw [htA] at h
        linarith

theorem tagged_scale_large {X b : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hb : b = 3 / 8 ∨ b = 8 / 15) : (10 : ℝ) ^ 1000 ≤ (X ^ (2 - b)) ^ (13 / 8 : ℝ) := by
  have hX1 : 1 ≤ X := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)).trans hX
  calc
    _ = ((10 : ℝ) ^ (500 : ℕ)) ^ (2 : ℕ) := pow_mul _ _ _
    _ ≤ X ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hX 2
    _ ≤ _ := by
      rw [← Real.rpow_natCast X 2, ← Real.rpow_mul (zero_le_one.trans hX1)]
      apply Real.rpow_le_rpow_of_exponent_le hX1
      rcases hb with rfl | rfl <;> norm_num

/-- Admissibility of the unchanged exceptional-set aperture under the
restricted variance bound. -/
theorem dc2_restricted_parameters {A : ℝ} (hA : (10 : ℝ)^500 ≤ A) :
    (10 : ℝ)^13 ≤ 3 * A ∧ 0 < shortRatio A ∧ shortRatio A ≤ 1 / (10 : ℝ)^13 ∧
      3 ≤ shortRatio A * (3 * A) := by
  have hA24 : (10 : ℝ)^24 ≤ A :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by decide : (24 : ℕ) ≤ 500)).trans hA
  have hA1 : 1 ≤ A := (by norm_num : (1 : ℝ) ≤ 10^24).trans hA24
  have hA0 : 0 < A := zero_lt_one.trans_le hA1
  have hroot : (10 : ℝ)^12 ≤ A ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    apply Real.le_sqrt_of_sq_le
    exact (by rw [← pow_mul]; exact hA24)
  have hquart : (100 : ℝ) ≤ A ^ (1 / 4 : ℝ) := calc
    _ = (((100 : ℝ)^4) ^ (1 / 4 : ℝ)) := by
      rw [← Real.rpow_natCast (100 : ℝ) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 100),
        show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (by positivity)
      ((by norm_num : (100 : ℝ)^4 ≤ 10^24).trans hA24) (by norm_num)
  have hT : (100 : ℝ) ≤ testScale A :=
    hquart.trans (Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num))
  have hR : (10 : ℝ)^11 ≤ A ^ (5 / 8 : ℝ) :=
    ((by norm_num : (10 : ℝ)^11 ≤ 10^12).trans hroot).trans
      (Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num))
  have hprod : testScale A * A ^ (5 / 8 : ℝ) = A := by
    unfold testScale
    rw [← Real.rpow_add hA0, show (3/8 : ℝ) + 5/8 = 1 by norm_num, Real.rpow_one]
  have hmul := mul_le_mul_of_nonneg_left hR (show 0 ≤ testScale A by unfold testScale; positivity)
  rw [hprod] at hmul
  refine ⟨by linarith only [hA24], by unfold shortRatio testScale; positivity, ?_, ?_⟩
  · unfold shortRatio
    apply (div_le_div_iff₀ (by positivity : 0 < 100*A) (by positivity : (0 : ℝ) < 10^13)).mpr
    linarith only [hmul]
  · have heq : shortRatio A * (3*A) = 3 * testScale A / 100 := by
      unfold shortRatio
      field_simp [hA0.ne']
    rw [heq]
    linarith only [hT]

private theorem dc2_restricted_bound {A : ℝ} (hA : (10 : ℝ)^500 ≤ A)
    (hVar : RestrictedVariance202) : Variance202At (3 * A) (shortRatio A) :=
  have ⟨h13, hδ, hδmax, hmass⟩ := dc2_restricted_parameters hA
  hVar _ _ h13 hδ hδmax hmass

theorem dc2_ordinary_at_scales_restricted {ι : Type*} (S : Finset ι) (center : ι → ℝ)
    {X b A : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X) (hb : b = 3 / 8 ∨ b = 8 / 15)
    (hScale : A = X ^ (2 - b) ∨ A = (X ^ (2 - b)) ^ (13 / 8 : ℝ))
    (hVar : RestrictedVariance202)
    (hcenter : ∀ i ∈ S, center i ∈ Set.Icc (A / 8) (2 * A))
    (hpoor : ∀ i ∈ S, PoorCenter (center i)) :
    volume.real (cover S (fun i => ordinaryTest A (center i))) ≤
      (10 : ℝ) ^ (10 : ℕ) * A ^ (5 / 8 : ℝ) * (Real.log X) ^ 2 := by
  obtain ⟨hl, hh⟩ := dc2_scale_inputs hX hb hScale
  exact dc2_ordinary_of_bound S center hl hh
    (dc2_restricted_bound (hX.trans (dc2_scale_and_log hX hb hScale).1) hVar) hcenter hpoor

theorem dc2_ordinary_at_scales {ι : Type*} (S : Finset ι) (center : ι → ℝ)
    {X b A : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X) (hb : b = 3 / 8 ∨ b = 8 / 15)
    (hScale : A = X ^ (2 - b) ∨ A = (X ^ (2 - b)) ^ (13 / 8 : ℝ))
    (hVar : PrimeOnlyVariance202)
    (hcenter : ∀ i ∈ S, center i ∈ Set.Icc (A / 8) (2 * A))
    (hpoor : ∀ i ∈ S, PoorCenter (center i)) :
    volume.real (cover S (fun i => ordinaryTest A (center i))) ≤
      (10 : ℝ) ^ (10 : ℕ) * A ^ (5 / 8 : ℝ) * (Real.log X) ^ 2 :=
  dc2_ordinary_at_scales_restricted S center hX hb hScale hVar.restrict hcenter hpoor

theorem dc2_tagged_at_V_restricted {ι : Type*} (S : Finset ι) (Z B : ι → ℝ)
    {X b A : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X) (hb : b = 3 / 8 ∨ b = 8 / 15)
    (hScale : A = (X ^ (2 - b)) ^ (13 / 8 : ℝ)) (hVar : RestrictedVariance202)
    (hcenter : ∀ i ∈ S, Z i ∈ Set.Icc (A / 8) (2 * A))
    (hlower : ∀ i ∈ S, (Z i) ^ (389 / 1000 : ℝ) ≤ Z i / B i)
    (hupper : ∀ i ∈ S, Z i / B i ≤ (Z i) ^ (3 / 5 : ℝ))
    (hfree : ∀ i ∈ S, ∀ p : ℕ, p.Prime → ¬ (p : ℝ) ∈ taggedTarget (Z i) (B i)) :
    volume.real (cover S (fun i => taggedTest A (Z i) (B i))) ≤
      (10 : ℝ) ^ (10 : ℕ) * A ^ (5 / 8 : ℝ) * (Real.log X) ^ 2 := by
  obtain ⟨hl, hh⟩ := dc2_scale_inputs hX hb (Or.inr hScale)
  have hlarge : (10 : ℝ) ^ 1000 ≤ A := by rw [hScale]; exact tagged_scale_large hX hb
  have hgap (i : ι) (hi : i ∈ S) :=
    tagged_gap_inputs hlarge (hcenter i hi) (hlower i hi) (hupper i hi)
  exact dc2_tagged_of_bound S Z B hl hh
    (dc2_restricted_bound (hX.trans (dc2_scale_and_log hX hb (Or.inr hScale)).1) hVar) hcenter
    (fun i hi => (hgap i hi).1) (fun i hi => (hgap i hi).2) hfree

theorem dc2_tagged_at_V {ι : Type*} (S : Finset ι) (Z B : ι → ℝ)
    {X b A : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X) (hb : b = 3 / 8 ∨ b = 8 / 15)
    (hScale : A = (X ^ (2 - b)) ^ (13 / 8 : ℝ)) (hVar : PrimeOnlyVariance202)
    (hcenter : ∀ i ∈ S, Z i ∈ Set.Icc (A / 8) (2 * A))
    (hlower : ∀ i ∈ S, (Z i) ^ (389 / 1000 : ℝ) ≤ Z i / B i)
    (hupper : ∀ i ∈ S, Z i / B i ≤ (Z i) ^ (3 / 5 : ℝ))
    (hfree : ∀ i ∈ S, ∀ p : ℕ, p.Prime → ¬ (p : ℝ) ∈ taggedTarget (Z i) (B i)) :
    volume.real (cover S (fun i => taggedTest A (Z i) (B i))) ≤
      (10 : ℝ) ^ (10 : ℕ) * A ^ (5 / 8 : ℝ) * (Real.log X) ^ 2 :=
  dc2_tagged_at_V_restricted S Z B hX hb hScale hVar.restrict hcenter hlower hupper hfree

#print axioms dc2_restricted_parameters
#print axioms theta_sub_eq_sum_interval
#print axioms dc2_of_pointwise
#print axioms ordinary_placement
#print axioms ordinary_mass_le
#print axioms dc2_ordinary
#print axioms tagged_placement
#print axioms tagged_mass_zero
#print axioms dc2_tagged
#print axioms dc2_scale_inputs
#print axioms tagged_gap_inputs
#print axioms tagged_scale_large
#print axioms dc2_ordinary_at_scales
#print axioms dc2_tagged_at_V

end DeficientExceptional
