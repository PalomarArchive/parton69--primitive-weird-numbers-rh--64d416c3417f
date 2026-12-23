module

public import DeficientCollision

@[expose] public section

/-!
# Labeled interval-union measure transfer after (DC4)

The index set is a finite family of labels, so incidence counts include
the diagonal and distinct labels with equal starts.
-/

namespace DeficientMeasure

open Finset MeasureTheory
open scoped ENNReal

noncomputable def ind (I : Set ℝ) : ℝ → ℝ :=
  I.indicator 1

noncomputable def multiplicity {ι : Type*} (A : Finset ι) (I : ι → Set ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ A, ind (I i) x

def cover {ι : Type*} (A : Finset ι) (I : ι → Set ℝ) : Set ℝ :=
  ⋃ i ∈ A, I i

noncomputable def orderedCount {ι : Type*} (A : Finset ι) (I : ι → Set ℝ) : ℝ := by
  classical
  exact ∑ i ∈ A, ∑ j ∈ A, if (I i ∩ I j).Nonempty then 1 else 0

private theorem ind_nonneg (I : Set ℝ) (x : ℝ) : 0 ≤ ind I x := by
  classical
  by_cases h : x ∈ I <;> simp [ind, h]

private theorem ind_integrable {I : Set ℝ} (hI : MeasurableSet I) (hn : volume I ≠ ∞) :
    Integrable (ind I) volume :=
  (memLp_one_iff_integrable).mp (memLp_indicator_const 1 hI.nullMeasurableSet (1 : ℝ) (Or.inr hn))

private theorem ind_integral {I : Set ℝ} (hI : MeasurableSet I) : (∫ x, ind I x) = volume.real I := by
  exact integral_indicator_one hI

private theorem ind_mul (I J : Set ℝ) (x : ℝ) :
    ind I x * ind J x = ind (I ∩ J) x := by
  classical
  by_cases hI : x ∈ I <;> by_cases hJ : x ∈ J <;> simp [ind, Set.mem_inter_iff, hI, hJ]

private theorem inter_finite {I J : Set ℝ} (hf : volume I ≠ ∞) : volume (I ∩ J) ≠ ∞ :=
  ((measure_mono Set.inter_subset_left).trans_lt hf.lt_top).ne

theorem integral_multiplicity {ι : Type*} (A : Finset ι) (I : ι → Set ℝ) (ell : ℝ)
    (hm : ∀ i ∈ A, MeasurableSet (I i)) (hf : ∀ i ∈ A, volume (I i) ≠ ∞)
    (hlen : ∀ i ∈ A, volume.real (I i) = ell) :
    (∫ x, multiplicity A I x) = (A.card : ℝ) * ell := by
  unfold multiplicity
  rw [integral_finsetSum A (fun i hi => ind_integrable (hm i hi) (hf i hi))]
  calc
    _ = ∑ _i ∈ A, ell := sum_congr rfl fun i hi => (ind_integral (hm i hi)).trans (hlen i hi)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem integral_sq_multiplicity {ι : Type*} (A : Finset ι) (I : ι → Set ℝ)
    (hm : ∀ i ∈ A, MeasurableSet (I i)) (hf : ∀ i ∈ A, volume (I i) ≠ ∞) :
    (∫ x, multiplicity A I x ^ 2) = ∑ i ∈ A, ∑ j ∈ A, volume.real (I i ∩ I j) := by
  have hpoint (x : ℝ) : multiplicity A I x ^ 2 =
      ∑ i ∈ A, ∑ j ∈ A, ind (I i ∩ I j) x := by
    simp only [multiplicity, pow_two]
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => ind_mul (I i) (I j) x
  simp_rw [hpoint]
  rw [integral_finsetSum A (fun i hi => integrable_finsetSum A
    (fun j hj => ind_integrable ((hm i hi).inter (hm j hj)) (inter_finite (hf i hi))))]
  refine sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum A (fun j hj =>
    ind_integrable ((hm i hi).inter (hm j hj)) (inter_finite (hf i hi)))]
  exact sum_congr rfl fun j hj => ind_integral ((hm i hi).inter (hm j hj))

theorem integral_sq_le_orderedCount {ι : Type*} (A : Finset ι) (I : ι → Set ℝ) (ell : ℝ)
    (hm : ∀ i ∈ A, MeasurableSet (I i)) (hf : ∀ i ∈ A, volume (I i) ≠ ∞)
    (hlen : ∀ i ∈ A, volume.real (I i) = ell) :
    (∫ x, multiplicity A I x ^ 2) ≤ ell * orderedCount A I := by
  classical
  rw [integral_sq_multiplicity A I hm hf, orderedCount, mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  by_cases h : (I i ∩ I j).Nonempty
  · rw [if_pos h, mul_one, ← hlen i hi]
    exact measureReal_mono Set.inter_subset_left (hf i hi)
  · rw [if_neg h, mul_zero, Set.not_nonempty_iff_eq_empty.mp h, measureReal_empty]

theorem cauchy_multiplicity {ι : Type*} (A : Finset ι) (I : ι → Set ℝ)
    (hm : ∀ i ∈ A, MeasurableSet (I i)) (hf : ∀ i ∈ A, volume (I i) ≠ ∞) :
    (∫ x, multiplicity A I x) ^ 2 ≤ volume.real (cover A I) * (∫ x, multiplicity A I x ^ 2) := by
  let g := ind (cover A I)
  let f := multiplicity A I
  have hM : MeasurableSet (cover A I) :=
    MeasurableSet.biUnion A.finite_toSet.countable (fun i hi => hm i hi)
  have hF : volume (cover A I) ≠ ∞ :=
    ((measure_biUnion_finset_le A I).trans_lt (ENNReal.sum_lt_top.mpr (fun i hi => (hf i hi).lt_top))).ne
  have hfn (x : ℝ) : 0 ≤ f x := sum_nonneg fun i _ => ind_nonneg (I i) x
  have hgn (x : ℝ) : 0 ≤ g x := ind_nonneg (cover A I) x
  have hf2 : MemLp f 2 volume := memLp_finsetSum A
    (fun i hi => memLp_indicator_const 2 (hm i hi).nullMeasurableSet (1 : ℝ) (Or.inr (hf i hi)))
  have hg2 : MemLp g 2 volume := memLp_indicator_const 2 hM.nullMeasurableSet 1 (Or.inr hF)
  have hfg : (fun x => f x * g x) = f := by
    funext x
    by_cases hx : x ∈ cover A I
    · simp [g, ind, hx]
    · have hzero : f x = 0 := by
        apply sum_eq_zero
        intro i hi
        have hnot : x ∉ I i := by
          intro hxi
          exact hx (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hxi⟩⟩)
        simp [ind, hnot]
      rw [hzero, zero_mul]
  have hgsq : (fun x => g x ^ 2) = g := by
    funext x
    by_cases hx : x ∈ cover A I <;> simp [g, ind, hx]
  have hgp : (∫ x, g x) = volume.real (cover A I) := ind_integral hM
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume)
    (Real.holderConjugate_iff.mpr (by norm_num : (1 : ℝ) < 2 ∧ (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1))
    (Filter.Eventually.of_forall hfn) (Filter.Eventually.of_forall hgn)
    (by simpa using hf2) (by simpa using hg2)
  simp only [Real.rpow_two, hfg, hgsq, hgp, ← Real.sqrt_eq_rpow] at hCS
  have hfint : 0 ≤ ∫ x, f x := integral_nonneg hfn
  have hsq := pow_le_pow_left₀ hfint hCS 2
  rw [mul_pow, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),
    Real.sq_sqrt (measureReal_nonneg (μ := volume))] at hsq
  simpa only [f, mul_comm] using hsq

/-- The product form also covers an empty label family and needs no
division by the union measure or by a moment. -/
theorem cover_bound {ι : Type*} (A : Finset ι) (I : ι → Set ℝ) (ell : ℝ)
    (hm : ∀ i ∈ A, MeasurableSet (I i)) (hf : ∀ i ∈ A, volume (I i) ≠ ∞)
    (hlen : ∀ i ∈ A, volume.real (I i) = ell) :
    ((A.card : ℝ) * ell) ^ 2 ≤ volume.real (cover A I) * (ell * orderedCount A I) := by
  rw [← integral_multiplicity A I ell hm hf hlen]
  exact (cauchy_multiplicity A I hm hf).trans
    (mul_le_mul_of_nonneg_left (integral_sq_le_orderedCount A I ell hm hf hlen) measureReal_nonneg)

open DeficientCollision DeficientOverlap

noncomputable def indexedInterval (X b : ℝ) (start : ℤ → ℤ → ℝ)
    (i : Σ _p : ℤ, ℤ) := testInterval X b (start i.1 i.2)

noncomputable def testCover (X b : ℝ) (P : Finset ℤ) (labels : ℤ → Finset ℤ)
    (start : ℤ → ℤ → ℝ) : Set ℝ :=
  cover (P.sigma labels) (indexedInterval X b start)

private theorem orderedCount_eq_rows (X b : ℝ) (P : Finset ℤ) (labels : ℤ → Finset ℤ)
    (start : ℤ → ℤ → ℝ) :
    orderedCount (P.sigma labels) (indexedInterval X b start) =
      ∑ p ∈ P, ∑ q ∈ P, ((intervalRows X b labels start p q).card : ℝ) := by
  classical
  simp only [orderedCount, sum_sigma, indexedInterval]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_product']
  unfold intervalRows
  simp only [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : (testInterval X b (start p z.1) ∩ testInterval X b (start q z.2)).Nonempty <;> simp [h]

noncomputable def measureScaleU (X b : ℝ) := X ^ (2 - b)
noncomputable def measureScaleV (X b : ℝ) := (measureScaleU X b) ^ (13 / 8 : ℝ)
noncomputable def measureTestWidth (X b : ℝ) := (measureScaleV X b) ^ (3 / 8 : ℝ) / 100

private theorem testCover_bound (X b : ℝ) (P : Finset ℤ) (labels : ℤ → Finset ℤ)
    (start : ℤ → ℤ → ℝ) (hx : 0 < X) :
    (((P.sigma labels).card : ℝ) * measureTestWidth X b) ^ 2 ≤
      volume.real (testCover X b P labels start) *
        (measureTestWidth X b * ∑ p ∈ P, ∑ q ∈ P, ((intervalRows X b labels start p q).card : ℝ)) := by
  have hlen : 0 < measureTestWidth X b := by unfold measureTestWidth measureScaleV measureScaleU; positivity
  unfold testCover
  rw [← orderedCount_eq_rows]
  apply cover_bound
  · intro i _
    exact measurableSet_Icc
  · intro i _
    exact Real.volume_Icc.trans_ne ENNReal.ofReal_ne_top
  · intro i _
    change volume.real (Set.Icc (start i.1 i.2) (start i.1 i.2 + measureTestWidth X b)) = measureTestWidth X b
    rw [Real.volume_real_Icc_of_le (by linarith), add_sub_cancel_left]

noncomputable def lowerCount (X b : ℝ) :=
  (1 / (10 : ℝ) ^ (10 : ℕ)) * X ^ b * (measureScaleU X b) ^ (3 / 8 : ℝ) / (Real.log X) ^ 2

noncomputable def lowerCover (X b : ℝ) :=
  (1 / (10 : ℝ) ^ (30 : ℕ)) * (measureScaleV X b) ^ (3 / 8 : ℝ) * X ^ (b / 2) *
    (measureScaleU X b) ^ (3 / 8 : ℝ) / (Real.log X) ^ 4

noncomputable def dc2Allowance (X b : ℝ) :=
  (10 : ℝ) ^ (10 : ℕ) * (measureScaleV X b) ^ (5 / 8 : ℝ) * (Real.log X) ^ 2

private theorem x_gt_one {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X) : 1 < X := by
  have h : (10 : ℝ) ≤ 10 ^ 500 := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by decide : (1 : ℕ) ≤ 500)
  exact (by norm_num : (1 : ℝ) < 10).trans_le (h.trans hX)

/-- Applying the exact ordered count, with both generation bands and the
placement implication left as hypotheses. -/
theorem dc4_cover_lower (P : Finset ℤ) (labels : ℤ → Finset ℤ)
    (start : ℤ → ℤ → ℝ) {X b : ℝ}
    (hX : (10 : ℝ) ^ 500 ≤ X) (hb : b = 3 / 8 ∨ b = 8 / 15)
    (hP : ∀ p ∈ P, X + X ^ b ≤ (p : ℝ) ∧ (p : ℝ) ≤ X + 2 * X ^ b)
    (hinner : ∀ p ∈ P, ∀ v ∈ labels p,
      threshold X p + threshold X p ^ (3 / 8 : ℝ) ≤ (v : ℝ) ∧
      (v : ℝ) ≤ threshold X p + 2 * threshold X p ^ (3 / 8 : ℝ))
    (hplacement : ∀ p ∈ P, ∀ q ∈ P, ∀ v ∈ labels p, ∀ w ∈ labels q,
      (testInterval X b (start p v) ∩ testInterval X b (start q w)).Nonempty →
        |threshold (threshold X p) v - threshold (threshold X q) w| ≤ X ^ (2 - b))
    (hcount : lowerCount X b ≤ ((P.sigma labels).card : ℝ)) :
    lowerCover X b ≤ volume.real (testCover X b P labels start) := by
  let W := (measureScaleU X b) ^ (3 / 8 : ℝ)
  let Vt := (measureScaleV X b) ^ (3 / 8 : ℝ)
  let ell := measureTestWidth X b
  let K := (10 : ℝ) ^ (8 : ℕ) * X ^ (3 * b / 2) * W
  have hx := x_gt_one hX
  have hx0 : 0 < X := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  have hW : 0 < W := by unfold W measureScaleU; positivity
  have hVt : 0 < Vt := by unfold Vt measureScaleV measureScaleU; positivity
  have hell : 0 < ell := by change 0 < Vt / 100; positivity
  have hK : 0 < K := by unfold K; positivity
  have hDC4 : (∑ p ∈ P, ∑ q ∈ P, ((intervalRows X b labels start p q).card : ℝ)) ≤ K := by
    have h := dc4_intervals P labels start hX hb hP hinner hplacement
    norm_num [K, W, measureScaleU]
    exact h
  have hmeas := testCover_bound X b P labels start hx0
  have hmass : (lowerCount X b * ell) ^ 2 ≤ volume.real (testCover X b P labels start) * (ell * K) :=
    ((pow_le_pow_left₀ (by unfold lowerCount; change 0 ≤
      ((1 / (10 : ℝ) ^ (10 : ℕ)) * X ^ b * W / (Real.log X) ^ 2) * ell; positivity)
      (mul_le_mul_of_nonneg_right hcount hell.le) 2).trans hmeas).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDC4 hell.le) measureReal_nonneg)
  have hexp : (X ^ b) ^ (2 : ℕ) = X ^ (b / 2) * X ^ (3 * b / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    congr 1
    push_cast
    ring
  have hId : (lowerCount X b * ell) ^ 2 = lowerCover X b * (ell * K) := by
    change (((1 / (10 : ℝ) ^ (10 : ℕ)) * X ^ b * W / (Real.log X) ^ 2) * (Vt / 100)) ^ 2 =
      ((1 / (10 : ℝ) ^ (30 : ℕ)) * Vt * X ^ (b / 2) * W / (Real.log X) ^ 4) *
        ((Vt / 100) * ((10 : ℝ) ^ (8 : ℕ) * X ^ (3 * b / 2) * W))
    calc
      _ = ((1 / (10 : ℝ) ^ (20 : ℕ)) * (Vt / 100) ^ 2 * W ^ 2 / (Real.log X) ^ 4) * (X ^ b) ^ 2 := by
        field_simp [hlog.ne']
      _ = _ := by rw [hexp]; ring
  rw [hId] at hmass
  exact le_of_mul_le_mul_right hmass (mul_pos hell hK)

private theorem log_budget {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X) :
    (10 : ℝ) ^ (40 : ℕ) * (Real.log X) ^ 6 < X ^ (35 / 256 : ℝ) := by
  have hx := x_gt_one hX
  have hx0 : 0 < X := zero_lt_one.trans hx
  let A := X ^ (1 / 512 : ℝ)
  have hA : 0 < A := by unfold A; positivity
  have hlog := Real.log_le_sub_one_of_pos hA
  change Real.log (X ^ (1 / 512 : ℝ)) ≤ A - 1 at hlog
  rw [Real.log_rpow hx0] at hlog
  have hlog' : Real.log X ≤ 512 * A := by linarith only [hlog]
  have hbig : (10 : ℝ) ^ (60 : ℕ) ≤ X ^ (1 / 8 : ℝ) := by
    calc
      _ = (((10 : ℝ) ^ (60 : ℕ)) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_natCast ((10 : ℝ) ^ (60 : ℕ)) 8,
          ← Real.rpow_mul (by positivity), show ((8 : ℕ) : ℝ) * (1 / 8) = 1 by norm_num,
          Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity)
        ((show (((10 : ℝ) ^ (60 : ℕ)) ^ (8 : ℕ)) ≤ 10 ^ 500 by
          rw [← pow_mul]
          exact pow_le_pow_right₀ (by norm_num) (by decide)).trans hX) (by norm_num)
  have hcoeff : (10 : ℝ) ^ (40 : ℕ) * (512 : ℝ) ^ (6 : ℕ) < 10 ^ 60 := calc
    _ < (10 : ℝ) ^ (40 : ℕ) * (10 : ℝ) ^ (17 : ℕ) := by
      apply mul_lt_mul_of_pos_left (by norm_num) (by positivity)
    _ = (10 : ℝ) ^ (57 : ℕ) := (pow_add _ _ _).symm
    _ < _ := pow_lt_pow_right₀ (by norm_num) (by decide)
  calc
    _ ≤ (10 : ℝ) ^ (40 : ℕ) * (512 * A) ^ (6 : ℕ) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hx.le) hlog' 6) (by positivity)
    _ = ((10 : ℝ) ^ (40 : ℕ) * (512 : ℝ) ^ (6 : ℕ)) * A ^ (6 : ℕ) := by ring
    _ < (10 : ℝ) ^ (60 : ℕ) * A ^ (6 : ℕ) := mul_lt_mul_of_pos_right hcoeff (by positivity)
    _ ≤ X ^ (1 / 8 : ℝ) * A ^ (6 : ℕ) := mul_le_mul_of_nonneg_right hbig (by positivity)
    _ = _ := by
      dsimp only [A]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
      congr 1
      norm_num

theorem dc2_allowance_lt_lowerCover {X b : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hb : b = 3 / 8 ∨ b = 8 / 15) : dc2Allowance X b < lowerCover X b := by
  have hx := x_gt_one hX
  have hx0 : 0 < X := zero_lt_one.trans hx
  let U := measureScaleU X b
  let V := measureScaleV X b
  let L := Real.log X
  have hL : 0 < L := Real.log_pos hx
  have hV : 0 < V := by unfold V measureScaleV measureScaleU; positivity
  have hstrict : (10 : ℝ) ^ (40 : ℕ) * L ^ 6 < X ^ (b / 2 - (2 - b) / 32) :=
    (log_budget hX).trans_le (Real.rpow_le_rpow_of_exponent_le hx.le
      (by rcases hb with rfl | rfl <;> norm_num))
  have hfact : X ^ (b / 2 - (2 - b) / 32) * V ^ (1 / 4 : ℝ) =
      X ^ (b / 2) * U ^ (3 / 8 : ℝ) := by
    dsimp only [V, U, measureScaleV, measureScaleU]
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul hx0.le,
      ← Real.rpow_add hx0, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    congr 1
    ring
  have hscaled := mul_lt_mul_of_pos_right hstrict (show 0 < V ^ (1 / 4 : ℝ) by positivity)
  rw [hfact] at hscaled
  have hVS : V ^ (1 / 4 : ℝ) * V ^ (3 / 8 : ℝ) = V ^ (5 / 8 : ℝ) := by
    rw [← Real.rpow_add hV]
    norm_num
  have hbig : (10 : ℝ) ^ (40 : ℕ) * V ^ (5 / 8 : ℝ) * L ^ 6 <
      V ^ (3 / 8 : ℝ) * X ^ (b / 2) * U ^ (3 / 8 : ℝ) := calc
    _ = ((10 : ℝ) ^ (40 : ℕ) * L ^ 6 * V ^ (1 / 4 : ℝ)) * V ^ (3 / 8 : ℝ) := by
      rw [← hVS]; ring
    _ < (X ^ (b / 2) * U ^ (3 / 8 : ℝ)) * V ^ (3 / 8 : ℝ) :=
      mul_lt_mul_of_pos_right hscaled (by positivity)
    _ = _ := by ring
  change (10 : ℝ) ^ (10 : ℕ) * V ^ (5 / 8 : ℝ) * L ^ 2 <
    (1 / (10 : ℝ) ^ (30 : ℕ)) * V ^ (3 / 8 : ℝ) * X ^ (b / 2) * U ^ (3 / 8 : ℝ) / L ^ 4
  apply (lt_div_iff₀ (by positivity : 0 < L ^ 4)).2
  calc
    _ = (1 / (10 : ℝ) ^ (30 : ℕ)) * ((10 : ℝ) ^ (40 : ℕ) * V ^ (5 / 8 : ℝ) * L ^ 6) := by ring
    _ < (1 / (10 : ℝ) ^ (30 : ℕ)) * (V ^ (3 / 8 : ℝ) * X ^ (b / 2) * U ^ (3 / 8 : ℝ)) :=
      mul_lt_mul_of_pos_left hbig (by positivity)
    _ = _ := by ring

theorem dc2_contradiction {X b covered : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hb : b = 3 / 8 ∨ b = 8 / 15) (hlower : lowerCover X b ≤ covered)
    (hupper : covered ≤ dc2Allowance X b) : False :=
  (not_lt_of_ge (hlower.trans hupper)) (dc2_allowance_lt_lowerCover hX hb)

#print axioms integral_multiplicity
#print axioms integral_sq_multiplicity
#print axioms integral_sq_le_orderedCount
#print axioms cauchy_multiplicity
#print axioms dc4_cover_lower
#print axioms dc2_contradiction

end DeficientMeasure
