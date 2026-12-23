module

public import DeficientTagged
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
The actual parity-product tags in (DC7), with the audited finite entrance
logarithms as inputs. Entrants are numbered from one.
-/

namespace DeficientTagRatios

open Finset DeficientOverlap DeficientContinuation DeficientTagged DeficientExceptional

local notation "log10" => Real.logb (10 : ℝ)
noncomputable abbrev ell (p : ℕ → ℕ) (i : ℕ) := log10 (p i : ℝ)
noncomputable abbrev d (X : ℕ → ℝ) (i : ℕ) := log10 (X i)
noncomputable def exponent (i : ℕ) : ℝ := if i = 6 then 8 / 15 else t

def InBand (X p b : ℝ) : Prop := X + X ^ b ≤ p ∧ p ≤ X + 2 * X ^ b

/-- Only the first five entrants and the starting threshold are inputs here.
The later logarithmic base inequalities follow from the exact bands. -/
def Entrance (p : ℕ → ℕ) (X : ℕ → ℝ) : Prop :=
  (10 : ℝ) ^ 502 < X 5 ∧ X 5 < (10 : ℝ) ^ 503 ∧
  17 < ell p 1 ∧ ell p 1 < 18 ∧
  33 < ell p 2 ∧ ell p 2 < 34 ∧
  64 < ell p 3 ∧ ell p 3 < 65 ∧
  126 < ell p 4 ∧ ell p 4 < 127 ∧
  252 < ell p 5 ∧ ell p 5 < 253

structure Prefix (p : ℕ → ℕ) (X : ℕ → ℝ) (N : ℕ) : Prop where
  prime : ∀ i, 1 ≤ i → i ≤ N → (p i).Prime
  step : ∀ i, 6 ≤ i → i ≤ N →
    InBand (X (i-1)) (p i) (exponent i) ∧ X i = threshold (X (i-1)) (p i)

noncomputable def tag (p : ℕ → ℕ) (i : ℕ) : ℝ :=
  ∏ j ∈ range (i-1), if 0 < j ∧ j % 2 = i % 2 then (p j : ℝ) else 1

noncomputable abbrev h (p : ℕ → ℕ) (i : ℕ) := log10 (tag p i)

private theorem log_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log10 x ≤ log10 y :=
  Real.logb_le_logb_of_le (by norm_num) hx hxy

private theorem log_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) : log10 x < log10 y :=
  Real.logb_lt_logb (by norm_num) hx hxy

private theorem log_ten_pow (k : ℕ) : log10 ((10 : ℝ)^k) = k := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private theorem log_two_lt : log10 2 < 10 / 33 := by
  have hh := log_lt (x := (2 : ℝ)^33) (y := (10 : ℝ)^10) (by positivity) (by norm_num)
  rw [Real.logb_pow, log_ten_pow] at hh
  norm_num at hh
  linarith only [hh]

theorem log_upper_lt : log10 (101 / 100) < 1 / 100 := by
  have hh := log_lt (x := (101 / 100 : ℝ)^100) (y := 10) (by positivity) (by norm_num)
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hh
  norm_num at hh
  linarith only [hh]

theorem exponent_cases (i : ℕ) : exponent i = t ∨ exponent i = 8 / 15 := by
  unfold exponent
  split_ifs <;> simp

private theorem pow_large {X : ℝ} (hX : (10 : ℝ)^12 ≤ X) :
    (1000 : ℝ) ≤ X ^ (1 / 4 : ℝ) := calc
  _ = ((1000 : ℝ)^4) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast (1000 : ℝ) 4, ← Real.rpow_mul (by norm_num),
      show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one]
  _ ≤ _ := Real.rpow_le_rpow (by positivity)
    ((by norm_num : (1000 : ℝ)^4 ≤ (10 : ℝ)^12).trans hX) (by norm_num)

private theorem large_pos {X : ℝ} (hX : (10 : ℝ)^12 ≤ X) : 1 < X :=
  (by norm_num : (1 : ℝ) < 10 ^ 12).trans_le hX

private theorem aux_pow {X : ℝ} (hx : 0 < X) (c : ℝ) :
    X ^ c * X ^ (1-c) = X := by
  rw [← Real.rpow_add hx, show c + (1-c) = 1 by ring, Real.rpow_one]

private theorem threshold_growth {X p b : ℝ} (hX : (10 : ℝ)^12 ≤ X)
    (hb : b = t ∨ b = 8 / 15) (hp : InBand X p b) : X ≤ threshold X p := by
  have hx1 := large_pos hX
  have hx : 0 < X := zero_lt_one.trans hx1
  have hex : (5 / 4 : ℝ) ≤ 2 - b := by rcases hb with rfl | rfl <;> norm_num
  have hscale : X ^ (5 / 4 : ℝ) ≤ scaleU X b :=
    Real.rpow_le_rpow_of_exponent_le hx1.le hex
  have hfactor : X ^ (5 / 4 : ℝ) = X * X ^ (1 / 4 : ℝ) := by
    rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add hx, Real.rpow_one]
  have hmul := mul_le_mul_of_nonneg_left (pow_large hX) hx.le
  have hl := (threshold_range hX hb hp.1 hp.2).1
  rw [hfactor] at hscale
  linarith only [hscale, hmul, hl, hx]

theorem band_log {X p b : ℝ} (hX : (10 : ℝ)^12 ≤ X)
    (hb : b = t ∨ b = 8 / 15) (hp : InBand X p b) :
    0 < log10 p - log10 X ∧ log10 p - log10 X < 1 / 100 := by
  have hx1 := large_pos hX
  have hx : 0 < X := zero_lt_one.trans hx1
  have hb' : b ≤ (3 / 4 : ℝ) := by rcases hb with rfl | rfl <;> norm_num
  have h0 : 0 < X ^ b := Real.rpow_pos_of_pos hx _
  have hXp : X < p := by linarith only [hp.1, h0]
  have hp0 := hx.trans hXp
  have hstep : X ^ b ≤ X ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le hb'
  have hprod : X ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ) = X := by
    simpa only [show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num] using aux_pow hx (3/4)
  have hmul := mul_le_mul_of_nonneg_left (pow_large hX)
    (show 0 ≤ X ^ (3 / 4 : ℝ) by positivity)
  rw [hprod] at hmul
  have hscale : p ≤ (101 / 100) * X := by linarith only [hx, hp.2, hstep, hmul]
  have hlog := log_le hp0 hscale
  rw [Real.logb_mul (by norm_num) hx.ne'] at hlog
  exact ⟨by linarith only [log_lt hx hXp], by linarith only [hlog, log_upper_lt]⟩

theorem threshold_log {X p b : ℝ} (hX : (10 : ℝ)^12 ≤ X)
    (hb : b = t ∨ b = 8 / 15) (hp : InBand X p b) :
    (2-b) * log10 X - 10 / 33 < log10 (threshold X p) ∧
    log10 (threshold X p) < (2-b) * log10 X + 1 / 100 := by
  have hx : 0 < X := zero_lt_one.trans (large_pos hX)
  have hu : 0 < scaleU X b := Real.rpow_pos_of_pos hx _
  obtain ⟨hl, hh⟩ := threshold_range hX hb hp.1 hp.2
  have hyl := log_le (by positivity : 0 < scaleU X b / 2) hl
  have hhi : threshold X p ≤ (101/100) * scaleU X b := calc
    _ ≤ 101 * scaleU X b / 100 := hh
    _ = _ := by ring
  have hyh := log_le (hx.trans_le (threshold_growth hX hb hp)) hhi
  rw [Real.logb_div hu.ne' (by norm_num)] at hyl
  rw [Real.logb_mul (by norm_num) hu.ne'] at hyh
  have heq : log10 (scaleU X b) = (2-b)*log10 X := Real.logb_rpow_eq_mul_logb_of_pos hx
  rw [heq] at hyl hyh
  exact ⟨by linarith only [hyl, log_two_lt], by linarith only [hyh, log_upper_lt]⟩

theorem entrance_threshold_le {p : ℕ → ℕ} {X : ℕ → ℝ} {N i : ℕ}
    (hE : Entrance p X) (hP : Prefix p X N) (hi : 5 ≤ i) (hiN : i ≤ N) : X 5 ≤ X i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hz : i = 5
    · rw [hz]
    have h5i : 6 ≤ i := by omega
    obtain ⟨hw, heq⟩ := hP.step i h5i hiN
    have hold := ih (i-1) (by omega) (by omega) (by omega)
    have hbig : (10 : ℝ)^12 ≤ X (i-1) :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by decide : 12 ≤ (502 : ℕ))).trans
        (hE.1.le.trans hold)
    rw [heq]
    exact hold.trans (threshold_growth hbig (exponent_cases i) hw)

theorem size_on_prefix {p : ℕ → ℕ} {X : ℕ → ℝ} {N i : ℕ}
    (hE : Entrance p X) (hP : Prefix p X N) (hi : 5 ≤ i) (hiN : i ≤ N) :
    (10 : ℝ)^12 ≤ X i :=
  (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by decide : 12 ≤ (502 : ℕ))).trans
    (hE.1.le.trans (entrance_threshold_le hE hP hi hiN))

theorem tag_pos {p : ℕ → ℕ} {X : ℕ → ℝ} {N i : ℕ}
    (hP : Prefix p X N) (hi : i ≤ N+1) : 0 < tag p i := by
  unfold tag
  apply prod_pos
  intro j hj
  split_ifs with hchoice
  · have hjlt := mem_range.mp hj
    exact_mod_cast (hP.prime j (by omega) (by omega)).pos
  · norm_num

theorem tag_step (p : ℕ → ℕ) {i : ℕ} (hi : 1 ≤ i) :
    tag p (i+2) = tag p i * (p i : ℝ) := by
  unfold tag
  rw [show i+2-1 = i+1 by omega, prod_range_succ]
  have hpar : (i+2) % 2 = i % 2 := by omega
  rw [hpar, if_pos ⟨by omega, rfl⟩]
  congr 1
  have hnot : ¬ (0 < i-1 ∧ (i-1)%2 = i%2) := by omega
  simpa only [show (i-1)+1 = i by omega, if_neg hnot, mul_one] using
    prod_range_succ (fun j => if 0 < j ∧ j%2=i%2 then (p j : ℝ) else 1) (i-1)

theorem log_tag_step {p : ℕ → ℕ} {X : ℕ → ℝ} {N i : ℕ}
    (hP : Prefix p X N) (hi : 1 ≤ i) (hiN : i ≤ N) :
    h p (i+2) = h p i + ell p i := by
  change log10 (tag p (i+2)) = _
  rw [tag_step p hi, Real.logb_mul (tag_pos hP (by omega : i ≤ N+1)).ne']
  exact_mod_cast (hP.prime i hi hiN).ne_zero

private theorem log_tag_sum {p : ℕ → ℕ} {X : ℕ → ℝ} {N i : ℕ}
    (hP : Prefix p X N) (hi : i ≤ N+1) :
    h p i = ∑ j ∈ range (i-1), if 0 < j ∧ j%2=i%2 then ell p j else 0 := by
  unfold h tag
  rw [Real.logb_prod]
  · apply sum_congr rfl
    intro j _
    split_ifs <;> simp
  · intro j hj
    split_ifs with hchoice
    · have hlt := mem_range.mp hj
      exact_mod_cast (hP.prime j (by omega) (by omega)).ne_zero
    · norm_num

theorem d5_bounds {p : ℕ → ℕ} {X : ℕ → ℝ} (hE : Entrance p X) :
    502 < d X 5 ∧ d X 5 < 503 := by
  constructor
  · have hh := log_lt (by positivity : 0 < (10 : ℝ)^502) hE.1
    rw [log_ten_pow] at hh
    norm_num at hh
    exact hh
  · have hp := (by positivity : 0 < (10 : ℝ)^502).trans hE.1
    have hh := log_lt hp hE.2.1
    rw [log_ten_pow] at hh
    norm_num at hh
    exact hh

theorem entrance_parities {p : ℕ → ℕ} {X : ℕ → ℝ} {N : ℕ}
    (hE : Entrance p X) (hP : Prefix p X N) (hN : 7 ≤ N) :
    (333 < h p 7 ∧ h p 7 < 336 ∧ 735 < d X 6 ∧ d X 6 < 740) ∧
    (661 < h p 8 ∧ h p 8 < 665 ∧ 1193 < d X 7 ∧ d X 7 < 1204) := by
  obtain ⟨h5lo, h5hi⟩ := d5_bounds hE
  obtain ⟨hw6, heq6⟩ := hP.step 6 (by omega) (by omega)
  obtain ⟨hw7, heq7⟩ := hP.step 7 (by omega) (by omega)
  have hsize5 := size_on_prefix hE hP (by omega : 5 ≤ 5) (by omega : 5 ≤ N)
  have hsize6 := size_on_prefix hE hP (by omega : 5 ≤ 6) (by omega : 6 ≤ N)
  obtain ⟨hd6lo, hd6hi⟩ := threshold_log hsize5 (exponent_cases 6) hw6
  obtain ⟨hd7lo, hd7hi⟩ := threshold_log hsize6 (exponent_cases 7) hw7
  obtain ⟨hp6lo, hp6hi⟩ := band_log hsize5 (exponent_cases 6) hw6
  rw [← heq6] at hd6lo hd6hi
  rw [← heq7] at hd7lo hd7hi
  change (2 - (8/15 : ℝ)) * d X 5 - 10/33 < d X 6 at hd6lo
  change d X 6 < (2 - (8/15 : ℝ)) * d X 5 + 1/100 at hd6hi
  change (2 - t) * d X 6 - 10/33 < d X 7 at hd7lo
  change d X 7 < (2 - t) * d X 6 + 1/100 at hd7hi
  have hsum7 := log_tag_sum hP (by omega : 7 ≤ N+1)
  have hsum8 := log_tag_sum hP (by omega : 8 ≤ N+1)
  norm_num [Finset.sum_range_succ] at hsum7 hsum8
  obtain ⟨_, _, h1l, h1h, h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h⟩ := hE
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · linarith only [hsum7, h1l, h3l, h5l]
  · linarith only [hsum7, h1h, h3h, h5h]
  · linarith only [hd6lo, h5lo]
  · linarith only [hd6hi, h5hi]
  · linarith only [hsum8, h2l, h4l, hp6lo, h5lo]
  · linarith only [hsum8, h2h, h4h, hp6hi, h5hi]
  · linarith only [hd7lo, hd6lo, h5lo]
  · linarith only [hd7hi, hd6hi, h5hi]

theorem ordinary_log_steps {p : ℕ → ℕ} {X : ℕ → ℝ} {N i : ℕ}
    (hE : Entrance p X) (hP : Prefix p X N) (hi : 7 ≤ i) (hiN : i+1 ≤ N) :
    0 < ell p i - d X (i-1) ∧ ell p i - d X (i-1) < 1/100 ∧
      |d X (i+1) - a^2 * d X (i-1)| < 4/5 := by
  have hsz := size_on_prefix hE hP (by omega : 5 ≤ i-1) (by omega : i-1 ≤ N)
  have hsz' := size_on_prefix hE hP (by omega : 5 ≤ i) (by omega : i ≤ N)
  obtain ⟨hw, heq⟩ := hP.step i (by omega) (by omega)
  obtain ⟨hw', heq'⟩ := hP.step (i+1) (by omega) hiN
  rw [show exponent i = t by simp [exponent, show i ≠ 6 by omega]] at hw
  rw [show exponent (i+1) = t by simp [exponent, show i+1 ≠ 6 by omega],
      show i+1-1 = i by omega] at hw'
  have hp := band_log hsz (Or.inl rfl) hw
  obtain ⟨hl, hh⟩ := threshold_log hsz (Or.inl rfl) hw
  obtain ⟨hl', hh'⟩ := threshold_log hsz' (Or.inl rfl) hw'
  rw [← heq] at hl hh
  rw [show i+1-1 = i by omega] at heq'
  rw [← heq'] at hl' hh'
  refine ⟨hp.1, hp.2, abs_lt.mpr ⟨?_, ?_⟩⟩
  · linarith only [hl, hl']
  · linarith only [hh, hh']

private theorem invariant_step {D H D' H' l : ℝ}
    (hD : 735 ≤ D) (hhl : (2/5 : ℝ)*D ≤ H) (hhh : H ≤ (611/1000 : ℝ)*D)
    (hll : 0 < l-D) (hlh : l-D < 1/100)
    (hd : |D'-a^2*D| < 4/5) (hh : H' = H+l) :
    735 ≤ D' ∧ (2/5 : ℝ)*D' ≤ H' ∧ H' ≤ (611/1000 : ℝ)*D' := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hd
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hl, hD]
  · linarith only [hu, hD, hhl, hll, hh]
  · linarith only [hl, hD, hhh, hlh, hh]

theorem parity_invariant {p : ℕ → ℕ} {X : ℕ → ℝ} {N i : ℕ}
    (hE : Entrance p X) (hP : Prefix p X N) (hi : 7 ≤ i) (hiN : i ≤ N+1)
    (hN : 7 ≤ N) :
    735 ≤ d X (i-1) ∧ (2/5 : ℝ) * d X (i-1) ≤ h p i ∧
      h p i ≤ (611/1000 : ℝ) * d X (i-1) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi7 : i = 7
    · subst i
      obtain ⟨⟨hl, hh, hdl, hdh⟩, _⟩ := entrance_parities hE hP hN
      norm_num
      exact ⟨hdl.le, by linarith only [hl, hdh], by linarith only [hh, hdl]⟩
    by_cases hi8 : i = 8
    · subst i
      obtain ⟨_, hl, hh, hdl, hdh⟩ := entrance_parities hE hP hN
      norm_num
      exact ⟨by linarith only [hdl], by linarith only [hl, hdh], by linarith only [hh, hdl]⟩
    let j := i-2
    have hji : j+2 = i := by dsimp [j]; omega
    obtain ⟨hD, hhl, hhh⟩ := ih j (by omega) (by omega) (by omega)
    obtain ⟨hll, hlh, hd⟩ := ordinary_log_steps hE hP (by omega : 7 ≤ j) (by omega : j+1 ≤ N)
    rw [← hji, show j+2-1 = j+1 by omega]
    exact invariant_step hD hhl hhh hll hlh hd (log_tag_step hP (by omega) (by omega))

theorem realized_tag {p : ℕ → ℕ} {X : ℕ → ℝ} {N i : ℕ}
    (hE : Entrance p X) (hP : Prefix p X N) (hi : 8 ≤ i) (hiN : i ≤ N+1) :
    0 < tag p i ∧ (X (i-1)) ^ (389/1000 : ℝ) ≤ X (i-1) / tag p i ∧
      X (i-1) / tag p i ≤ (X (i-1)) ^ (3/5 : ℝ) := by
  have hN : 7 ≤ N := by omega
  have hZ : 0 < X (i-1) := zero_lt_one.trans
    (large_pos (size_on_prefix hE hP (by omega : 5 ≤ i-1) (by omega : i-1 ≤ N)))
  have hB := tag_pos hP hiN
  obtain ⟨_, hlo, hhi⟩ := parity_invariant hE hP (by omega) hiN hN
  have hx : 0 < X (i-1) / tag p i := div_pos hZ hB
  have heq := Real.logb_div (b := 10) hZ.ne' hB.ne'
  refine ⟨hB, (Real.logb_le_logb (by norm_num : (1 : ℝ) < 10) (by positivity) hx).mp ?_,
    (Real.logb_le_logb (by norm_num : (1 : ℝ) < 10) hx (by positivity)).mp ?_⟩
  · rw [heq, Real.logb_rpow_eq_mul_logb_of_pos hZ]
    linarith only [hhi]
  · rw [heq, Real.logb_rpow_eq_mul_logb_of_pos hZ]
    linarith only [hlo]

def put {α : Type*} (f : ℕ → α) (i : ℕ) (v : α) (j : ℕ) : α :=
  if j = i then v else f j

noncomputable def putThreshold (X : ℕ → ℝ) (N q : ℕ) : ℕ → ℝ :=
  put X (N+1) (threshold (X N) q)

theorem entrance_put {p : ℕ → ℕ} {X : ℕ → ℝ} {N q : ℕ}
    (hE : Entrance p X) (hN : 5 ≤ N) :
    Entrance (put p (N+1) q) (putThreshold X N q) := by
  simpa only [Entrance, ell, putThreshold, put, if_neg (by omega : 1 ≠ N+1),
    if_neg (by omega : 2 ≠ N+1), if_neg (by omega : 3 ≠ N+1),
    if_neg (by omega : 4 ≠ N+1), if_neg (by omega : 5 ≠ N+1)] using hE

theorem prefix_put {p : ℕ → ℕ} {X : ℕ → ℝ} {N q : ℕ}
    (hP : Prefix p X N) (hq : q.Prime) (hw : InBand (X N) q (exponent (N+1))) :
    Prefix (put p (N+1) q) (putThreshold X N q) (N+1) := by
  constructor
  · intro j hj hjN
    by_cases h : j = N+1
    · simpa [h, put] using hq
    · simpa only [put, if_neg h] using hP.prime j hj (by omega)
  · intro j hj hjN
    by_cases h : j = N+1
    · subst j
      simpa [putThreshold, put] using hw
    · have h' : j-1 ≠ N+1 := by omega
      simpa only [putThreshold, put, if_neg h, if_neg h'] using hP.step j hj (by omega)

/-- Insert both labels in chronological order and take the product up to
two indices before the next tuned index. -/
noncomputable def labelTag (p : ℕ → ℕ) (N : ℕ) (p₁ p₂ : ℤ) : ℝ :=
  tag (put (put p (N+1) p₁.toNat) (N+2) p₂.toNat) (N+3)

theorem label_tag_product (p : ℕ → ℕ) (N : ℕ) (p₁ p₂ : ℤ) :
    labelTag p N p₁ p₂ =
      (∏ j ∈ range (N+1), if 0 < j ∧ j%2 = (N+3)%2 then (p j : ℝ) else 1) *
        (p₁.toNat : ℝ) := by
  unfold labelTag tag
  rw [show N+3-1=(N+1)+1 by omega, prod_range_succ]
  rw [if_pos (show 0<N+1 ∧ (N+1)%2=(N+3)%2 by omega)]
  simp only [put, if_neg (by omega : N+1 ≠ N+2)]
  congr 1
  apply prod_congr rfl
  intro j hj
  have hjlt := mem_range.mp hj
  simp only [if_neg (by omega : j ≠ N+2), if_neg (by omega : j ≠ N+1)]

theorem label_tag_bounds {p : ℕ → ℕ} {X : ℕ → ℝ} {N : ℕ}
    (hE : Entrance p X) (hP : Prefix p X N) (hN : 5 ≤ N)
    {p₁ p₂ : ℤ} (hp₁ : p₁ ∈ goodChildren (X N) (exponent (N+1)))
    (hp₂ : p₂ ∈ secondPrimes (X N) p₁) :
    0 < labelTag p N p₁ p₂ ∧
      (secondThreshold (X N) p₁ p₂) ^ (389/1000 : ℝ) ≤
        secondThreshold (X N) p₁ p₂ / labelTag p N p₁ p₂ ∧
      secondThreshold (X N) p₁ p₂ / labelTag p N p₁ p₂ ≤
        (secondThreshold (X N) p₁ p₂) ^ (3/5 : ℝ) := by
  classical
  have hsize := size_on_prefix hE hP hN (le_refl N)
  have hX0 := zero_lt_one.trans (large_pos hsize)
  obtain ⟨q, rfl, hq, hql, hqh⟩ := (mem_primeBand hX0).mp (mem_filter.mp hp₁).1
  have hw : InBand (X N) q (exponent (N+1)) := ⟨hql, hqh⟩
  have hY0 := hX0.trans_le (threshold_growth hsize (exponent_cases (N+1)) hw)
  have hp₂' : p₂ ∈ primeBand (threshold (X N) q) t := by
    simpa only [secondPrimes, Int.cast_natCast] using hp₂
  obtain ⟨r, rfl, hr, hrl, hrh⟩ := (mem_primeBand hY0).mp hp₂'
  have hE₁ := entrance_put (q := q) hE hN
  have hP₁ := prefix_put hP hq hw
  have hE₂ := entrance_put (N := N+1) (q := r) hE₁ (by omega)
  have hNext : InBand (putThreshold X N q (N+1)) r (exponent (N+1+1)) := by
    simpa [putThreshold, put, exponent, show N+1+1 ≠ 6 by omega]
      using (show InBand (threshold (X N) q) r t from ⟨hrl, hrh⟩)
  have hP₂ := prefix_put hP₁ hr hNext
  have out := realized_tag (N := N+1+1) (i := N+3) hE₂ hP₂ (by omega) (by omega)
  have hZ : putThreshold (putThreshold X N q) (N+1) r (N+3-1) =
      secondThreshold (X N) (q : ℤ) (r : ℤ) := by
    rw [show N+3-1 = (N+1)+1 by omega]
    simp [putThreshold, put, secondThreshold]
  rw [hZ] at out
  simpa only [show N+1+1 = N+2 by omega, labelTag, Int.toNat_natCast] using out

theorem tagged_supply_of_prefix_restricted {p : ℕ → ℕ} {X : ℕ → ℝ} {N : ℕ}
    (hE : Entrance p X) (hP : Prefix p X N) (hN : 5 ≤ N) (hVar : RestrictedVariance202)
    (hfirst : (X N) ^ (exponent (N+1)) / (20000 * Real.log (X N)) ≤
      ((goodChildren (X N) (exponent (N+1))).card : ℝ)) :
    ∃ p₁ ∈ goodChildren (X N) (exponent (N+1)), ∃ p₂ ∈ secondPrimes (X N) p₁,
      ∃ q : ℕ, q.Prime ∧ (q : ℝ) ∈ taggedTarget
        (secondThreshold (X N) p₁ p₂) (labelTag p N p₁ p₂) ∧
      secondThreshold (X N) p₁ p₂ < (q : ℝ) ∧
      (1 : ℝ) ≤ threshold (secondThreshold (X N) p₁ p₂) q / (labelTag p N p₁ p₂ * q) ∧
      threshold (secondThreshold (X N) p₁ p₂) q / (labelTag p N p₁ p₂ * q) < 251/250 := by
  have hX : (10 : ℝ)^500 ≤ X N :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by decide : 500 ≤ (502 : ℕ))).trans
      (hE.1.le.trans (entrance_threshold_le hE hP hN (le_refl N)))
  exact tagged_prime_supply_restricted hX (exponent_cases (N+1)) hVar (labelTag p N) hfirst
    (fun _ hp₁ _ hp₂ => (label_tag_bounds hE hP hN hp₁ hp₂).1)
    (fun _ hp₁ _ hp₂ => (label_tag_bounds hE hP hN hp₁ hp₂).2.1)
    (fun _ hp₁ _ hp₂ => (label_tag_bounds hE hP hN hp₁ hp₂).2.2)

theorem tagged_supply_of_prefix {p : ℕ → ℕ} {X : ℕ → ℝ} {N : ℕ}
    (hE : Entrance p X) (hP : Prefix p X N) (hN : 5 ≤ N) (hVar : PrimeOnlyVariance202)
    (hfirst : (X N) ^ (exponent (N+1)) / (20000 * Real.log (X N)) ≤
      ((goodChildren (X N) (exponent (N+1))).card : ℝ)) :
    ∃ p₁ ∈ goodChildren (X N) (exponent (N+1)), ∃ p₂ ∈ secondPrimes (X N) p₁,
      ∃ q : ℕ, q.Prime ∧ (q : ℝ) ∈ taggedTarget
        (secondThreshold (X N) p₁ p₂) (labelTag p N p₁ p₂) ∧
      secondThreshold (X N) p₁ p₂ < (q : ℝ) ∧
      (1 : ℝ) ≤ threshold (secondThreshold (X N) p₁ p₂) q / (labelTag p N p₁ p₂ * q) ∧
      threshold (secondThreshold (X N) p₁ p₂) q / (labelTag p N p₁ p₂ * q) < 251/250 :=
  tagged_supply_of_prefix_restricted hE hP hN hVar.restrict hfirst

#print axioms band_log
#print axioms threshold_log
#print axioms entrance_threshold_le
#print axioms tag_step
#print axioms log_tag_step
#print axioms entrance_parities
#print axioms ordinary_log_steps
#print axioms parity_invariant
#print axioms realized_tag
#print axioms label_tag_product
#print axioms label_tag_bounds
#print axioms tagged_supply_of_prefix

end DeficientTagRatios
