module

public import Weird470

@[expose] public section

/-! Spectral estimate for a multiplicative difference quotient of the
integrated explicit formula. The multiplier is an average over [1,1+e]. -/
noncomputable section
namespace Smooth470
open Weird470 Real MeasureTheory Filter Chebyshev
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 800000

def damp (e : ℝ) (w : ℂ) : ℂ :=
  (((1+e:ℝ):ℂ) ^ (w+1) - 1) / (w+1) / (e:ℂ)

lemma damp_bound {e : ℝ} (he : 0 < e) {w : ℂ} (hw : w ≠ -1) (hr : w.re ≤ 1) :
    ‖damp e w‖ ≤ 1+e := by
  have hh : (0:ℝ) ∉ Set.uIcc (1:ℝ) (1+e) := by
    rw [Set.uIcc_of_le (by linarith)]
    simp
  have hm : ∀ t ∈ Set.uIoc (1:ℝ) (1+e), ‖(t:ℂ)^w‖ ≤ 1+e := by
    rw [Set.uIoc_of_le (by linarith)]
    intro t ht
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht.1)]
    exact (rpow_le_rpow_of_exponent_le ht.1.le hr).trans (by rw [rpow_one]; exact ht.2)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hm
  rw [integral_cpow (Or.inr ⟨hw,hh⟩), Complex.ofReal_one, Complex.one_cpow,
    abs_of_pos (by linarith : 0 < 1+e-1)] at hi
  rw [damp, norm_div, Complex.norm_real,Real.norm_eq_abs,abs_of_pos he,div_le_iff₀ he]
  exact hi.trans_eq (by ring)

def amp (e δ g : ℝ) := damp e (rho g) * coefficient δ g

lemma damped_mass {ι : Type*} (J : Finset ι) (g : ι → ℝ) (hl : LocalBound J g)
    {x δ e : ℝ} (h : Weird470.Range x δ) (he : 0 < e) (heu : e ≤ 1/10) :
    mass J (fun i => amp e δ (g i)) g x ≤ 22 * scale x δ := by
  refine (spectral_bound J _ g hl (by linarith [h.xbig] : 0 < x)).trans ?_
  have hsum : ∑ i ∈ J, ‖amp e δ (g i)‖^2 * weight (g i) ≤
      (11/10)^2 * (7*δ*(log x)^2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (weighted_zeros J g hl h) (by norm_num))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hr : rho (g i) ≠ -1 := by
      intro hx; have := congrArg Complex.re hx; simp at this; norm_num at this
    have hc : ‖damp e (rho (g i))‖ ≤ 11/10 :=
      (damp_bound he hr (by simp; norm_num)).trans (by linarith)
    rw [amp,norm_mul,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc 2) (sq_nonneg _))
      (weight_nonneg _)
  refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 5/2*x^2)).trans ?_
  have := scale_nonneg (x:=x) h.pos.le
  unfold scale at *
  linarith

theorem transfer {ι : Type*} (J : ℕ → Finset ι) (g : ι → ℝ)
    (hl : ∀ n, LocalBound (J n) g) {x δ e : ℝ} (h : Weird470.Range x δ)
    (he : 0 < e) (heu : e ≤ 1/10)
    (ha : ∀ y ∈ Set.Ioc 2 x, ∃ z : ℂ,
      Tendsto (fun n => wave (J n) (fun i => amp e δ (g i)) g y) atTop (𝓝 z) ∧
        |err psi δ y| ≤ ‖z‖ + 5 * log x) :
    energy theta x δ ≤ 202 * scale x δ := by
  have hx : 2 ≤ x := by linarith [h.xbig]
  have hd := h.pos
  have hh : 0 ≤ scale x δ := scale_nonneg hd.le
  let W (n : ℕ) := wave (J n) (fun i => amp e δ (g i)) g
  let F (n : ℕ) (y : ℝ) := 2 * ‖W n y‖^2 + 50*(log x)^2
  have hc (n : ℕ) : Continuous (W n) := wave_cont _ _ _
  have hF (n : ℕ) : Continuous (F n) :=
    (continuous_const.mul ((hc n).norm.pow 2)).add continuous_const
  have hbound (n : ℕ) : (∫ y in (2:ℝ)..x, F n y) ≤
      44 * scale x δ + (x-2)*(50*(log x)^2) := by
    have hi (a b : ℝ) : IntervalIntegrable (fun y => ‖W n y‖^2) volume a b :=
      ((hc n).norm.pow 2).intervalIntegrable _ _
    have hl' : (∫ y in (2:ℝ)..x, ‖W n y‖^2) ≤ 22 * scale x δ :=
      (intervalIntegral.integral_mono_interval (show (0:ℝ) ≤ 2 by norm_num) hx le_rfl
        (Eventually.of_forall fun _ => sq_nonneg _) (hi 0 x)).trans
        (damped_mass (J n) g (hl n) h he heu)
    unfold F
    rw [intervalIntegral.integral_add ((hi 2 x).const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
    linarith
  have hbig := fatou_bound hx (by
    have : 0 ≤ x-2 := by linarith
    positivity)
    _ (err_int psi_mono hd.le hx) (fun _ => sq_nonneg _) F hF
    (fun n t => by unfold F; positivity) hbound (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      obtain ⟨z,hz,hb⟩ := ha y hy
      refine ⟨2*‖z‖^2 + 50*(log x)^2,
        (tendsto_const_nhds.mul (hz.norm.pow 2)).add tendsto_const_nhds, ?_⟩
      have hq := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [sq_abs] at hq
      nlinarith [sq_nonneg (‖z‖-5*log x)])
  apply theta_of_psi hx hd.le h.unit
  unfold energy
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (err_int psi_mono hd.le (by norm_num : (1:ℝ) ≤ 2)) (err_int psi_mono hd.le hx)]
  have he1 : 4000*δ ≤ scale x δ :=
    le_trans (le_add_of_nonneg_right (mul_nonneg (by linarith : 0 ≤ x-2)
      (by positivity : 0 ≤ 2*δ^2))) (reserve h)
  have he2 : (x-2)*(50*(log x)^2) ≤ 24 * scale x δ := by
    unfold scale
    have hb : (x-2)*50 ≤ 24*(δ*x^2) := by
      nlinarith [mul_le_mul_of_nonneg_right h.prod (show 0 ≤ x by linarith)]
    linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (log x))]
  linarith [small_energy hd.le h.unit]
end Smooth470
