module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.FactorisationProperties
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Tactic

@[expose] public section

/-!
# Erdős 470(ii) • analytic estimates and a reduction of infinitude

This file formalizes parts of Sections 1–5 and Appendix B of
"Primitive weird numbers with a prescribed number of distinct prime factors".
It uses an alternative proof of the mean-square estimate.

The two analytic inputs ExplicitFormula and HadamardReal are hypotheses.
They must hold for one and the same ZeroData. Their joint existence is open
in this development. RiemannHypothesis refers to Mathlib's standard statement.
The final reduction also requires PrefixSupply, the existence of suitable
deficient prefixes with unbounded numbers of prime factors. This part is
open in the present file. It does not establish infinitude from RH alone.

Run the commands in README.md to check the file. The end of the file displays
the types of the main conclusions and their kernel dependencies.
-/

noncomputable section
namespace Weird470
set_option autoImplicit false
set_option maxHeartbeats 600000

/-! ## 1. Prime powers and a direct comparison between ψ and θ -/

section PowerTransfer
open MeasureTheory Real Chebyshev
open scoped BigOperators

/- The increments at y count contributions in (y,(1+δ)y]. -/
def inc (f : ℝ → ℝ) (δ y : ℝ) : ℝ := f ((1+δ)*y) - f y
def err (f : ℝ → ℝ) (δ y : ℝ) : ℝ := inc f δ y - δ*y
def energy (f : ℝ → ℝ) (x δ : ℝ) : ℝ := ∫ y in (1:ℝ)..x, (err f δ y)^2
def scale (x δ : ℝ) : ℝ := δ*x^2*(log x)^2
def pp (x : ℝ) : ℝ := psi x - theta x

lemma pp_mono : Monotone pp := by
  intro x y hxy
  unfold pp
  rw [psi_sub_theta_eq_sum_not_prime, psi_sub_theta_eq_sum_not_prime]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxy))
  · simp

lemma pp_nonneg (x : ℝ) : 0 ≤ pp x := by
  unfold pp
  rw [psi_sub_theta_eq_sum_not_prime]
  exact Finset.sum_nonneg fun _ _ => by simp

lemma shift_moment {f : ℝ → ℝ} (hf : Monotone f) (hn : ∀ t, 0 ≤ f t)
    {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 ≤ δ) (hd : δ ≤ 1) :
    (∫ y in (1:ℝ)..x, inc f δ y) ≤ δ*x*f (2*x) := by
  have hx0 : 0 < x := by linarith
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := hf.intervalIntegrable
  have hh : Monotone (fun y : ℝ => f ((1+δ)*y)) :=
    hf.comp (show Monotone (fun y : ℝ => (1+δ)*y) from fun _ _ h => by dsimp; gcongr)
  have ht : Monotone (fun y : ℝ => f (y+δ*x)) :=
    hf.comp (show Monotone (fun y : ℝ => y+δ*x) from fun _ _ h => by dsimp; gcongr)
  have hz : 0 ≤ δ*x := by positivity
  calc
    _ ≤ ∫ y in (1:ℝ)..x, (f (y+δ*x)-f y) := by
      apply intervalIntegral.integral_mono_on hx (hh.intervalIntegrable.sub (hi 1 x))
        (ht.intervalIntegrable.sub (hi 1 x))
      intro y hy
      exact sub_le_sub (hf (by nlinarith [hy.2] : (1+δ)*y ≤ y+δ*x)) le_rfl
    _ = (∫ y in x..x+δ*x, f y) - ∫ y in (1:ℝ)..1+δ*x, f y := by
      rw [intervalIntegral.integral_sub ht.intervalIntegrable (hi 1 x),
        intervalIntegral.integral_comp_add_right]
      exact intervalIntegral.integral_interval_sub_interval_comm' (hi _ _) (hi _ _) (hi _ _)
    _ ≤ ∫ _y in x..x+δ*x, f (2*x) := by
      refine (sub_le_self _ (intervalIntegral.integral_nonneg (show (1:ℝ) ≤ 1+δ*x by linarith) (fun y _ => hn y))).trans ?_
      apply intervalIntegral.integral_mono_on (by linarith) (hi _ _) intervalIntegrable_const
      exact fun y hy => hf (by nlinarith [hy.2])
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

lemma inc_sq_bound {f : ℝ → ℝ} (hf : Monotone f) (hn : ∀ t, 0 ≤ f t)
    {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 ≤ δ) (hd : δ ≤ 1)
    {y : ℝ} (hy : y ∈ Set.Icc 1 x) : (inc f δ y)^2 ≤ f (2*x) * inc f δ y := by
  have h1 : y ≤ (1+δ)*y := by nlinarith [hy.1]
  have h2 : (1+δ)*y ≤ 2*x := by nlinarith [hy.1, hy.2]
  rw [sq]
  exact mul_le_mul_of_nonneg_right ((sub_le_self _ (hn y)).trans (hf h2))
    (sub_nonneg.mpr (hf h1))

lemma pp_sq (x : ℝ) (hx : 2 ≤ x) :
    (pp (2*x))^2 ≤ 32*x*(log x)^2 := by
  have hx0 : 0 < x := by linarith
  have h1 : 1 ≤ 2*x := by linarith
  have hlog : log (2*x) ≤ 2*log x := by
    rw [log_mul (by norm_num) hx0.ne']
    linarith [log_le_log (by norm_num : (0:ℝ)<2) hx]
  calc
    _ ≤ (2 * √(2*x) * (2*log x))^2 := by
      apply pow_le_pow_left₀ (pp_nonneg _) _ 2
      exact (psi_sub_theta_le h1).trans (mul_le_mul_of_nonneg_left hlog (by positivity))
    _ = _ := by rw [mul_pow, mul_pow, sq_sqrt (by positivity)];ring

lemma bounded_int {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hf : Measurable f)
    (hC : ∀ y ∈ Set.Icc a b, |f y| ≤ C) :
    IntervalIntegrable f volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  exact (integrableOn_const (C := C) (μ := volume) (s := Set.Icc a b) (measure_Icc_lt_top.ne)).mono'
    hf.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact (Real.norm_eq_abs _).trans_le (hC y hy))

lemma monotone_diff_sq {f g : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g)
    {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun y => (f y - g y)^2) volume a b := by
  apply bounded_int (C := (|f a|+|f b|+|g a|+|g b|)^2) hab
    ((hf.measurable.sub hg.measurable).pow_const _)
  intro y hy
  rw [abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _) _ 2
  change |f y - g y| ≤ _
  rw [abs_le]
  constructor <;> linarith [hf hy.1,hf hy.2,hg hy.1,hg hy.2,
    le_abs_self (f a),neg_le_abs (f a),le_abs_self (f b),neg_le_abs (f b),
    le_abs_self (g a),neg_le_abs (g a),le_abs_self (g b),neg_le_abs (g b)]

lemma mono_scale {δ : ℝ} (hd : 0 ≤ δ) : Monotone (fun y : ℝ => (1+δ)*y) :=
  fun _ _ h => by dsimp; gcongr

lemma err_int {f : ℝ → ℝ} (hf : Monotone f) {δ a b : ℝ} (hd : 0 ≤ δ) (hab : a ≤ b) :
    IntervalIntegrable (fun y => (err f δ y)^2) volume a b := by
  have hh : Monotone (fun y => f y + δ*y) :=
    fun u v h => add_le_add (hf h) (mul_le_mul_of_nonneg_left h hd)
  simpa only [err, inc, sub_add_eq_sub_sub, Function.comp_def] using
    monotone_diff_sq (hf.comp (mono_scale hd)) hh hab

theorem pp_energy {x δ : ℝ} (hx : 2 ≤ x) (hδ : 0 ≤ δ) (hd : δ ≤ 1) :
    (∫ y in (1:ℝ)..x, (inc pp δ y)^2) ≤ 32 * scale x δ := by
  have hx' : 1 ≤ x := by linarith
  have hi : IntervalIntegrable (inc pp δ) volume 1 x :=
    (pp_mono.comp (mono_scale hδ)).intervalIntegrable.sub pp_mono.intervalIntegrable
  calc
    _ ≤ ∫ y in (1:ℝ)..x, pp (2*x) * inc pp δ y := by
      exact intervalIntegral.integral_mono_on hx'
        (monotone_diff_sq (pp_mono.comp (mono_scale hδ)) pp_mono hx')
        (hi.const_mul _) (fun _ hy => inc_sq_bound pp_mono pp_nonneg hx' hδ hd hy)
    _ ≤ pp (2*x) * (δ*x*pp (2*x)) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (shift_moment pp_mono pp_nonneg hx' hδ hd) (pp_nonneg _)
    _ = δ*x*(pp (2*x))^2 := by ring
    _ ≤ δ*x*(32*x*(log x)^2) := mul_le_mul_of_nonneg_left (pp_sq x hx) (by positivity)
    _ = _ := by unfold scale;ring

theorem variance_transfer {x δ C : ℝ} (hx : 2 ≤ x) (hδ : 0 ≤ δ) (hd : δ ≤ 1)
    (hp : energy psi x δ ≤ C * scale x δ) :
    energy theta x δ ≤ (2*C+64)*scale x δ := by
  have hx' : 1 ≤ x := by linarith
  have h1 := err_int psi_mono hδ hx'
  have h2 : IntervalIntegrable (fun y => (inc pp δ y)^2) volume 1 x :=
    monotone_diff_sq (pp_mono.comp (mono_scale hδ)) pp_mono hx'
  calc
    _ ≤ ∫ y in (1:ℝ)..x, 2 * (err psi δ y)^2 + 2 * (inc pp δ y)^2 := by
      refine intervalIntegral.integral_mono_on hx' (err_int theta_mono hδ hx')
        ((h1.const_mul 2).add (h2.const_mul 2)) ?_
      intro y _
      rw [show err theta δ y = err psi δ y - inc pp δ y by unfold err inc pp; ring]
      nlinarith [sq_nonneg (err psi δ y + inc pp δ y)]
    _ = 2 * energy psi x δ + 2 * ∫ y in (1:ℝ)..x, (inc pp δ y)^2 := by
      rw [intervalIntegral.integral_add (h1.const_mul 2) (h2.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul];rfl
    _ ≤ _ := by linarith [pp_energy hx hδ hd]

theorem theta_of_psi {x δ : ℝ} (hx : 2 ≤ x) (hδ : 0 ≤ δ) (hd : δ ≤ 1)
    (hp : energy psi x δ ≤ 69 * scale x δ) :
    energy theta x δ ≤ 202 * scale x δ := by
  convert variance_transfer hx hδ hd hp using 2
  norm_num

end PowerTransfer

/-! ## 2. Finite sums over the critical line and the reflected integral -/

section Spectral
open MeasureTheory Real Chebyshev
open scoped BigOperators ComplexConjugate

def rho (t : ℝ) : ℂ := 1/2 + t * Complex.I
@[simp] lemma re_rho (t : ℝ) : (rho t).re = 1/2 := by simp [rho]
@[simp] lemma im_rho (t : ℝ) : (rho t).im = t := by simp [rho]
lemma rho_conj (t : ℝ) : conj (rho t) = rho (-t) := by
  apply Complex.ext <;> simp

def kernel (t : ℝ) : ℝ := 4/(4+t^2)
def poisson (t : ℝ) : ℝ := (5/2)/(25/4+t^2)
def weight (t : ℝ) : ℝ := Real.log (5+|t|)

theorem compare_kernel (t : ℝ) : kernel t ≤ 5/2 * poisson t := by
  unfold kernel poisson
  field_simp
  nlinarith [sq_nonneg t]

lemma pair_integral (a b : ℂ) (s t : ℝ) :
    (∫ y in (0:ℝ)..1, (a * (y:ℂ) ^ rho s) * conj (b * (y:ℂ) ^ rho t))
      = (a * conj b) / (2 + ((s-t : ℝ):ℂ)*Complex.I) := by
  let r := rho s + rho (-t)
  have hr : r.re = 1 := by simp [r]; norm_num
  have hn : r+1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [Complex.add_re, hr, Complex.one_re, Complex.zero_re] at this
    norm_num at this
  have he : r+1 = 2 + ((s-t : ℝ):ℂ)*Complex.I := by
    simp only [r, rho, Complex.ofReal_neg, Complex.ofReal_sub]; ring
  calc
    _ = ∫ y in (0:ℝ)..1, (a * conj b) * (y:ℂ)^r := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro y hy
      have hy' : (y:ℂ) ≠ 0 := by exact_mod_cast hy.1.ne'
      have harg : (y:ℂ).arg ≠ π := by
        rw [Complex.arg_ofReal_of_nonneg hy.1.le]; exact Real.pi_pos.ne
      simp only [r, Complex.cpow_add _ _ hy', map_mul]
      have hh := Complex.cpow_conj (y:ℂ) (rho t) harg
      rw [Complex.conj_ofReal, rho_conj] at hh
      rw [hh];ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        integral_cpow (Or.inl (by rw [hr];norm_num : (-1:ℝ) < r.re)),
        Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_zero,
        Complex.zero_cpow hn, he]
      ring

lemma pair_cancel (b : ℂ) (s t : ℝ) :
    b / (2+((s-t:ℝ):ℂ)*Complex.I) + b / (2+((-s- -t:ℝ):ℂ)*Complex.I) =
      b * (kernel (s-t):ℂ) := by
  let u := s-t
  rw [show -s- -t = -(s-t) by ring, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
  have h1 : (2:ℂ) + (u:ℂ)*Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  have h2 : (2:ℂ) - (u:ℂ)*Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  have hp : (2+(u:ℂ)*Complex.I)*(2-(u:ℂ)*Complex.I) = 4+(u:ℂ)^2 := by
    rw [← sq_sub_sq, mul_pow, Complex.I_sq]; ring
  change b / (2+(u:ℂ)*Complex.I) + b / (2-(u:ℂ)*Complex.I) = b * (kernel u:ℂ)
  rw [div_add_div _ _ h1 h2, hp]
  unfold kernel
  push_cast
  ring

variable {ι : Type*}
def wave (J : Finset ι) (a : ι → ℂ) (g : ι → ℝ) (y : ℝ) : ℂ :=
  ∑ i ∈ J, a i * (y:ℂ) ^ rho (g i)

lemma wave_cont (J : Finset ι) (a : ι → ℂ) (g : ι → ℝ) : Continuous (wave J a g) := by
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul (Complex.continuous_ofReal_cpow_const (by simp))

def mass (J : Finset ι) (a : ι → ℂ) (g : ι → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..x, ‖wave J a g y‖^2

lemma mass_identity (J : Finset ι) (a : ι → ℂ) (g : ι → ℝ) :
    (mass J a g 1 : ℂ) = ∑ i ∈ J, ∑ j ∈ J,
      (a i * conj (a j)) / (2 + ((g i-g j:ℝ):ℂ)*Complex.I) := by
  let f (i j : ι) (y : ℝ) := (a i * (y:ℂ) ^ rho (g i)) * conj (a j * (y:ℂ) ^ rho (g j))
  have hi (i j : ι) : Continuous (f i j) :=
    (continuous_const.mul (Complex.continuous_ofReal_cpow_const (by simp))).mul
      ((continuous_const.mul (Complex.continuous_ofReal_cpow_const (by simp))).star)
  unfold mass
  rw [← intervalIntegral.integral_ofReal]
  calc
    _ = ∫ y in (0:ℝ)..1, ∑ i ∈ J, ∑ j ∈ J, f i j y := by
      apply intervalIntegral.integral_congr
      intro y _
      dsimp only
      rw [Complex.sq_norm, ← Complex.mul_conj]
      simp only [wave, f, map_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum (fun i _ =>
        (continuous_finsetSum J (fun j _ => hi i j)).intervalIntegrable _ _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum (fun j _ => (hi i j).intervalIntegrable _ _)]
      exact Finset.sum_congr rfl fun j _ => pair_integral _ _ _ _

lemma mass_mirror (J : Finset ι) (a : ι → ℂ) (g : ι → ℝ) :
    ((mass J a g 1 + mass J a (fun i => -g i) 1 : ℝ):ℂ) =
    ∑ i ∈ J, ∑ j ∈ J, (a i * conj (a j)) * (kernel (g i-g j):ℂ) := by
  rw [Complex.ofReal_add, mass_identity, mass_identity, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => pair_cancel _ _ _

lemma kernel_sq (J : Finset ι) (a : ι → ℂ) (g : ι → ℝ) :
    (∑ i ∈ J, ∑ j ∈ J, ‖(a i * conj (a j)) * (kernel (g i-g j):ℂ)‖) ≤
      ∑ i ∈ J, ‖a i‖^2 * ∑ j ∈ J, kernel (g i-g j) := by
  let f (i j : ι) := ‖a i‖^2 / 2 * kernel (g i-g j)
  calc
    _ ≤ ∑ i ∈ J, ∑ j ∈ J, (f i j + f j i) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hk : 0 ≤ kernel (g i-g j) := by unfold kernel; positivity
      have hs : kernel (g j-g i) = kernel (g i-g j) := by
        unfold kernel; rw [← neg_sub (g i) (g j), neg_sq]
      simp only [f, hs, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hk]
      nlinarith [mul_nonneg (sq_nonneg (‖a i‖ - ‖a j‖)) hk]
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => f j i), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by unfold f;ring

def LocalBound (J : Finset ι) (g : ι → ℝ) : Prop :=
  ∀ t : ℝ, (∑ i ∈ J, poisson (t - g i)) ≤ weight t

lemma unit_mass_le (J : Finset ι) (a : ι → ℂ) (g : ι → ℝ) (hl : LocalBound J g) :
    mass J a g 1 ≤ 5/2 * ∑ i ∈ J, ‖a i‖^2 * weight (g i) := by
  have hn : 0 ≤ mass J a (fun i => -g i) 1 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  calc
    _ ≤ ‖((mass J a g 1 + mass J a (fun i => -g i) 1 : ℝ):ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (le_add_of_nonneg_right hn).trans (le_abs_self _)
    _ ≤ ∑ i ∈ J, ∑ j ∈ J, ‖(a i * conj (a j)) * (kernel (g i-g j):ℂ)‖ := by
      rw [mass_mirror]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ _ := by
      refine (kernel_sq J a g).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hl (g i)) (by norm_num : (0:ℝ) ≤ 5/2))
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => compare_kernel _

theorem spectral_bound (J : Finset ι) (a : ι → ℂ) (g : ι → ℝ)
    (hl : LocalBound J g) {x : ℝ} (hx : 0 < x) :
    mass J a g x ≤ 5/2 * x^2 * ∑ i ∈ J, ‖a i‖^2 * weight (g i) := by
  let b (i : ι) := a i * (x:ℂ)^rho (g i)
  have he : mass J b g 1 = x⁻¹ * mass J a g x := by
    have hu := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
      (fun y => ‖wave J a g y‖^2) hx.ne'
    rw [mul_zero, mul_one, smul_eq_mul] at hu
    refine Eq.trans ?_ hu
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro y hy
    dsimp only
    have : wave J b g y = wave J a g (x*y) := by
      exact Finset.sum_congr rfl fun i _ => by
        dsimp only [b]; rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le hy.1.le, mul_assoc]
    rw [this]
  have hb (i : ι) : ‖b i‖^2 = x * ‖a i‖^2 := by
    unfold b
    rw [norm_mul, mul_pow, Complex.norm_cpow_eq_rpow_re_of_pos hx, re_rho,
      ← Real.sqrt_eq_rpow, Real.sq_sqrt hx.le, mul_comm]
  have hm := unit_mass_le J b g hl
  simp_rw [hb, mul_assoc x, ← Finset.mul_sum] at hm
  rw [he, inv_mul_le_iff₀ hx] at hm
  exact hm.trans_eq (by ring)

end Spectral

/-! ## 3. Counting weighted ordinates with the Poisson kernel -/

section Count
open MeasureTheory Real

lemma weight_nonneg (u : ℝ) : 0 ≤ weight u :=
  log_nonneg (by linarith [abs_nonneg u] : (1:ℝ) ≤ 5+|u|)

lemma poisson_nonneg (u : ℝ) : 0 ≤ poisson u := by unfold poisson;positivity
lemma poisson_cont (u : ℝ) : Continuous (fun t => poisson (t-u)) := by
  unfold poisson
  exact continuous_const.div (by fun_prop) (by intro; positivity)

lemma poisson_lower (u : ℝ) :
    (2.08 : ℝ) ≤ ∫ t in u-5..u+5, poisson (t-u) := by
  have der (t : ℝ) : HasDerivAt (fun v => arctan ((v-u)*(2/5))) (poisson (t-u)) t := by
    have e := (hasDerivAt_arctan ((t-u)*(2/5))).comp t
      (((hasDerivAt_id' t).sub_const u).mul_const (2/5))
    convert! e using 1
    unfold poisson
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
    ((poisson_cont u).intervalIntegrable _ _)]
  rw [show (u+5-u)*(2/5) = 2 by ring, show (u-5-u)*(2/5) = -2 by ring, arctan_neg]
  have hs : √(3:ℝ) ≤ 2 := by rw [Real.sqrt_le_iff];norm_num
  have ha := arctan_le_arctan_iff.mpr hs
  rw [arctan_sqrt_three] at ha
  linarith [pi_gt_d2]

variable {ι : Type*}

lemma poisson_count (J : Finset ι) (g : ι → ℝ) (hl : LocalBound J g)
    {r : ℝ} (hr : 10^13 ≤ r) (ha : ∀ i ∈ J, |g i| ≤ r) :
    (J.card:ℝ)*2.08 ≤ 2*(r+5)*log (r+10) := by
  have hp : (0:ℝ) ≤ r+5 := by linarith
  let A := -(r+5)
  let B := r+5
  have hab : A ≤ B := by unfold A B; linarith
  have hi (i : ι) (a b : ℝ) : IntervalIntegrable (fun t => poisson (t-g i)) volume a b :=
    (poisson_cont _).intervalIntegrable a b
  calc
    _ = ∑ _i ∈ J, (2.08:ℝ) := by simp
    _ ≤ ∑ i ∈ J, ∫ t in A..B, poisson (t-g i) := by
      refine Finset.sum_le_sum fun i h => (poisson_lower (g i)).trans ?_
      obtain ⟨hlow,hhigh⟩ := abs_le.mp (ha i h)
      exact intervalIntegral.integral_mono_interval (by unfold A;linarith) (by linarith)
        (by unfold B;linarith) (Filter.Eventually.of_forall fun _ => poisson_nonneg _) (hi i A B)
    _ = ∫ t in A..B, ∑ i ∈ J, poisson (t-g i) := by
      rw [intervalIntegral.integral_finsetSum (fun i _ => hi i A B)]
    _ ≤ ∫ _t in A..B, log (r+10) := by
      have hh : Continuous (fun t => ∑ i ∈ J, poisson (t-g i)) :=
        continuous_finsetSum J (fun i _ => poisson_cont _)
      refine intervalIntegral.integral_mono_on hab (hh.intervalIntegrable _ _)
        intervalIntegrable_const (fun t ht => (hl t).trans ?_)
      have ht' : |t| ≤ r+5 := abs_le.mpr ht
      exact log_le_log (by positivity : 0 < 5+|t|) (by linarith)
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul];unfold A B;ring

lemma weight_count (J : Finset ι) (g : ι → ℝ) (hl : LocalBound J g)
    {r : ℝ} (hr : 10^13 ≤ r) :
    (∑ i ∈ J with |g i| ≤ r, weight (g i)) ≤ r * (log r)^2 := by
  have hr0 : 0 < r := by linarith
  have hlr : 1 ≤ log r := (le_log_iff_exp_le hr0).mpr (by linarith [exp_one_lt_three])
  have hlp : 0 ≤ log r := by linarith
  have hsmall : log (r+10) ≤ 1.01*log r := by
    have h := log_le_sub_one_of_pos (by positivity : 0 < (r+10)/r)
    rw [log_div (by positivity) hr0.ne'] at h
    have hu : (r+10)/r ≤ 1.01 := (div_le_iff₀ hr0).mpr (by linarith)
    linarith
  let S := J.filter (fun i => |g i| ≤ r)
  have hsub : S ⊆ J := Finset.filter_subset _ _
  have hs : LocalBound S g := by
    intro t
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => poisson_nonneg _)).trans (hl t)
  have he (i : ι) (h : i ∈ S) : |g i| ≤ r := (Finset.mem_filter.mp h).2
  have hcard := poisson_count S g hs hr he
  have hcard' : (S.card:ℝ) * 1.01 ≤ r * log r := by
    have haux : 2*(r+5)*log (r+10) ≤ 2*(1.01*r)*(1.01*log r) := by
      apply mul_le_mul _ hsmall (log_nonneg (by linarith)) (by positivity)
      linarith
    linarith [mul_nonneg hr0.le hlp]
  calc
    _ ≤ ∑ _i ∈ S, 1.01 * log r := by
      refine Finset.sum_le_sum fun i hi => le_trans ?_ hsmall
      exact log_le_log (by positivity : 0 < 5+|g i|) (by linarith [he i hi])
    _ = (S.card:ℝ) * 1.01 * log r := by rw [Finset.sum_const, nsmul_eq_mul];ring
    _ ≤ _ := by simpa [sq, mul_assoc] using mul_le_mul_of_nonneg_right hcard' hlp

end Count

/-! ## 4. An integral estimate for the weighted tail -/

section LayerCake
open MeasureTheory Real

def tailWeight (y : ℝ) : ℝ := 9/y^2
def layer (r : ℝ) : ℝ := 18 / r^3
def potential (r : ℝ) : ℝ := 18 * ((log r)^2 + 2 * log r + 2) / r

lemma layer_int {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable layer volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  unfold layer
  exact continuousOn_const.div (by fun_prop) fun t ht => by
    have := ha.trans_le ht.1
    positivity

lemma jump_int {T R : ℝ} (t : ℝ) (hT : 0 < T) (hTR : T ≤ R) :
    IntervalIntegrable (fun r => if t ≤ r then layer r else 0) volume T R := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hTR]
  have hu := (intervalIntegrable_iff_integrableOn_Icc_of_le hTR).mp (layer_int hT hTR)
  rw [show (fun r => if t ≤ r then layer r else 0) = (Set.Ici t).indicator layer by
    funext y;by_cases h : t ≤ y <;> simp [h]]
  exact hu.indicator measurableSet_Ici

lemma layer_single {T R t : ℝ} (hT : 0 < T) (hTR : T ≤ R) (ht : t ≤ R) :
    tailWeight (max T t) =
       (∫ r in T..R, if t ≤ r then layer r else 0) + tailWeight R := by
  let m := max T t
  have hm : 0 < m := hT.trans_le (le_max_left _ _)
  have he : m ≤ R := max_le hTR ht
  have hi : IntervalIntegrable (fun r => if t ≤ r then layer r else 0) volume T R := jump_int t hT hTR
  have hi' := hi.mono_set (show Set.uIcc T m ⊆ Set.uIcc T R by
    rw [Set.uIcc_of_le (le_max_left _ _),Set.uIcc_of_le hTR]
    exact Set.Icc_subset_Icc le_rfl he)
  have hi'' := hi.mono_set (show Set.uIcc m R ⊆ Set.uIcc T R by
    rw [Set.uIcc_of_le he,Set.uIcc_of_le hTR]
    exact Set.Icc_subset_Icc (le_max_left _ _) le_rfl)
  have hz : (∫ r in T..m, if t ≤ r then layer r else 0) = ∫ _ in T..m, (0:ℝ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (le_max_left _ _)
    intro r hr
    have hrt : ¬t ≤ r := by
      intro ht'
      exact hr.2.not_ge (max_le hr.1.le ht')
    exact if_neg hrt
  have hy : (∫ r in m..R, if t ≤ r then layer r else 0) = ∫ r in m..R, layer r := by
    apply intervalIntegral.integral_congr_Ioo_of_le he
    exact fun r hr => if_pos ((le_max_right _ _).trans hr.1.le)
  have hd : ∀ u ∈ Set.uIcc m R, HasDerivAt (fun r => -tailWeight r) (layer u) u := by
    rw [Set.uIcc_of_le he]
    intro u hu
    have hu0 := hm.trans_le hu.1
    have aux := ((hasDerivAt_const u (9:ℝ)).div ((hasDerivAt_id' u).pow 2)
      (by simp only [Pi.pow_apply];positivity)).neg
    convert! aux using 1
    unfold layer
    simp only [Pi.pow_apply]
    field_simp
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals hi' hi'', hz, hy,
    intervalIntegral.integral_const, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (layer_int hm he),
    smul_eq_mul]
  change tailWeight m = _
  ring

lemma pot_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun r => -potential r) (layer u * (u * (log u)^2)) u := by
  have ha := hasDerivAt_log hu.ne'
  have aux := (((((ha.pow 2).add (ha.const_mul 2)).add_const 2).const_mul 18).div
    (hasDerivAt_id' u) hu.ne').neg
  convert! aux using 1
  unfold layer
  simp only [Pi.pow_apply, Pi.add_apply]
  field_simp
  ring

lemma pot_integral {T R : ℝ} (hT : 0 < T) (hTR : T ≤ R) :
    (∫ r in T..R, layer r * (r * (log r)^2)) = potential T - potential R := by
  have hi : ContinuousOn (fun r => r * (log r)^2) (Set.uIcc T R) := by
    rw [Set.uIcc_of_le hTR]
    exact continuousOn_id.mul ((continuousOn_id.log fun r hr => (hT.trans_le hr.1).ne').pow 2)
  have hd : ∀ u ∈ Set.uIcc T R, HasDerivAt (fun r => -potential r)
      (layer u * (u * (log u)^2)) u := by
    rw [Set.uIcc_of_le hTR]
    exact fun u hu => pot_deriv (hT.trans_le hu.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((layer_int hT hTR).mul_continuousOn hi)]
  ring

variable {ι : Type*}

theorem finite_layer_bound (J : Finset ι) (g : ι → ℝ) (hl : LocalBound J g)
    {T : ℝ} (hT : 10^13 ≤ T) :
    ∑ i ∈ J, tailWeight (max T |g i|) * weight (g i) ≤ potential T := by
  classical
  have ht : 0 < T := by linarith
  obtain ⟨R,hR⟩ := (insert T (J.image (fun i => |g i|))).exists_le
  have hTR : T ≤ R := hR _ (Finset.mem_insert_self _ _)
  have hr : 0 < R := ht.trans_le hTR
  have hm (i : ι) (hi : i ∈ J) : |g i| ≤ R :=
    hR _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
  let f (i : ι) (r : ℝ) := (if |g i| ≤ r then layer r else 0) * weight (g i)
  have hf (i : ι) : IntervalIntegrable (f i) volume T R :=
    (jump_int |g i| ht hTR).mul_const _
  have hs : (∑ i ∈ J, tailWeight (max T |g i|) * weight (g i)) =
      (∫ r in T..R, ∑ i ∈ J, f i r) + tailWeight R * ∑ i ∈ J, weight (g i) := by
    rw [intervalIntegral.integral_finsetSum (fun i _ => hf i), Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp only [f]
    rw [layer_single ht hTR (hm i hi), add_mul, intervalIntegral.integral_mul_const]
  have hc : ContinuousOn (fun r => r * (log r)^2) (Set.uIcc T R) := by
    rw [Set.uIcc_of_le hTR]
    exact continuousOn_id.mul ((continuousOn_id.log fun r hr' => (ht.trans_le hr'.1).ne').pow 2)
  have hint : (∫ r in T..R, ∑ i ∈ J, f i r) ≤ potential T - potential R := by
    rw [← pot_integral ht hTR]
    have hfi : IntervalIntegrable (fun r => ∑ i ∈ J, f i r) volume T R := by
      convert! IntervalIntegrable.sum (s := J) (fun i _ => hf i) using 1
      funext y
      simp only [Finset.sum_apply]
    apply intervalIntegral.integral_mono_on hTR hfi ((layer_int ht hTR).mul_continuousOn hc)
    intro r hr'
    have hrr : 0 < r := ht.trans_le hr'.1
    have H := mul_le_mul_of_nonneg_left (weight_count J g hl (hT.trans hr'.1))
      (show 0 ≤ layer r by unfold layer;positivity)
    refine le_trans (le_of_eq ?_) H
    rw [Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by by_cases h : |g i| ≤ r <;> simp [f,h]
  have hb : tailWeight R * (∑ i ∈ J, weight (g i)) ≤ potential R := by
    have hm' := weight_count J g hl (hT.trans hTR)
    rw [Finset.filter_true_of_mem hm] at hm'
    refine (mul_le_mul_of_nonneg_left hm' (show 0 ≤ tailWeight R by unfold tailWeight;positivity)).trans ?_
    unfold tailWeight potential
    field_simp
    nlinarith [sq_nonneg (log R + 2)]
  rw [hs]
  linarith

end LayerCake

/-! ## 5. Truncation at 3/δ and the spectral estimate -/

section Coefficients
open MeasureTheory Real Chebyshev Filter
open scoped Topology

def coefficient (δ t : ℝ) : ℂ := (((1+δ:ℝ):ℂ)^rho t - 1)/rho t

lemma coefficient_le {δ : ℝ} (hd : 0 < δ) (t : ℝ) : ‖coefficient δ t‖ ≤ δ := by
  have he : coefficient δ t = ∫ y in (1:ℝ)..1+δ, (y:ℂ)^(rho t-1) := by
    rw [integral_cpow (Or.inl (by simp : (-1:ℝ)<(rho t-1).re)), sub_add_cancel,
        Complex.ofReal_one, Complex.one_cpow]
    rfl
  rw [he]
  have hi : ∀ y ∈ Set.uIoc (1:ℝ) (1+δ), ‖(y:ℂ)^(rho t-1)‖ ≤ 1 := by
    rw [Set.uIoc_of_le (by linarith)]
    intro y hy
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hy.1)]
    exact rpow_le_one_of_one_le_of_nonpos hy.1.le (by simp;norm_num)
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hi).trans_eq
    (by rw [abs_of_pos (by linarith : 0 < 1+δ-1)];ring)

lemma coefficient_decay {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (t : ℝ) :
    ‖coefficient δ t‖^2 ≤ tailWeight (max (3/δ) |t|) := by
  have hpos : 0 < 3/δ := by positivity
  have hm : 0 < max (3/δ) |t| := hpos.trans_le (le_max_left _ _)
  have he : ‖coefficient δ t‖ * max (3/δ) |t| ≤ 3 := by
    rcases le_total |t| (3/δ) with h|h
    · rw [max_eq_left h]
      exact (mul_le_mul_of_nonneg_right (coefficient_le hd t) hpos.le).trans_eq (by field_simp)
    · rw [max_eq_right h]
      have ht : |t| ≤ ‖rho t‖ := by simpa using Complex.abs_im_le_norm (rho t)
      have hr : 0 < ‖rho t‖ := (hpos.trans_le h).trans_le ht
      refine (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans ?_
      unfold coefficient
      rw [norm_div, div_mul_cancel₀ _ hr.ne']
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < 1+δ), re_rho,
        ← Real.sqrt_eq_rpow]
      have : √(1+δ) ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
      linarith
  apply (le_div_iff₀ (pow_pos hm 2)).mpr
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) he 2).trans_eq (by norm_num)

lemma log_large {r : ℝ} (hr : 10^13 ≤ r) : 14 ≤ log r := by
  rw [le_log_iff_exp_le (by linarith : 0 < r)]
  calc
    exp 14 = exp 1 ^ 14 := by rw [← exp_nat_mul];norm_num
    _ ≤ 3^14 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
    _ ≤ r := by linarith

structure Range (x δ : ℝ) : Prop where
  xbig : 10^13 ≤ x
  pos : 0 < δ
  small : δ ≤ 1/10^13
  prod : 3 ≤ δ*x

lemma Range.unit {x δ : ℝ} (h : Range x δ) : δ ≤ 1 := by linarith [h.small]
lemma Range.Tbig {x δ : ℝ} (h : Range x δ) : 10^13 ≤ 3/δ :=
  (le_div_iff₀ h.pos).mpr (by linarith [h.small])

lemma potential_bound {x δ : ℝ} (h : Range x δ) :
    potential (3/δ) ≤ 7 * δ * (log x)^2 := by
  have hδ := h.pos
  have hu : 3/δ ≤ x := (div_le_iff₀ hδ).mpr (by linarith [h.prod])
  have hl := log_large h.Tbig
  have hk := log_le_log (by positivity) hu
  calc
    _ = 6 * δ * ((log (3/δ))^2 + 2 * log (3/δ) + 2) := by unfold potential;field_simp;ring
    _ ≤ 7 * δ * (log (3/δ))^2 := by
      rw [mul_comm 6, mul_comm 7, mul_assoc δ, mul_assoc δ]
      apply mul_le_mul_of_nonneg_left _ hδ.le
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hk 2) (by positivity)

theorem weighted_zeros {ι : Type*} (J : Finset ι) (g : ι → ℝ) (hl : LocalBound J g)
    {x δ : ℝ} (h : Range x δ) :
    ∑ i ∈ J, ‖coefficient δ (g i)‖^2 * weight (g i) ≤ 7 * δ * (log x)^2 := by
  refine le_trans ?_ ((finite_layer_bound J g hl h.Tbig).trans (potential_bound h))
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (coefficient_decay h.pos h.unit (g i)) (weight_nonneg _)

theorem wave_bound {ι : Type*} (J : Finset ι) (g : ι → ℝ) (hl : LocalBound J g)
    {x δ : ℝ} (h : Range x δ) :
    mass J (fun i => coefficient δ (g i)) g x ≤ 35/2 * scale x δ := by
  refine (spectral_bound J _ g hl (by linarith [h.xbig] : 0 < x)).trans ?_
  refine (mul_le_mul_of_nonneg_left (weighted_zeros J g hl h) (by positivity : 0 ≤ 5/2*x^2)).trans_eq ?_
  unfold scale
  ring

end Coefficients

/-! ## 6. The small endpoint, Fatou's lemma and the elementary correction -/

section Endpoint
open MeasureTheory Real Chebyshev Filter
open scoped Topology

lemma small_energy {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1) :
    (∫ y in (1:ℝ)..2, (err psi δ y)^2) ≤ 4000*δ := by
  have hp : psi 4 ≤ 28 := by
    have := psi_le_const_mul_self (show (0:ℝ) ≤ 4 by norm_num)
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]
  have hs := shift_moment psi_mono psi_nonneg (show (1:ℝ) ≤ 2 by norm_num) hd hu
  norm_num at hs
  have hhi : IntervalIntegrable (inc psi δ) volume 1 2 :=
    (psi_mono.comp (mono_scale hd)).intervalIntegrable.sub psi_mono.intervalIntegrable
  calc
    _ ≤ ∫ y in (1:ℝ)..2, 56 * inc psi δ y + 8*δ := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (err_int psi_mono hd (by norm_num)) ((hhi.const_mul _).add intervalIntegrable_const) ?_
      intro y hy
      have h := inc_sq_bound psi_mono psi_nonneg (by norm_num : (1:ℝ) ≤ 2) hd hu hy
      norm_num at h
      have he : 0 ≤ inc psi δ y :=
        sub_nonneg.mpr (psi_mono (by nlinarith [hy.1] : y ≤ (1+δ)*y))
      have him : 0 ≤ δ*y := mul_nonneg hd (by linarith [hy.1])
      have hu' : δ*y ≤ 2*δ := by nlinarith [hy.2]
      have hq : (δ*y)^2 ≤ 4*δ := by
        nlinarith [pow_le_pow_left₀ him hu' 2]
      unfold err
      nlinarith [mul_le_mul_of_nonneg_right hp he, mul_nonneg he him]
    _ ≤ _ := by
      rw [intervalIntegral.integral_add (hhi.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left hp hd]

/-- A version of Fatou for a nonnegative integrable target dominated by
the almost everywhere limit of continuous nonnegative functions. -/
lemma fatou_bound {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (f : ℝ → ℝ) (hi : IntervalIntegrable f volume a b) (hn : ∀ t, 0 ≤ f t)
    (F : ℕ → ℝ → ℝ) (hc : ∀ n, Continuous (F n)) (hp : ∀ n t, 0 ≤ F n t)
    (hb : ∀ n, (∫ t in a..b, F n t) ≤ C)
    (he : ∀ᵐ t ∂volume.restrict (Set.Ioc a b),
      ∃ L, Tendsto (fun n => F n t) atTop (𝓝 L) ∧ f t ≤ L) :
    (∫ t in a..b, f t) ≤ C := by
  let μ := volume.restrict (Set.Ioc a b)
  let G (n : ℕ) (y : ℝ) := ENNReal.ofReal (F n y)
  have hme (n : ℕ) : Measurable (G n) := (hc n).measurable.ennreal_ofReal
  have hfi : Integrable f μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hi
  have hb' (n : ℕ) : (∫⁻ y, G n y ∂μ) ≤ ENNReal.ofReal C := by
    have hig : Integrable (F n) μ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp ((hc n).intervalIntegrable _ _)
    have h := hb n
    rw [intervalIntegral.integral_of_le hab] at h
    exact (ofReal_integral_eq_lintegral_ofReal hig
      (Filter.Eventually.of_forall (hp n))).symm.trans_le (ENNReal.ofReal_le_ofReal h)
  rw [intervalIntegral.integral_of_le hab, ← ENNReal.ofReal_le_ofReal_iff hC,
    ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall hn)]
  calc
    _ ≤ ∫⁻ t, liminf (fun n => G n t) atTop ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [he] with t ht
      obtain ⟨L,hL,hft⟩ := ht
      have hlim : Tendsto (fun n => G n t) atTop (𝓝 (ENNReal.ofReal L)) :=
        (ENNReal.continuous_ofReal.tendsto L).comp hL
      rw [hlim.liminf_eq]
      exact ENNReal.ofReal_le_ofReal hft
    _ ≤ liminf (fun n => ∫⁻ y, G n y ∂μ) atTop := lintegral_liminf_le hme
    _ ≤ _ := by
      exact (liminf_le_liminf (u := fun _ => ENNReal.ofReal C)
        (Filter.Eventually.of_forall hb')).trans_eq (liminf_const _)

def correction (y : ℝ) := -log (1 - 1/y^2) / 2

lemma correction_bound {y δ : ℝ} (hy : 2 ≤ y) (hd : 0 < δ) (hu : δ ≤ 1) :
    |correction ((1+δ)*y) - correction y| ≤ δ := by
  have hy0 : 0 < y := by linarith
  have hy2 : 4 ≤ y^2 := by nlinarith
  let u := 1 - 1 / y^2
  let v := 1 - 1 / ((1+δ)*y)^2
  have hu0 : 3/4 ≤ u := by
    unfold u
    have : 1/y^2 ≤ (1:ℝ)/4 := by gcongr
    linarith
  have huv : u ≤ v := by
    unfold u v
    apply sub_le_sub le_rfl
    gcongr
    nlinarith
  have hv : v-u ≤ δ := by
    have hq : 1 ≤ (1+δ)^2 := by nlinarith
    have e : v-u = ((1+δ)^2-1)/((1+δ)^2*y^2) := by
      unfold v u
      field_simp
      ring
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show 4 ≤ (1+δ)^2*y^2 by nlinarith) hd.le]
  have hu' : 0 < u := by linarith
  have hv' : 0 < v := by linarith
  have hh : v/u ≤ 1 + 2*δ := (div_le_iff₀ hu').mpr (by nlinarith)
  have hlog := log_le_sub_one_of_pos (div_pos hv' hu')
  rw [log_div hv'.ne' hu'.ne'] at hlog
  change |-log v/2 - -log u/2| ≤ _
  rw [abs_le]
  constructor <;> linarith [log_le_log hu' huv]

end Endpoint

/-! ## 7. Zeros, the explicit formula as a hypothesis and the use of RH -/

section ExplicitInput
open MeasureTheory Real Chebyshev Filter
open scoped Topology

/-- A sequence of zeros and a choice of finite cuts.
Repeated entries permit multiplicities. Only the displayed truncations are used. -/
structure ZeroData where
  z : ℕ → ℂ
  cut : ℕ → Finset ℕ
  zero : ∀ i, riemannZeta (z i) = 0
  strip : ∀ i, 0 < (z i).re ∧ (z i).re < 1

def zeroSum (Z : ZeroData) (n : ℕ) (y : ℝ) : ℂ :=
  ∑ i ∈ Z.cut n, (y:ℂ) ^ Z.z i / Z.z i

def mainTerm (y : ℝ) : ℝ := y - log (2*π) + correction y

/-- Symmetric von Mangoldt explicit formula, away from integers. -/
def ExplicitFormula (Z : ZeroData) : Prop :=
  ∀ y : ℝ, 1 < y → (∀ m : ℕ, y ≠ (m : ℝ)) →
    Tendsto (fun n => zeroSum Z n y) atTop (𝓝 ((mainTerm y - psi y : ℝ):ℂ))

/-- The nonnegative local sum coming from the real logarithmic derivative at 3+it. -/
def PoissonBound (Z : ZeroData) : Prop :=
  ∀ (n : ℕ) (t : ℝ), (∑ i ∈ Z.cut n, (3-(Z.z i).re) /
      ((3-(Z.z i).re)^2 + (t-(Z.z i).im)^2)) ≤ log (5+|t|)

def ordinate (Z : ZeroData) (i : ℕ) := (Z.z i).im

lemma critical (Z : ZeroData) (rh : RiemannHypothesis) (i : ℕ) :
    Z.z i = rho (ordinate Z i) := by
  obtain ⟨hl,hu⟩ := Z.strip i
  have hn : ¬∃ n : ℕ, Z.z i = -2 * (n + 1) := by
    rintro ⟨n,h⟩
    rw [h] at hl
    simp at hl
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : Z.z i ≠ 1 := fun h => by rw [h,Complex.one_re] at hu; exact lt_irrefl _ hu
  exact Complex.ext ((rh _ (Z.zero i) hn h1).trans (re_rho _).symm) (im_rho _).symm

lemma local_of_rh (Z : ZeroData) (rh : RiemannHypothesis) (P : PoissonBound Z)
    (n : ℕ) : LocalBound (Z.cut n) (ordinate Z) := by
  intro t
  refine le_trans (le_of_eq ?_) (P n t)
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := critical Z rh i
  rw [h,re_rho,im_rho]
  unfold poisson
  norm_num

def partialWave (Z : ZeroData) (δ : ℝ) (n : ℕ) :=
  wave (Z.cut n) (fun i => coefficient δ (ordinate Z i)) (ordinate Z)

lemma explicit_difference (Z : ZeroData) (rh : RiemannHypothesis)
    {δ y : ℝ} (hd : 0 < δ) (hy : 0 < y) (n : ℕ) :
    partialWave Z δ n y = zeroSum Z n ((1+δ)*y) - zeroSum Z n y := by
  unfold partialWave wave zeroSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [critical Z rh i, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (by linarith : 0 ≤ 1+δ) hy.le]
  unfold coefficient
  ring

lemma ae_avoid {μ : Measure ℝ} [NullSingletonClass μ] {a : ℝ} (ha : 0 < a) :
    ∀ᵐ y ∂μ, ∀ n : ℕ, a*y ≠ (n:ℝ) := by
  refine ae_all_iff.mpr fun n => ?_
  filter_upwards [μ.ae_ne ((n:ℝ)/a)] with y hy
  exact fun e => hy ((eq_div_iff ha.ne').mpr (by rw [mul_comm];exact e))

lemma ae_formula (Z : ZeroData) (rh : RiemannHypothesis)
    (E : ExplicitFormula Z) {x δ : ℝ} (hd : 0 < δ) :
    ∀ᵐ y ∂volume.restrict (Set.Ioc 2 x),
      Tendsto (fun n => partialWave Z δ n y) atTop
        (𝓝 ((inc correction δ y - err psi δ y : ℝ):ℂ)) := by
  let μ := (volume : Measure ℝ).restrict (Set.Ioc 2 x)
  have he : ∀ᵐ y ∂μ, ∀ n : ℕ, y ≠ (n:ℝ) := by
    simpa using ae_avoid (μ := μ) (a := 1) zero_lt_one
  filter_upwards [ae_restrict_mem measurableSet_Ioc, he,
    ae_avoid (μ := μ) (show 0 < 1+δ by linarith)] with y hy h1 h2
  have hy' : 1 < y := by linarith [hy.1]
  have hu : 1 < (1+δ)*y := by nlinarith
  have h := (E _ hu h2).sub (E _ hy' h1)
  simp_rw [explicit_difference Z rh hd (by linarith : 0 < y)]
  rw [show inc correction δ y - err psi δ y =
      (mainTerm ((1+δ)*y) - psi ((1+δ)*y)) - (mainTerm y - psi y) by
        unfold mainTerm inc err;unfold inc;ring, Complex.ofReal_sub]
  exact h

end ExplicitInput

/-! ## 8. From finite spectra to the mean square of prime increments -/

section Variance
open MeasureTheory Real Chebyshev Filter
open scoped Topology

lemma scale_nonneg {x δ : ℝ} (hd : 0 ≤ δ) : 0 ≤ scale x δ := by
  unfold scale;positivity

lemma reserve {x δ : ℝ} (h : Range x δ) :
    4000*δ + (x-2)*(2*δ^2) ≤ scale x δ := by
  have hx := h.xbig
  have hd := h.pos
  have hu := h.unit
  have hlog : 1 ≤ (log x)^2 := by nlinarith [log_large hx]
  calc
    _ ≤ 4000*δ + x*(2*δ) := by
      have hh : 2*δ^2 ≤ 2*δ := by nlinarith
      exact add_le_add le_rfl (mul_le_mul (by linarith) hh (by positivity) (by linarith))
    _ = δ*(4000+2*x) := by ring
    _ ≤ δ*x^2 := mul_le_mul_of_nonneg_left (by nlinarith [show 10000 ≤ x by linarith]) hd.le
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hlog

lemma almost_bound (Z : ZeroData) (rh : RiemannHypothesis)
    (E : ExplicitFormula Z) {x δ : ℝ} (h : Range x δ) :
    ∀ᵐ y ∂volume.restrict (Set.Ioc 2 x), ∃ L : ℝ,
      Tendsto (fun n => 2 * ‖partialWave Z δ n y‖^2 + 2*δ^2) atTop (𝓝 L) ∧
      (err psi δ y)^2 ≤ L := by
  filter_upwards [ae_formula Z rh E (x:=x) h.pos, ae_restrict_mem measurableSet_Ioc] with y ht hy
  refine ⟨_, ((ht.norm.pow 2).const_mul 2).add_const (2*δ^2), ?_⟩
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hc : |inc correction δ y| ≤ δ := correction_bound hy.1.le h.pos h.unit
  have hq := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs] at hq
  nlinarith [sq_nonneg (err psi δ y - 2*inc correction δ y)]

theorem psi_variance (Z : ZeroData) (rh : RiemannHypothesis)
    (E : ExplicitFormula Z) (P : PoissonBound Z)
    {x δ : ℝ} (h : Range x δ) : energy psi x δ ≤ 36 * scale x δ := by
  have hx : 2 ≤ x := by linarith [h.xbig]
  have hd := h.pos
  have hu := h.unit
  have hh : 0 ≤ scale x δ := scale_nonneg hd.le
  let F (n : ℕ) (y : ℝ) := 2 * ‖partialWave Z δ n y‖^2 + 2*δ^2
  have hc (n : ℕ) : Continuous (partialWave Z δ n) := wave_cont _ _ _
  have hF (n : ℕ) : Continuous (F n) :=
    (continuous_const.mul ((hc n).norm.pow 2)).add continuous_const
  have hbound (n : ℕ) : (∫ y in (2:ℝ)..x, F n y) ≤
      35 * scale x δ + (x-2)*(2*δ^2) := by
    have hi (a b : ℝ) : IntervalIntegrable (fun y => ‖partialWave Z δ n y‖^2) volume a b :=
      ((hc n).norm.pow 2).intervalIntegrable _ _
    have hv := wave_bound (Z.cut n) (ordinate Z) (local_of_rh Z rh P n) h
    have hl : (∫ y in (2:ℝ)..x, ‖partialWave Z δ n y‖^2) ≤ 35/2 * scale x δ :=
      (intervalIntegral.integral_mono_interval (show (0:ℝ) ≤ 2 by norm_num) hx le_rfl
        (Eventually.of_forall fun _ => sq_nonneg _) (hi 0 x)).trans hv
    unfold F
    rw [intervalIntegral.integral_add ((hi 2 x).const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
    linarith
  have hbig := fatou_bound hx (by
    have : 0 ≤ x-2 := by linarith
    positivity)
    _ (err_int psi_mono hd.le hx) (fun _ => sq_nonneg _) F hF
    (fun n t => by unfold F; positivity) hbound (almost_bound Z rh E h)
  unfold energy
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (err_int psi_mono hd.le (by norm_num : (1:ℝ) ≤ 2)) (err_int psi_mono hd.le hx)]
  linarith [small_energy hd.le hu,reserve h]

theorem theta_variance (Z : ZeroData) (rh : RiemannHypothesis)
    (E : ExplicitFormula Z) (P : PoissonBound Z)
    {x δ : ℝ} (h : Range x δ) : energy theta x δ ≤ 136 * scale x δ := by
  have ht := variance_transfer (by linarith [h.xbig] : 2 ≤ x) h.pos.le h.unit
    (psi_variance Z rh E P h)
  linarith

theorem paper_variance (Z : ZeroData) (rh : RiemannHypothesis)
    (E : ExplicitFormula Z) (P : PoissonBound Z)
    {x δ : ℝ} (hx : 10^13 ≤ x) (hd : 0 < δ) (hu : δ ≤ 1/10^13) (hprod : 3 ≤ δ*x) :
    (∫ y in (1:ℝ)..x, |theta ((1+δ)*y) - theta y - δ*y|^2) ≤ 202*δ*x^2*(log x)^2 := by
  simp_rw [sq_abs]
  have h := theta_variance Z rh E P (x:=x) (δ:=δ) ⟨hx,hd,hu,hprod⟩
  change energy theta x δ ≤ _
  refine h.trans ?_
  rw [show 202*δ*x^2*(log x)^2 = 202*scale x δ by unfold scale;ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) (scale_nonneg hd.le)

end Variance

/-! ## 9. Telescoping bounds for the Euler approximants -/

section GammaBound
open MeasureTheory Real Chebyshev Filter
open scoped Topology

def gv (u t : ℝ) (j : ℕ) := max (5+|t|) ((j:ℝ)+u+|t|/2)
def gammaTerm (u t : ℝ) (j : ℕ) : ℝ :=
  ((j:ℝ)+u) / (((j:ℝ)+u)^2+(t/2)^2)
def gammaApprox (u t : ℝ) (N : ℕ) : ℝ :=
  log (N:ℝ) - ∑ j ∈ Finset.range N, gammaTerm u t j

lemma log_progress {v : ℝ} (hv : 0 < v) :
    log (v+1) - log v ≤ 1/v := by
  rw [← log_div (by positivity) hv.ne']
  refine (log_le_sub_one_of_pos (by positivity)).trans_eq ?_
  field_simp
  ring

lemma gamma_step (u t : ℝ) (hu : 0 < u) (j : ℕ) :
    log (gv u t (j+1)) - log (gv u t j) ≤ gammaTerm u t j := by
  have hp : 0 < gv u t j := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  by_cases h : (j:ℝ)+1+u+|t|/2 ≤ 5+|t|
  · have e : gv u t (j+1) = 5+|t| := by
      unfold gv
      rw [Nat.cast_add,Nat.cast_one,max_eq_left h]
    rw [e]
    have hu : log (5+|t|) ≤ log (gv u t j) := log_le_log (by positivity) (le_max_left _ _)
    exact (sub_nonpos.mpr hu).trans (by unfold gammaTerm; positivity)
  have ha : |t|/2 ≤ (j:ℝ)+u := by linarith
  have hstep : gv u t (j+1) ≤ gv u t j + 1 := by
    unfold gv
    rw [Nat.cast_add,Nat.cast_one]
    exact max_le (by linarith [le_max_left (5+|t|) ((j:ℝ)+u+|t|/2)])
      (by linarith [le_max_right (5+|t|) ((j:ℝ)+u+|t|/2)])
  have hsucc : 0 < gv u t (j+1) := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  calc
    _ ≤ log (gv u t j + 1) - log (gv u t j) :=
      sub_le_sub (log_le_log hsucc hstep) le_rfl
    _ ≤ 1 / gv u t j := log_progress hp
    _ ≤ _ := by
      unfold gammaTerm
      rw [div_le_div_iff₀ hp (by positivity)]
      have hm := mul_le_mul_of_nonneg_left (le_max_right (5+|t|) ((j:ℝ)+u+|t|/2))
        (show 0 ≤ (j:ℝ)+u by positivity)
      unfold gv
      nlinarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ |t|/2 by positivity),sq_abs t]

lemma gamma_bound (u t : ℝ) (hu : 0 < u) (hb : u ≤ 7/2) (N : ℕ) (hn : 1 ≤ N) : gammaApprox u t N ≤ log (5+|t|) := by
  have hi := Finset.sum_le_sum (s:=Finset.range N) fun j _ => gamma_step u t hu j
  rw [Finset.sum_range_sub (fun j => log (gv u t j))] at hi
  have e : gv u t 0 = 5+|t| := by
    unfold gv
    rw [Nat.cast_zero,max_eq_left (by linarith [abs_nonneg t])]
  rw [e] at hi
  have hm : log (N:ℝ) ≤ log (gv u t N) :=
    log_le_log (by positivity) (le_trans (by linarith [abs_nonneg t]) (le_max_right _ _))
  unfold gammaApprox
  linarith

end GammaBound

/-! ## 10. The logarithmic derivative of ζ at real part three -/

section ZetaBound
open MeasureTheory Real Chebyshev Filter
open scoped Topology

def zTail (n : ℕ) : ℝ := 1 / max 2 (n:ℝ)
def lambdaC (n : ℕ) := (ArithmeticFunction.vonMangoldt n : ℂ)

lemma zeta_term {s : ℂ} (hs : s.re = 3) (n : ℕ) :
    ‖LSeries.term lambdaC s n‖ ≤ zTail n - zTail (n+1) := by
  by_cases hn : 2 ≤ n
  · have hn' : 0 < n := by omega
    have hc : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    have hp : 0 < (n:ℝ) := by linarith
    unfold zTail lambdaC
    rw [LSeries.term_of_ne_zero hn'.ne', norm_div, Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos hn' s, hs, show (n:ℝ)^(3:ℝ) = (n:ℝ)^3 by norm_cast, Nat.cast_add, Nat.cast_one,
      max_eq_right hc, max_eq_right (by linarith : 2 ≤ (n:ℝ)+1)]
    calc
      _ ≤ ((n:ℝ)-1)/(n:ℝ)^3 :=
        div_le_div_of_nonneg_right
          (ArithmeticFunction.vonMangoldt_le_log.trans (log_le_sub_one_of_pos hp)) (by positivity)
      _ ≤ _ := by
        field_simp
        nlinarith
  · have he : n = 0 ∨ n = 1 := by omega
    rcases he with rfl|rfl <;> norm_num [zTail,lambdaC,LSeries.term,max_def]

lemma zeta_log_bound {s : ℂ} (hs : s.re = 3) :
    ‖deriv riemannZeta s / riemannZeta s‖ ≤ 1/2 := by
  have hh : 1 < s.re := by linarith
  have hm : HasSum (LSeries.term lambdaC s) (LSeries lambdaC s) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt hh).hasSum
  have hl : ‖LSeries lambdaC s‖ ≤ 1/2 := by
    refine le_of_tendsto hm.tendsto_sum_nat.norm (Eventually.of_forall fun N => ?_)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (s:=Finset.range N)
      fun n _ => zeta_term hs n).trans ?_)
    rw [Finset.sum_range_sub' zTail]
    have hz : 0 ≤ zTail N := by unfold zTail; positivity
    have h0 : zTail 0 = 1/2 := by norm_num [zTail]
    linarith
  unfold lambdaC at hl
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hh,neg_div,norm_neg] at hl
  exact hl

end ZetaBound

/-! ## 11. An upper bound for Re(Γ′/Γ) from convergence of Γ itself -/

section GammaEuler
open MeasureTheory Real Chebyshev Filter
open scoped Topology

def gp (u t : ℝ) : ℂ := u + (t:ℂ)/2 * Complex.I
@[simp] lemma re_gp (u t : ℝ) : (gp u t).re = u := by simp [gp]
@[simp] lemma im_gp (u t : ℝ) : (gp u t).im = t/2 := by simp [gp]

lemma horizontal_deriv {f : ℂ → ℂ} {u t : ℝ}
    (hd : DifferentiableAt ℂ f (gp u t)) (hn : f (gp u t) ≠ 0) :
    HasDerivAt (fun x : ℝ => log ‖f (gp x t)‖) (logDeriv f (gp u t)).re u := by
  let c : ℂ := (t:ℂ)/2*Complex.I
  have he : HasDerivAt (fun z : ℂ => f (z+c)) (deriv f (gp u t)) (u:ℂ) := by
    simpa [Function.comp_def] using hd.hasDerivAt.comp (u:ℂ) ((hasDerivAt_id' (u:ℂ)).add_const c)
  have hc : f ((u:ℂ)+c) / f (gp u t) ∈ Complex.slitPlane := by
    change f (gp u t) / f (gp u t) ∈ _
    rw [div_self hn]
    exact Complex.one_mem_slitPlane
  have h := ((he.div_const (f (gp u t))).clog hc).real_of_complex
  change HasDerivAt (fun x : ℝ => (Complex.log (f (gp x t)/f (gp u t))).re)
    ((deriv f (gp u t)/f (gp u t))/(f (gp u t)/f (gp u t))).re u at h
  rw [div_self hn, div_one] at h
  have hh := h.add_const (log ‖f (gp u t)‖)
  refine hh.congr_of_eventuallyEq ?_
  have hcont : ContinuousAt (fun x : ℝ => f (gp x t)) u :=
    hd.continuousAt.comp (f:=fun x : ℝ => gp x t) (by unfold gp; fun_prop)
  filter_upwards [hcont.eventually_ne hn] with x hx
  change log ‖f (gp x t)‖ = (Complex.log (f (gp x t) / f (gp u t))).re + _
  rw [Complex.log_re,norm_div,log_div (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hn),
    sub_add_cancel]

def approxG (N : ℕ) (s : ℂ) := Complex.GammaSeq s N

lemma approxG_facts {s : ℂ} (hs : 0 < s.re) {N : ℕ} (hn : 1 ≤ N) :
    DifferentiableAt ℂ (approxG N) s ∧ approxG N s ≠ 0 ∧
    logDeriv (approxG N) s = Complex.log (N:ℂ) -
        ∑ j ∈ Finset.range (N+1), (s+(j:ℂ))⁻¹ := by
  have hn0 : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hf : (↑(N.factorial):ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  have hz : (N:ℂ)^s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hn0)
  have ha := (hasDerivAt_id' s).const_cpow (Or.inl hn0)
  let f (j : ℕ) (z : ℂ) := z+(j:ℂ)
  have h1 (j : ℕ) (_hj : j ∈ Finset.range (N+1)) : f j s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [f] at this
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have h2 (j : ℕ) (_hj : j ∈ Finset.range (N+1)) : DifferentiableAt ℂ (f j) s :=
    ((hasDerivAt_id' s).add_const _).differentiableAt
  have h3 := Finset.prod_ne_zero_iff.mpr h1
  have h4 := DifferentiableAt.fun_finsetProd h2
  have h5 := ha.differentiableAt.mul_const (N.factorial:ℂ)
  refine ⟨h5.div h4 h3,div_ne_zero (mul_ne_zero hz hf) h3,?_⟩
  unfold approxG Complex.GammaSeq
  rw [logDeriv_fun_div (f:=fun z : ℂ => (N:ℂ)^z * (N.factorial:ℂ))
    (g:=fun z => ∏ i ∈ Finset.range (N+1), f i z) s (mul_ne_zero hz hf) h3 h5 h4,logDeriv_mul_const _ _ hf,
    logDeriv_fun_prod h1 h2]
  congr 1
  · rw [logDeriv_apply,ha.deriv]
    field_simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    unfold f
    rw [logDeriv_apply, ((hasDerivAt_id' s).add_const (j:ℂ)).deriv,one_div]

lemma approxG_log_bound {u t : ℝ} (hu : 0 < u) (hb : u ≤ 7/2) {N : ℕ} (hn : 1 ≤ N) :
    (logDeriv (approxG N) (gp u t)).re ≤ log (5+|t|) := by
  have hh := approxG_facts (s:=gp u t) (by simpa) hn
  rw [hh.2.2, Complex.sub_re,Complex.log_re,Complex.norm_natCast,Complex.re_sum]
  have he (j : ℕ) : ((gp u t+(j:ℂ))⁻¹).re = gammaTerm u t j := by
    rw [Complex.inv_re,Complex.normSq_apply]
    simp only [Complex.add_re,Complex.add_im, Complex.natCast_re,Complex.natCast_im,
      re_gp,im_gp,add_zero,gammaTerm,add_comm u, sq]
  simp_rw [he]
  refine le_trans ?_ (gamma_bound u t hu hb (N+1) (by omega))
  unfold gammaApprox
  exact sub_le_sub (log_le_log (by positivity) (by norm_cast; omega)) le_rfl

def logG (f : ℂ → ℂ) (t x : ℝ) : ℝ := log ‖f (gp x t)‖

lemma approxG_slope (t : ℝ) {v : ℝ} (hl : 5/2 < v) (hu : v ≤ 7/2) {N : ℕ} (hn : 1 ≤ N) :
    (logG (approxG N) t v - logG (approxG N) t (5/2))/(v-5/2) ≤ log (5+|t|) := by
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (logG (approxG N) t)
      (logDeriv (approxG N) (gp x t)).re x := by
    obtain ⟨ha,hb,_⟩ := approxG_facts (s:=gp x t) (by simpa) hn
    exact horizontal_deriv ha hb
  obtain ⟨x,hx,h⟩ := exists_deriv_eq_slope (logG (approxG N) t) hl
    (fun x hx => (hd x (by linarith [hx.1])).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (by linarith [hx.1])).differentiableAt.differentiableWithinAt)
  have hp : 0 < x := by linarith [hx.1]
  rw [← h,(hd x hp).deriv]
  exact approxG_log_bound hp (by linarith [hx.2]) hn

lemma gamma_slope (t : ℝ) {v : ℝ} (hl : 5/2 < v) (hu : v ≤ 7/2) :
    (logG Complex.Gamma t v - logG Complex.Gamma t (5/2))/(v-5/2) ≤ log (5+|t|) := by
  have ht (x : ℝ) (hx : 0 < x) :
      Tendsto (fun n => logG (approxG n) t x) atTop (𝓝 (logG Complex.Gamma t x)) :=
    (Complex.GammaSeq_tendsto_Gamma (gp x t)).norm.log
      (norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simpa)))
  refine le_of_tendsto (((ht v (by linarith)).sub (ht (5/2) (by norm_num))).div_const (v-5/2)) ?_
  filter_upwards [eventually_ge_atTop 1] with N hn
  exact approxG_slope t hl hu hn

theorem gamma_log_bound (t : ℝ) :
    (logDeriv Complex.Gamma (gp (5/2) t)).re ≤ log (5+|t|) := by
  have hp : 0 < (gp (5/2) t).re := by simp
  have hd : DifferentiableAt ℂ Complex.Gamma (gp (5/2) t) := by
    apply Complex.differentiableAt_Gamma
    intro m hm
    rw [hm] at hp
    simp at hp
    exact (Nat.cast_nonneg (α:=ℝ) m).not_gt hp
  have hh := horizontal_deriv hd (Complex.Gamma_ne_zero_of_re_pos hp)
  refine le_of_tendsto hh.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with d hd1 hd2
  change 0 < d at hd1
  change d < 1 at hd2
  have h := gamma_slope t (v:=5/2+d) (by linarith) (by linarith)
  rw [add_sub_cancel_left,div_eq_inv_mul] at h
  exact h

end GammaEuler

/-! ## 12. The logarithmic derivative of ξ and the second explicit hypothesis -/

section Xi
open MeasureTheory Real Chebyshev Filter
open scoped Topology

def line3 (t : ℝ) : ℂ := 3+(t:ℂ)*Complex.I
@[simp] lemma re_line3 (t : ℝ) : (line3 t).re = 3 := by simp [line3]
@[simp] lemma im_line3 (t : ℝ) : (line3 t).im = t := by simp [line3]

/-- Product expression for ξ, used only in the open half-plane Re s > 1. -/
def xiRight (s : ℂ) : ℂ :=
  (s-1)*Complex.exp (s*(-(log π:ℂ)/2))*Complex.Gamma (1+s/2)*riemannZeta s

lemma xi_deriv (t : ℝ) :
    logDeriv xiRight (line3 t) = (line3 t-1)⁻¹ + (-(log π:ℂ)/2) +
      logDeriv Complex.Gamma (gp (5/2) t) * (1/2) + logDeriv riemannZeta (line3 t) := by
  let s := line3 t
  let p (z : ℂ) := z-1
  let b := -(log π:ℂ)/2
  let e (z : ℂ) := Complex.exp (z*b)
  let a (z : ℂ) := 1+z/2
  let g := Complex.Gamma ∘ a
  have hs : s.re = 3 := re_line3 t
  have hs1 : s ≠ 1 := fun h => by rw [h,Complex.one_re] at hs; norm_num at hs
  have hpa : a s = gp (5/2) t := by unfold a s line3 gp;push_cast;ring
  have hpos : 0 < (a s).re := by rw [hpa,re_gp];norm_num
  have hn : p s ≠ 0 := sub_ne_zero.mpr hs1
  have hd : HasDerivAt p 1 s := (hasDerivAt_id' s).sub_const 1
  have hen : e s ≠ 0 := Complex.exp_ne_zero _
  have hed : HasDerivAt e (e s*b) s := by
    simpa [e] using ((hasDerivAt_id' s).mul_const b).cexp
  have han : HasDerivAt a (1/2) s := ((hasDerivAt_id' s).div_const 2).const_add 1
  have hgn : g s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hpos
  have hga : DifferentiableAt ℂ Complex.Gamma (a s) := by
    apply Complex.differentiableAt_Gamma
    intro m hm
    rw [hm,Complex.neg_re,Complex.natCast_re] at hpos
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hgd := hga.comp s han.differentiableAt
  have hzn := riemannZeta_ne_zero_of_one_lt_re (s:=s) (by linarith)
  have hzd := differentiableAt_riemannZeta hs1
  have hpe := hd.differentiableAt.mul hed.differentiableAt
  have hpeg := hpe.mul hgd
  change logDeriv (fun z => p z * e z * g z * riemannZeta z) s = _
  rw [logDeriv_fun_mul (f:=fun z => p z * e z * g z) (g:=riemannZeta) s
        (mul_ne_zero (mul_ne_zero hn hen) hgn) hzn hpeg hzd,
      logDeriv_fun_mul (f:=fun z => p z * e z) (g:=g) s (mul_ne_zero hn hen) hgn hpe hgd,
      logDeriv_fun_mul (f:=p) (g:=e) s hn hen hd.differentiableAt hed.differentiableAt]
  have he : logDeriv e s = b := by rw [logDeriv_apply,hed.deriv];field_simp
  have hp : logDeriv p s = (s-1)⁻¹ := by rw [logDeriv_apply,hd.deriv,one_div]
  have hg : logDeriv g s = logDeriv Complex.Gamma (gp (5/2) t)*(1/2) := by
    unfold g
    rw [logDeriv_comp hga han.differentiableAt,han.deriv,hpa]
  rw [hp,he,hg]

lemma xi_log_bound (t : ℝ) : (logDeriv xiRight (line3 t)).re ≤ log (5+|t|) := by
  have hg := gamma_log_bound t
  have hz : (logDeriv riemannZeta (line3 t)).re ≤ 1/2 :=
    (Complex.re_le_norm _).trans (zeta_log_bound (re_line3 t))
  have hl : 1 ≤ log π := (le_log_iff_exp_le pi_pos).mpr (exp_one_lt_three.trans pi_gt_three).le
  have hw : 1 ≤ log (5+|t|) := (le_log_iff_exp_le (by positivity)).mpr
    (by linarith [exp_one_lt_three,abs_nonneg t])
  have hr : ((line3 t - 1)⁻¹).re ≤ 1/2 := by
    rw [Complex.inv_re,Complex.normSq_apply]
    norm_num
    rw [div_le_div_iff₀ (by nlinarith [sq_nonneg t]) (by norm_num)]
    nlinarith [sq_nonneg t]
  rw [xi_deriv]
  simp only [Complex.add_re, ← div_eq_mul_one_div, Complex.div_ofNat_re, Complex.neg_re,Complex.ofReal_re]
  linarith

/-- The real part of the partial fraction identity for ξ'/ξ on the line Re s = 3.
Here the zeros in Z.z must occur with their multiplicities. -/
def HadamardReal (Z : ZeroData) : Prop :=
  ∀ t : ℝ, HasSum (fun i => ((line3 t - Z.z i)⁻¹).re) (logDeriv xiRight (line3 t)).re

lemma real_kernel (z : ℂ) (t : ℝ) :
    ((line3 t - z)⁻¹).re = (3-z.re)/((3-z.re)^2+(t-z.im)^2) := by
  rw [Complex.inv_re,Complex.normSq_apply]
  simp only [Complex.sub_re,re_line3,im_line3,Complex.sub_im,sq]

theorem poisson_of_hadamard (Z : ZeroData) (H : HadamardReal Z) : PoissonBound Z := by
  intro n t
  have ha := H t
  simp_rw [real_kernel] at ha
  have hs := ha.summable.sum_le_tsum (Z.cut n) (fun i _ => by
    have hu := (Z.strip i).2
    exact div_nonneg (by linarith) (by positivity))
  rw [ha.tsum_eq] at hs
  exact hs.trans (xi_log_bound t)

/-- Reduction of the paper's mean square estimate to two identities for the same zeros. -/
theorem variance_from_identities (rh : RiemannHypothesis)
    (Z : ZeroData) (E : ExplicitFormula Z) (H : HadamardReal Z)
    {x δ : ℝ} (hx : 10^13 ≤ x) (hd : 0 < δ) (hu : δ ≤ 1/10^13) (hprod : 3 ≤ δ*x) :
    (∫ y in (1:ℝ)..x, |theta ((1+δ)*y) - theta y - δ*y|^2) ≤ 202*δ*x^2*(log x)^2 :=
  paper_variance Z rh E (poisson_of_hadamard Z H) hx hd hu hprod

end Xi

/-! ## 13. A prime in a prescribed band -/

section Band
open MeasureTheory Real Chebyshev Filter
open scoped Topology

lemma band_lower {A B H δ : ℝ} (hb : 1 ≤ A) (ha : 5*B/6 ≤ A)
    (he : H = B-A) (hh : 0 < H) (hd : 0 < δ) (hp : δ*B = 3*H/4)
    (hbad : theta B - theta A ≤ H/2) :
    H^3/256 ≤ energy theta B δ := by
  have huv : A ≤ A+H/4 := by linarith
  have hvb : A+H/4 ≤ B := by linarith
  have hu : 1 ≤ B := by linarith
  have hpoint (y : ℝ) (hy : y ∈ Set.Icc A (A+H/4)) : (H/8)^2 ≤ (err theta δ y)^2 := by
    have hu' : δ*y ≤ 3*H/4 := (mul_le_mul_of_nonneg_left (hy.2.trans hvb) hd.le).trans_eq hp
    have hl : 5*H/8 ≤ δ*y := by
      linarith [mul_le_mul_of_nonneg_left (ha.trans hy.1) hd.le]
    have hby : (1+δ)*y ≤ B := by linarith [hy.2]
    have herr : err theta δ y ≤ -(H/8) := by
      unfold err inc
      linarith [theta_mono hby,theta_mono hy.1]
    nlinarith
  calc
    _ = ∫ _y in A..(A+H/4), (H/8)^2 := by
      rw [intervalIntegral.integral_const,smul_eq_mul];ring
    _ ≤ ∫ y in A..(A+H/4), (err theta δ y)^2 :=
      intervalIntegral.integral_mono_on huv intervalIntegrable_const
        (err_int theta_mono hd.le huv) hpoint
    _ ≤ _ := intervalIntegral.integral_mono_interval hb huv hvb
      (Eventually.of_forall fun _ => sq_nonneg _) (err_int theta_mono hd.le hu)

/-- Band lemma of Section 3, with a slightly smaller admissible threshold. -/
theorem band (rh : RiemannHypothesis) (Z : ZeroData) (E : ExplicitFormula Z)
    (H₀ : HadamardReal Z) {A B H : ℝ} (he : H = B-A) (hh : 0 < H)
    (ha : 5*B/6 ≤ A) (h : Range B (3*H/(4*B)))
    (hw : 26112*B*(log B)^2 < H^2) : H/2 < theta B - theta A := by
  have hB := h.xbig
  have hb : 1 ≤ A := by linarith
  have hb' : 0 < B := by linarith
  have hp : (3*H/(4*B))*B = 3*H/4 := by field_simp
  by_contra! hbad
  have hl := band_lower hb ha he hh h.pos hp hbad
  have hu := theta_variance Z rh E (poisson_of_hadamard Z H₀) h
  have heq : scale B (3*H/(4*B)) = 3*H/4 * B * (log B)^2 := by
    unfold scale
    rw [sq B,← mul_assoc,hp]
  rw [heq] at hu
  linarith [mul_lt_mul_of_pos_left hw hh]

theorem prime_of_theta {A B : ℝ} (ha : 0 ≤ A) (hb : A ≤ B) (ht : theta A < theta B) :
    ∃ p : ℕ, Nat.Prime p ∧ A < p ∧ (p:ℝ) ≤ B := by
  by_contra! h
  have he : Nat.primesLE ⌊B⌋₊ = Nat.primesLE ⌊A⌋₊ := by
    ext p
    rw [Nat.mem_primesLE,Nat.mem_primesLE,Nat.le_floor_iff ha,Nat.le_floor_iff (ha.trans hb)]
    exact ⟨fun ⟨hp,hq⟩ => ⟨le_of_not_gt (fun hl => (h p hq hl).not_ge hp),hq⟩,
      fun ⟨hp,hq⟩ => ⟨hp.trans hb,hq⟩⟩
  rw [theta_eq_sum_primesLE A,theta_eq_sum_primesLE B,he] at ht
  exact lt_irrefl _ ht

theorem paper_band (rh : RiemannHypothesis) (Z : ZeroData) (E : ExplicitFormula Z)
    (H₀ : HadamardReal Z) {A B H : ℝ} (he : H = B-A) (hh : 0 < H)
    (ha : 5*B/6 ≤ A) (h : Range B (3*H/(4*B)))
    (hw : 38784*B*(log B)^2 < H^2) :
    H/2 < theta B - theta A ∧ ∃ p : ℕ, Nat.Prime p ∧ A < p ∧ (p:ℝ) ≤ B := by
  have hb : 0 ≤ B := by linarith [h.xbig]
  have hw' : 26112*B*(log B)^2 < H^2 := by
    linarith [show 0 ≤ B*(log B)^2 by positivity]
  have ht := band rh Z E H₀ he hh ha h hw'
  exact ⟨ht,prime_of_theta (by linarith) (by linarith) (by linarith)⟩

end Band

/-! ## 14. Choosing the last prime for a given deficiency -/

section LastPrime
open MeasureTheory Real Chebyshev Filter
open scoped Topology

lemma large_log_sq {X B : ℝ} (hx : 10^64 ≤ X) (hb : 1 ≤ B) (hbx : B ≤ X) :
    (log B)^2 ≤ X/10^56 := by
  have hp : 0 < X := by linarith
  have hr : 10^32 ≤ √X := by
    exact (Real.le_sqrt (by norm_num) hp.le).mpr (by norm_num at hx ⊢;exact hx)
  have he : log (√X/10^32) = log X/2 - 32*log 10 := by
    rw [log_div (by positivity) (by norm_num),log_pow,log_sqrt hp.le];norm_num
  have ha := log_le_sub_one_of_pos (show (0:ℝ) < √X/10^32 by positivity)
  have ht := log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)
  have hm := log_le_log (by linarith : 0 < B) hbx
  have hu : log B ≤ √X/10^28 := by linarith
  have hs := pow_le_pow_left₀ (log_nonneg hb) hu 2
  rw [div_pow,sq_sqrt hp.le] at hs
  norm_num at hs ⊢
  exact hs

lemma wide_at_scale {X B H : ℝ} (hx : 10^64 ≤ X)
    (hb : 1 ≤ B) (hbx : B ≤ X) (hH : X/10^16 < H) : 38784*B*(log B)^2 < H^2 := by
  have hp : 0 < X := by linarith
  have hs := large_log_sq hx hb hbx
  calc
    _ ≤ 38784*X*(X/10^56) := mul_le_mul
      (mul_le_mul_of_nonneg_left hbx (by norm_num)) hs (sq_nonneg _) (by positivity)
    _ < (X/10^16)^2 := by nlinarith [sq_pos_of_pos hp]
    _ < _ := by nlinarith [(show 0 < H by linarith)]

theorem short_prime (rh : RiemannHypothesis) (Z : ZeroData)
    (E : ExplicitFormula Z) (H₀ : HadamardReal Z) {X A B : ℝ}
    (hx : 10^64 ≤ X) (ha : 99/100*X < A) (hb : B < X)
    (hl : X/10^16 < B-A) (hu : B-A < 6*X/10^16) :
    ∃ p : ℕ, Nat.Prime p ∧ A < p ∧ (p:ℝ) ≤ B := by
  have hp : 0 < X := by linarith
  have hp' : 0 < B := by linarith
  have hab : 0 < B-A := by linarith
  have h : Range B (3*(B-A)/(4*B)) := by
    constructor
    · linarith
    · positivity
    · rw [div_le_iff₀ (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ B-A by linarith) hp'.le]
  exact (paper_band rh Z E H₀ rfl hab (by linarith) h
    (wide_at_scale hx (by linarith) hb.le hl)).2

/-- Last-prime choice, including the direction of both excess endpoints. -/
theorem last_prime (rh : RiemannHypothesis) (Z : ZeroData)
    (E : ExplicitFormula Z) (H₀ : HadamardReal Z) {S D U : ℝ}
    (hd : 0 < D) (hs : 0 < S) (hx : 10^64 ≤ S/D)
    (hl : 5/10^15 < U/S) (hu : U/S < 2/10^14) :
    ∃ q : ℕ, Nat.Prime q ∧ (99/100)*(S/D) < q ∧ (q:ℝ) < S/D ∧
      (95/100)*U ≤ S - D*q ∧ S-D*q < (98/100)*U := by
  rw [lt_div_iff₀ hs] at hl
  rw [div_lt_iff₀ hs] at hu
  let A := (S-98/100*U)/D
  let B := (S-95/100*U)/D
  have ha : 99/100*(S/D) < A := by
    unfold A
    rw [← mul_div_assoc,div_lt_div_iff_of_pos_right hd]
    linarith
  have hb : B < S/D := by
    unfold B
    rw [div_lt_div_iff_of_pos_right hd]
    linarith
  have hh : B-A = (3/100*U)/D := by unfold B A;ring
  have h₁ : S/D/10^16 < B-A := by
    rw [hh,div_right_comm,div_lt_div_iff_of_pos_right hd]
    linarith
  have h₂ : B-A < 6*(S/D)/10^16 := by
    rw [hh,← mul_div_assoc,div_right_comm (6*S),div_lt_div_iff_of_pos_right hd]
    linarith
  obtain ⟨q,hq,hqa,hqb⟩ := short_prime rh Z E H₀ hx ha hb h₁ h₂
  refine ⟨q,hq,ha.trans hqa,hqb.trans_lt hb,?_⟩
  unfold A at hqa
  unfold B at hqb
  rw [le_div_iff₀ hd] at hqb
  rw [div_lt_iff₀ hd] at hqa
  constructor <;> linarith

end LastPrime

/-! ## 15. Primitive weird numbers and deletion of one prime factor -/

section Primitive
open MeasureTheory Real Chebyshev Filter
open scoped Topology

def sigma (n : ℕ) := ∑ d ∈ n.divisors, d

def PrimitiveWeird (n : ℕ) : Prop :=
  Nat.Weird n ∧ ∀ d ∈ n.properDivisors, ¬ Nat.Weird d

def AllDeficient (n : ℕ) : Prop := ∀ d ∈ n.properDivisors, Nat.Deficient d

lemma primitive_of_deficient {n : ℕ} (hw : Nat.Weird n) (hd : AllDeficient n) :
    PrimitiveWeird n := by
  refine ⟨hw,fun d h w => ?_⟩
  exact (not_lt.mpr (hd d h).le) w.1

lemma sigma_prime {q : ℕ} (hq : Nat.Prime q) : sigma q = q+1 := by
  simp [sigma,hq.divisors,Ne.symm hq.ne_one,add_comm]

lemma sigma_mul {a b : ℕ} (h : Nat.Coprime a b) : sigma (a*b) = sigma a * sigma b :=
  h.sum_divisors_mul

lemma sigma_succ {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
    sigma (p^(e+1)) = p*sigma (p^e)+1 := by
  unfold sigma
  rw [Nat.sum_divisors_prime_pow hp,Nat.sum_divisors_prime_pow hp,Finset.sum_range_succ',
    Finset.mul_sum]
  simp [pow_succ']

lemma deficient_iff {n : ℕ} : Nat.Deficient n ↔ sigma n < 2*n := by
  unfold Nat.Deficient sigma
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

lemma deficient_dvd {m n : ℕ} (hn : Nat.Deficient n) (hd : m ∣ n) : Nat.Deficient m := by
  have hn' := hn.pos
  have hm : 0 < m := Nat.pos_of_dvd_of_pos hd hn'
  have ha := Nat.abundancyIndex_le_of_dvd hn'.ne' hd
  rw [Nat.abundancyIndex,Nat.abundancyIndex,div_le_div_iff₀ (by positivity) (by positivity)] at ha
  norm_cast at ha
  change sigma m * n ≤ sigma n * m at ha
  apply deficient_iff.mpr
  have h := ha.trans_lt (Nat.mul_lt_mul_of_pos_right (deficient_iff.mp hn) hm)
  exact lt_of_mul_lt_mul_right (by convert h using 1;ring) hn'.le

/-- Bounding the divisor sum of each full prime power in m is enough for deletion. -/
def PowerCap (m q : ℕ) : Prop :=
  ∀ (p e : ℕ), Nat.Prime p → p^(e+1) ∣ m → sigma (p^(e+1)) ≤ q+1

lemma deficient_after_delete {m q p : ℕ} (hm : Nat.Deficient m) (hq : Nat.Prime q)
    (hc : Nat.Coprime m q) (hcap : PowerCap m q) (hp : Nat.Prime p) (hpm : p ∣ m) :
    Nat.Deficient ((m*q)/p) := by
  obtain ⟨e,b,hb,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.pos.ne' p hp.ne_one
  cases e with
  | zero => simp only [pow_zero,one_mul] at he; exact (hb (he ▸ hpm)).elim
  | succ e =>
    have hcut := hcap p e hp (by rw [he];exact dvd_mul_right _ _)
    have hpb := hp.coprime_iff_not_dvd.mpr hb
    have hc' : Nat.Coprime (p^e*b) q := by
      apply hc.of_dvd_left
      rw [he,pow_succ',mul_assoc]
      exact dvd_mul_left _ _
    have hdef := deficient_iff.mp hm
    rw [he,sigma_mul (hpb.pow_left _)] at hdef
    have hcost : p * sigma (p^e) * (q+1) ≤ sigma (p^(e+1))*q := by
      rw [sigma_succ hp] at hcut ⊢
      nlinarith
    have hmul := Nat.mul_le_mul_right (sigma b) hcost
    have hmain := Nat.mul_lt_mul_of_pos_right hdef hq.pos
    have he' : (m*q)/p = p^e*b*q := by
      rw [he,pow_succ',mul_assoc,mul_assoc,Nat.mul_div_cancel_left _ hp.pos,mul_assoc]
    rw [he',deficient_iff,sigma_mul hc',sigma_prime hq,sigma_mul (hpb.pow_left _)]
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le p)
    rw [pow_succ' p e] at hmain
    rw [pow_succ' p e] at hmul
    linarith

theorem deletion {m q : ℕ} (hm : Nat.Deficient m) (hq : Nat.Prime q)
    (hc : Nat.Coprime m q) (hcap : PowerCap m q) : AllDeficient (m*q) := by
  intro d hd
  obtain ⟨hdv,hlt⟩ := Nat.mem_properDivisors.mp hd
  have hn : m*q/d ≠ 1 := fun h => by
    have h' := Nat.div_mul_cancel hdv
    rw [h,one_mul] at h'
    exact hlt.ne h'
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hn
  have hmul := (Nat.dvd_div_iff_mul_dvd hdv).mp hpd
  have hpn := dvd_trans (dvd_mul_left p d) hmul
  have hdp : d ∣ m*q/p := (Nat.dvd_div_iff_mul_dvd hpn).mpr (by rw [mul_comm];exact hmul)
  apply deficient_dvd _ hdp
  rcases hp.dvd_mul.mp hpn with hm'|hq'
  · exact deficient_after_delete hm hq hc hcap hp hm'
  · have he := (Nat.prime_dvd_prime_iff_eq hp hq).mp hq'
    rw [he,Nat.mul_div_cancel _ hq.pos]
    exact hm

end Primitive

/-! ## 16. Complementary sums and the two strict cutoffs -/

section Excess
open MeasureTheory Real Chebyshev Filter
open scoped Topology

def cutoff (m : ℕ) (u : ℝ) := m.divisors.filter fun d : ℕ => (d:ℝ) < u
def smallSum (m : ℕ) (u : ℝ) := ∑ d ∈ cutoff m u, (d:ℝ)

lemma two_cutoffs {m q : ℕ} (hm : 0 < m) (hq : Nat.Prime q)
    {U V E : ℝ} (hu : E < U) (hv : E < q*V) {s : Finset ℕ}
    (hs : s ⊆ (m*q).divisors) (he : ∀ d ∈ s, (d:ℝ) ≤ E) :
    (∑ d ∈ s, (d:ℝ)) ≤ smallSum m U + q*smallSum m V := by
  let T := (cutoff m V).image (fun d => q*d)
  have hp := hq.pos
  have hn : (0:ℝ) < q := by exact_mod_cast hp
  have sub : s ⊆ cutoff m U ∪ T := by
    intro d hd
    have hdiv := (Nat.mem_divisors.mp (hs hd)).1
    have hle := he d hd
    rw [Finset.mem_union]
    by_cases h : q ∣ d
    · right
      obtain ⟨r,rfl⟩ := h
      rw [mul_comm m] at hdiv
      have hr := (Nat.mul_dvd_mul_iff_left hp).mp hdiv
      rw [Nat.cast_mul] at hle
      exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hr,hm.ne'⟩,lt_of_mul_lt_mul_left (hle.trans_lt hv) hn.le⟩,rfl⟩
    · have hdm := (hq.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_right hdiv
      exact Or.inl (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdm,hm.ne'⟩,hle.trans_lt hu⟩)
  have ht : (∑ d ∈ T, (d:ℝ)) = q*smallSum m V := by
    unfold T smallSum
    rw [Finset.sum_image (mul_right_injective₀ hp.ne').injOn,Finset.mul_sum]
    simp
  calc
    _ ≤ ∑ d ∈ cutoff m U ∪ T, (d:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => Nat.cast_nonneg _)
    _ ≤ (∑ d ∈ cutoff m U ∪ T, (d:ℝ)) + ∑ d ∈ cutoff m U ∩ T, (d:ℝ) :=
      le_add_of_nonneg_right (by positivity)
    _ = _ := by rw [Finset.sum_union_inter,ht];rfl

theorem excess_test {n : ℕ} {E : ℝ} (he : (sigma n:ℝ) = 2*n+E) (hp : 0 < E)
    (hl : ∀ s ⊆ n.divisors, (∀ d ∈ s, (d:ℝ) ≤ E) → (∑ d ∈ s, (d:ℝ)) < E) :
    Nat.Weird n := by
  refine ⟨Nat.abundant_iff_sum_divisors.mpr ?_,?_⟩
  · have h : 2*(n:ℝ) < sigma n := by linarith
    change 2*n < sigma n
    exact_mod_cast h
  rintro ⟨_,s,hs,hsum⟩
  let T := n.properDivisors \ s
  have sub : T ⊆ n.divisors :=
    Finset.Subset.trans Finset.sdiff_subset Nat.properDivisors_subset_divisors
  have h : ∑ d ∈ T, (d:ℝ) = E := by
    have hn : (∑ d ∈ T, d) + n + n = sigma n := by
      have h₁ := Finset.sum_sdiff (f:=fun d => d) hs
      rw [hsum] at h₁
      unfold sigma
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      exact congrArg (· + n) h₁
    have hr := congrArg (fun r : ℕ => (r:ℝ)) hn
    push_cast at hr
    linarith
  have hle (d : ℕ) (hd : d ∈ T) : (d:ℝ) ≤ E :=
    (Finset.single_le_sum (f:=fun r : ℕ => (r:ℝ)) (fun _ _ => Nat.cast_nonneg _) hd).trans_eq h
  exact h.not_lt (hl T sub hle)

theorem finish {m q : ℕ} (hm : Nat.Deficient m) (hq : Nat.Prime q)
    (hc : Nat.Coprime m q) (cap : PowerCap m q) {E U V : ℝ}
    (he : (sigma (m*q):ℝ) = 2*↑(m*q)+E) (hu : 0 < U)
    (hl : 95/100*U ≤ E) (hh : E < 98/100*U)
    (hv : 99/100*U < q*V) (hw : q*V < 102/100*U)
    (hsu : smallSum m U < 46/100*U) (hsv : smallSum m V < 46/100*V) :
    PrimitiveWeird (m*q) ∧ AllDeficient (m*q) ∧
      (m*q).primeFactors.card = m.primeFactors.card + 1 := by
  have hd := deletion hm hq hc cap
  have hn : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hw' : Nat.Weird (m*q) := by
    apply excess_test he (by linarith)
    intro s sub hh'
    have h₁ := two_cutoffs (U:=U) (V:=V) hm.pos hq (by linarith) (by linarith) sub hh'
    linarith [mul_lt_mul_of_pos_left hsv hn]
  refine ⟨primitive_of_deficient hw' hd,hd,?_⟩
  have hq' : q ∉ m.primeFactors :=
    fun h => (hq.coprime_iff_not_dvd.mp hc.symm) (Nat.mem_primeFactors.mp h).2.1
  rw [Nat.primeFactors_mul hm.pos.ne' hq.ne_zero,hq.primeFactors,
    Finset.union_comm,Finset.singleton_union,Finset.card_insert_of_notMem hq']

end Excess

/-! ## 17. A sufficient arithmetic condition for infinitude -/

section Reduction
open MeasureTheory Real Chebyshev Filter
open scoped Topology

def deficit (m : ℕ) : ℝ := 2*(m:ℝ) - (sigma m:ℝ)
def center (m : ℕ) : ℝ := (sigma m:ℝ)/deficit m

/-- Conditions on a deficient prefix before the final prime is chosen.
The only data are m and the two real cutoffs. -/
structure Ready (m : ℕ) (U V : ℝ) : Prop where
  defic : Nat.Deficient m
  large : 10^64 ≤ center m
  low : 5/10^15 < U/(sigma m:ℝ)
  high : U/(sigma m:ℝ) < 2/10^14
  vpos : 0 < V
  near₁ : U ≤ center m*V
  near₂ : center m*V < 102/100*U
  mass₁ : smallSum m U < 46/100*U
  mass₂ : smallSum m V < 46/100*V
  cap : ∀ p e : ℕ, Nat.Prime p → p^(e+1) ∣ m →
    (sigma (p^(e+1)):ℝ) ≤ 99/100*center m + 1

lemma deficit_pos {m : ℕ} (h : Nat.Deficient m) : 0 < deficit m := by
  unfold deficit
  apply sub_pos.mpr
  exact_mod_cast deficient_iff.mp h

lemma sigma_pos {m : ℕ} (hm : 0 < m) : 0 < (sigma m:ℝ) := by
  unfold sigma
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  positivity

theorem finish_ready (rh : RiemannHypothesis) (Z : ZeroData)
    (E : ExplicitFormula Z) (H₀ : HadamardReal Z)
    {m : ℕ} {U V : ℝ} (h : Ready m U V) :
    ∃ q : ℕ, Nat.Prime q ∧ PrimitiveWeird (m*q) ∧ AllDeficient (m*q) ∧
      (m*q).primeFactors.card = m.primeFactors.card + 1 := by
  have hs := sigma_pos h.defic.pos
  have hd := deficit_pos h.defic
  have hu : 0 < U := by
    have := (lt_div_iff₀ hs).mp h.low
    linarith
  obtain ⟨q,hq,h₁,h₂,hl,hh⟩ := last_prime rh Z E H₀ hd hs h.large h.low h.high
  change 99/100*center m < q at h₁
  change (q:ℝ) < center m at h₂
  have hc : Nat.Coprime m q := by
    apply Nat.Coprime.symm
    rw [hq.coprime_iff_not_dvd]
    intro hq'
    have hlim := h.cap q 0 hq (by simpa)
    rw [pow_one,sigma_prime hq,Nat.cast_add,Nat.cast_one] at hlim
    linarith
  have cap : PowerCap m q := by
    intro p e hp hpe
    have hc' := h.cap p e hp hpe
    have : (sigma (p^(e+1)):ℝ) ≤ (q:ℝ)+1 := by linarith
    exact_mod_cast this
  have he : (sigma (m*q):ℝ) = 2*↑(m*q)+((sigma m:ℝ)-deficit m*q) := by
    rw [sigma_mul hc,sigma_prime hq]
    unfold deficit
    push_cast
    ring
  have hv : 99/100*U < q*V := by
    linarith [mul_lt_mul_of_pos_right h₁ h.vpos,h.near₁]
  have hw := (mul_lt_mul_of_pos_right h₂ h.vpos).trans h.near₂
  exact ⟨q,hq, finish h.defic hq hc cap he hu hl hh hv hw h.mass₁ h.mass₂⟩

/-- An arithmetic supply of suitable prefixes. No infinitude of weird numbers
or existence of the last prime is assumed in this predicate. -/
def PrefixSupply : Prop :=
  ∀ k : ℕ, ∃ (m : ℕ) (U V : ℝ), k ≤ m.primeFactors.card ∧ Ready m U V

theorem infinitude_of_prefixes (rh : RiemannHypothesis) (Z : ZeroData)
    (E : ExplicitFormula Z) (H₀ : HadamardReal Z) (supply : PrefixSupply) :
    {n : ℕ | PrimitiveWeird n ∧ AllDeficient n}.Infinite := by
  apply Set.Infinite.of_image (fun n : ℕ => n.primeFactors.card)
  apply Set.infinite_of_forall_exists_gt
  intro k
  obtain ⟨m,U,V,hk,hm⟩ := supply k
  obtain ⟨q,_,hw,hd,hcount⟩ := finish_ready rh Z E H₀ hm
  exact ⟨(m*q).primeFactors.card, ⟨m*q,⟨hw,hd⟩,rfl⟩,by omega⟩

end Reduction

end Weird470
end

/-! ## Main statements and kernel dependencies -/

#print RiemannHypothesis
#print Weird470.ExplicitFormula
#print Weird470.HadamardReal
#check Weird470.theta_variance
#check Weird470.variance_from_identities
#check Weird470.paper_band
#check Weird470.last_prime
#print Weird470.PrimitiveWeird
#print Weird470.AllDeficient
#print Weird470.Ready
#print Weird470.PrefixSupply
#check Weird470.finish_ready
#check Weird470.infinitude_of_prefixes

#print axioms Weird470.theta_of_psi
#print axioms Weird470.spectral_bound
#print axioms Weird470.weight_count
#print axioms Weird470.finite_layer_bound
#print axioms Weird470.wave_bound
#print axioms Weird470.small_energy
#print axioms Weird470.fatou_bound
#print axioms Weird470.correction_bound
#print axioms Weird470.ae_formula
#print axioms Weird470.psi_variance
#print axioms Weird470.theta_variance
#print axioms Weird470.paper_variance
#print axioms Weird470.gamma_bound
#print axioms Weird470.zeta_log_bound
#print axioms Weird470.gamma_log_bound
#print axioms Weird470.xi_log_bound
#print axioms Weird470.poisson_of_hadamard
#print axioms Weird470.variance_from_identities
#print axioms Weird470.paper_band
#print axioms Weird470.last_prime
#print axioms Weird470.deletion
#print axioms Weird470.finish
#print axioms Weird470.finish_ready
#print axioms Weird470.infinitude_of_prefixes
