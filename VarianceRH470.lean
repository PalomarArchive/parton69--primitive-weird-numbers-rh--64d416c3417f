module

public import Riesz470

@[expose] public section

/-! The two slopes have the same smoothing parameter. Subtraction gives
the discrete spectrum with coefficients 'amp', without an extra constant. -/
noncomputable section
namespace Smooth470
open Weird470 SchoenfeldRH Chebyshev Real Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000

lemma finite_wave (rh : RiemannHypothesis) (J : Finset Root) {δ y : ℝ} (hd : 0 < δ)
    (hy : 0 < y) (e : ℝ) :
    wave (liftSet J) (fun i => amp e δ (height i)) height y =
      ∑ r ∈ J, (Z e ((1+δ)*y) r - Z e y r) := by
  rw [wave,liftSet,Finset.sum_sigma]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [height, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Z,term,amp,coefficient,on_line rh, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (by linarith : 0 ≤ 1+δ) hy.le]
  ring

lemma bound_one (rh : RiemannHypothesis) (J : ℕ → Finset Root) (hu : Tendsto J atTop atTop)
    {x δ e : ℝ} (h : Weird470.Range x δ) (he : 0 < e) (heu : e ≤ 1/10) (hew : e*(2*x)<1)
    (y : ℝ) (hy : y ∈ Set.Ioc 2 x) :
    ∃ z : ℂ, Tendsto (fun n => wave (liftSet (J n)) (fun i => amp e δ (height i)) height y)
      atTop (𝓝 z) ∧ |err psi δ y| ≤ ‖z‖ + 5 * log x := by
  let v := (1+δ)*y
  have hd := h.pos
  have hp : 0 < y := by linarith [hy.1]
  have hv : y < v := by unfold v; nlinarith
  have hx : y ≤ 2*x := by linarith [hy.2]
  have hvx : v ≤ 2*x := by unfold v; nlinarith [h.unit,hy.2]
  have hw : e*y < 1 := (mul_le_mul_of_nonneg_left hx he.le).trans_lt hew
  have hw' : e*v < 1 := (mul_le_mul_of_nonneg_left hvx he.le).trans_lt hew
  obtain ⟨hs,_,ha⟩ := slope_formula (show 1 ≤ y by linarith [hy.1]) he
  obtain ⟨hs',_,ha'⟩ := slope_formula (show 1 ≤ v by linarith [hy.1]) he
  let z := (∑' r, Z e v r) - ∑' r, Z e y r
  refine ⟨z,?_,?_⟩
  · simp_rw [finite_wave rh _ hd hp]
    exact (hs'.hasSum.sub hs.hasSum).comp hu
  have ht := Complex.abs_re_le_norm (∑' i, T e y i)
  have ht' := Complex.abs_re_le_norm (∑' i, T e v i)
  have hb := abs_le.mp (ht.trans (trivial_bound hy.1.le he heu))
  have hb' := abs_le.mp (ht'.trans (trivial_bound (hy.1.trans hv).le he heu))
  have h1 := abs_le.mp (slope_bound h.xbig hy.1.le hx he hw)
  have h2 := abs_le.mp (slope_bound h.xbig (hy.1.trans hv).le hvx he hw')
  have hz := abs_le.mp (Complex.abs_re_le_norm z)
  have hzz : z.re = (1+e/2)*(v-y) - (slope e v - slope e y) -
      ((∑' i, T e v i).re - (∑' i, T e y i).re) := by
    have H := congrArg Complex.re ha
    have H' := congrArg Complex.re ha'
    simp only [Complex.ofReal_re,Complex.sub_re] at H H'
    unfold z; rw [Complex.sub_re]
    linarith
  have Hv : (1+e/2)*(v-y) = δ*y + (e*v-e*y)/2 := by dsimp [v]; ring
  change |psi v - psi y - δ*y| ≤ _
  rw [abs_le]
  constructor <;> linarith [log_large h.xbig, mul_pos he hp, mul_pos he (hp.trans hv)]

theorem theta_bound (rh : RiemannHypothesis) {x δ : ℝ} (h : Weird470.Range x δ) :
    energy theta x δ ≤ 202 * scale x δ := by
  classical
  let : Countable Root := countable_riemannXi_zeros
  obtain ⟨J,hJ⟩ := exists_seq_tendsto (atTop : Filter (Finset Root))
  let e := 1/(4*x)
  have hx : 10^13 ≤ x := h.xbig
  have hx0 : 0 < x := by linarith
  have he : 0 < e := by unfold e; positivity
  have heu : e ≤ 1/10 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hew : e*(2*x)<1 := by unfold e; field_simp; linarith
  exact transfer (fun n => liftSet (J n)) height (fun n => finite_local rh _) h he heu
    (bound_one rh J hJ h he heu hew)
end Smooth470

#print axioms Smooth470.theta_bound
