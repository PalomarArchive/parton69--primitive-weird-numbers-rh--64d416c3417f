module

public import Damped470
public import SchoenfeldRH.ZeroSum.Basic

@[expose] public section

/-! Poisson estimate at 3 + it. Multiplicities are implemented by finite fibres. -/
noncomputable section
namespace Smooth470
open Weird470 SchoenfeldRH
set_option autoImplicit false
set_option maxHeartbeats 800000

abbrev Root := {w : ℂ // Complex.riemannXi w = 0}
def mult (r : Root) := analyticOrderNatAt Complex.riemannXi r.val
abbrev Index := Σ r : Root, Fin (mult r)
def liftSet (J : Finset Root) : Finset Index :=
  J.sigma (fun r => (Finset.univ : Finset (Fin (mult r))))
def height (i : Index) := i.1.val.im

lemma on_line (rh : RiemannHypothesis) (r : Root) : rho r.val.im = r.val :=
  Complex.ext (by rw [re_rho,riemannXi_zero_re_of_RH rh r.property]) (im_rho _)

lemma compare_xi (t : ℝ) :
    logDeriv Complex.riemannXi (line3 t) = logDeriv xiRight (line3 t) := by
  have hr : 1 < (line3 t).re := by simp
  have hg : gp (5/2) t = line3 t / 2 + 1 := by unfold gp line3; push_cast; ring
  have hn : ∀ m : ℕ, line3 t / 2 ≠ -(m : ℂ) := by
    intro m hm
    have := congrArg Complex.re hm
    norm_num at this
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  rw [xi_deriv, logDeriv_riemannZeta_eq_logDeriv_riemannXi hr, hg, ← Complex.digamma_def,
    Complex.digamma_apply_add_one _ hn, inv_div]
  ring

lemma poisson_sum (rh : RiemannHypothesis) (t : ℝ) :
    HasSum (fun r : Root => (mult r : ℝ) * poisson (t - r.val.im))
      (logDeriv xiRight (line3 t)).re := by
  have hs : Complex.riemannXi (line3 t) ≠ 0 :=
    riemannXi_ne_zero_of_RH rh (by rw [re_line3];norm_num)
  have h := (Complex.hasSum_re (hasSum_hadamard_riemannXi hs)).sub
    ((hasSum_zero_inv_norm_sq rh).mul_left (1/2))
  rw [← compare_xi]
  convert h using 1 <;> try rfl
  · funext r
    have hr := riemannXi_zero_re_of_RH rh r.property
    simp only [mult, one_div, ← Complex.ofReal_natCast, Complex.re_ofReal_mul,
      Complex.add_re, real_kernel]
    rw [Complex.inv_re, ← Complex.sq_norm,hr]
    unfold poisson
    norm_num
    ring
  · rw [logDeriv_apply, Complex.add_re,Complex.ofReal_re]; ring

theorem finite_local (rh : RiemannHypothesis) (J : Finset Root) :
    LocalBound (liftSet J) height := by
  intro t
  have h := poisson_sum rh t
  have he := h.summable.sum_le_tsum J (fun r _ =>
    mul_nonneg (Nat.cast_nonneg _) (poisson_nonneg _))
  rw [h.tsum_eq] at he
  refine le_trans (le_of_eq ?_) (he.trans (xi_log_bound t))
  rw [liftSet, Finset.sum_sigma]
  simp [height, Finset.sum_const, nsmul_eq_mul]

end Smooth470
