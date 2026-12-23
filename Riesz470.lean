module

public import Zeros470
public import Slope470
public import SchoenfeldRH.Explicit.RealFormula

@[expose] public section

/-! A difference quotient with *fixed* relative step e removes the constant
and the inverse power from the first Riesz mean. Both series still converge
absolutely. No unsmoothed explicit formula is used. -/
noncomputable section
namespace Smooth470
open Weird470 SchoenfeldRH SchoenfeldRH.Explicit Real ArithmeticFunction
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000

def base (y : ℝ) : ℂ :=
  pairE y 1 1 - (Real.log (2*π) : ℂ) * ((1 - y ^ (-(1:ℝ)) : ℝ) : ℂ)
def term (e y : ℝ) (w : ℂ) := damp e w * ((y:ℂ)^w / w)
def Z (e y : ℝ) (r : Root) := (mult r : ℂ) * term e y r.val
def T (e y : ℝ) (k : ℕ) := term e y (trivZero k)
def Z0 (y : ℝ) (r : Root) := (mult r : ℂ) * pairE y 1 r.val
def T0 (y : ℝ) (k : ℕ) := pairE y 1 (trivZero k)

lemma smooth_formula {y : ℝ} (hy : 1 ≤ y) :
    Summable (Z0 y) ∧ Summable (T0 y) ∧
    (avg y : ℂ) = base y - ∑' r, Z0 y r - ∑' k, T0 y k := by
  obtain ⟨h1,h2,h3⟩ := explicit_formula_mu y hy 1 (Or.inl one_pos) (by
    intro k h
    have := congrArg Complex.re h
    rw [Complex.add_re,trivZero_re,Complex.ofReal_re,Complex.zero_re] at this
    linarith [Nat.cast_nonneg (α:=ℝ) k])
  refine ⟨h1,h2,?_⟩
  simp only [Real.rpow_one] at h3
  exact h3

lemma pair_slope {y e : ℝ} (hy : 0 < y) (he : 0 < e) (w : ℂ) :
    ((((1+e:ℝ):ℂ) * pairE ((1+e)*y) 1 w - pairE y 1 w) / (e:ℂ)) = term e y w := by
  have ha : 0 < 1+e := by linarith
  have ha' : ((1+e:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hy' : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  unfold term damp pairE
  rw [Complex.ofReal_mul, Complex.ofReal_one, Complex.cpow_neg_one, Complex.cpow_neg_one,
    Complex.mul_cpow_ofReal_nonneg ha.le hy.le, Complex.cpow_add _ _ ha', Complex.cpow_one]
  rw [mul_inv]
  simp only [div_eq_mul_inv, mul_inv]
  generalize ((1+e:ℝ):ℂ) = a at *
  generalize (y:ℂ) = b at *
  field_simp
  ring

lemma base_slope {y e : ℝ} (hy : 0 < y) (he : 0 < e) :
    ((((1+e:ℝ):ℂ) * base ((1+e)*y) - base y) / (e:ℂ)) =
     ((1+e/2)*y - log (2*π) : ℝ) := by
  have hy' : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have ha' : (1+(e:ℂ)) ≠ 0 := by exact_mod_cast (show 1+e ≠ 0 by linarith)
  have he' : (e:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  unfold base pairE
  simp only [Real.rpow_neg_one,Complex.ofReal_sub,Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.cpow_one,Complex.cpow_neg_one,
    Complex.ofReal_div,Complex.ofReal_ofNat]
  field_simp
  ring

theorem slope_formula {y e : ℝ} (hy : 1 ≤ y) (he : 0 < e) :
    Summable (Z e y) ∧ Summable (T e y) ∧
    (slope e y : ℂ) = (((1+e/2)*y - log (2*π) : ℝ):ℂ) -
        (∑' r, Z e y r) - ∑' k, T e y k := by
  have hp := zero_lt_one.trans_le hy
  obtain ⟨hZ,hT,h⟩ := smooth_formula hy
  obtain ⟨hZ',hT',h'⟩ := smooth_formula (show 1 ≤ (1+e)*y by nlinarith)
  have A : HasSum (Z e y)
      ((((1+e:ℝ):ℂ) * (∑' r, Z0 ((1+e)*y) r) - ∑' r, Z0 y r) / e) := by
    convert ((hZ'.hasSum.mul_left ((1+e:ℝ):ℂ)).sub hZ.hasSum).div_const (e:ℂ) using 1 <;> try rfl
    funext r
    simp only [Z,Z0,← pair_slope hp he]
    ring
  have B : HasSum (T e y)
      ((((1+e:ℝ):ℂ) * (∑' k, T0 ((1+e)*y) k) - ∑' k, T0 y k) / e) := by
    convert ((hT'.hasSum.mul_left ((1+e:ℝ):ℂ)).sub hT.hasSum).div_const (e:ℂ) using 1 <;> try rfl
    funext k
    exact (pair_slope hp he _).symm
  refine ⟨A.summable,B.summable,?_⟩
  rw [slope,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_mul,h',h,A.tsum_eq,
    B.tsum_eq,← base_slope hp he]
  ring

theorem trivial_bound {y e : ℝ} (hy : 2 ≤ y) (he : 0 < e) (heu : e ≤ 1/10) :
    ‖∑' k, T e y k‖ ≤ 2 := by
  have hi := (slope_formula (show 1 ≤ y by linarith) he).2.1
  have hg := hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  refine (norm_tsum_le_tsum_norm hi.norm).trans ?_
  refine (hi.norm.tsum_le_tsum (fun k => ?_) hg.summable).trans (by rw [hg.tsum_eq];norm_num)
  have hk := Nat.cast_nonneg (α:=ℝ) k
  have hn : trivZero k ≠ -1 := by
    intro h; have := congrArg Complex.re h
    rw [trivZero_re,Complex.neg_re,Complex.one_re] at this
    linarith
  have hb : ‖damp e (trivZero k)‖ ≤ ‖trivZero k‖ := by
    apply (damp_bound he hn (by rw [trivZero_re];linarith)).trans
    rw [norm_trivZero];linarith
  have ht := norm_pos_iff.mpr (trivZero_ne_zero k)
  rw [T,term,norm_mul,norm_div,← mul_div_assoc,div_le_iff₀ ht, mul_comm _ ‖trivZero k‖]
  apply mul_le_mul hb _ (norm_nonneg _) ht.le
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < y), trivZero_re]
  calc
    _ ≤ y ^ (-(k : ℝ)) := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (1/y)^k := by rw [Real.rpow_neg (by linarith : 0 ≤ y), Real.rpow_natCast,
      one_div,inv_pow]
    _ ≤ (1/2:ℝ)^k := pow_le_pow_left₀ (one_div_nonneg.mpr (by linarith : 0 ≤ y))
      (one_div_le_one_div_of_le (by norm_num) hy) _

end Smooth470
