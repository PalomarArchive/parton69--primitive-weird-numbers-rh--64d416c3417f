module

public import Weird470

@[expose] public section

namespace Finite470
open Weird470 Real Chebyshev
set_option autoImplicit false
set_option maxHeartbeats 1300000

def Bound : Prop := ∀ {x δ : ℝ}, Weird470.Range x δ → energy theta x δ ≤ 202 * scale x δ

theorem increment (hv : Bound) {A B H : ℝ} (he : H = B-A) (hh : 0 < H)
    (ha : 5*B/6 ≤ A) (h : Weird470.Range B (3*H/(4*B)))
    (hw : 38784*B*(log B)^2 < H^2) : H/2 < theta B - theta A := by
  have hB := h.xbig
  have hb : 1 ≤ A := by linarith
  have hb' : 0 < B := by linarith
  have hp : (3*H/(4*B))*B = 3*H/4 := by field_simp
  by_contra! hbad
  have hl := band_lower hb ha he hh h.pos hp hbad
  have hu := hv h
  have heq : scale B (3*H/(4*B)) = 3*H/4 * B * (log B)^2 := by
    unfold scale
    rw [sq B,← mul_assoc,hp]
  rw [heq] at hu
  linarith [mul_lt_mul_of_pos_left hw hh]

theorem in_band (hv : Bound) {A B H : ℝ} (he : H = B-A) (hh : 0 < H)
    (ha : 5*B/6 ≤ A) (h : Weird470.Range B (3*H/(4*B)))
    (hw : 38784*B*(log B)^2 < H^2) :
    ∃ p : ℕ, Nat.Prime p ∧ A < p ∧ (p:ℝ) ≤ B := by
  have ht := increment hv he hh ha h hw
  exact prime_of_theta (by linarith [h.xbig]) (by linarith) (by linarith)

theorem short (hv : Bound) {X A B : ℝ}
    (hx : 10^64 ≤ X) (ha : 99/100*X < A) (hb : B < X)
    (hl : X/10^16 < B-A) (hu : B-A < 6*X/10^16) :
    ∃ p : ℕ, Nat.Prime p ∧ A < p ∧ (p:ℝ) ≤ B := by
  have hp : 0 < X := by linarith
  have hp' : 0 < B := by linarith
  have hab : 0 < B-A := by linarith
  have h : Weird470.Range B (3*(B-A)/(4*B)) := by
    constructor
    · linarith
    · positivity
    · rw [div_le_iff₀ (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ B-A by linarith) hp'.le]
  exact in_band hv rfl hab (by linarith) h (wide_at_scale hx (by linarith) hb.le hl)

/-- Last-prime choice, including the direction of both excess endpoints. -/
theorem last (hv : Bound) {S D U : ℝ}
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
  obtain ⟨q,hq,hqa,hqb⟩ := short hv hx ha hb h₁ h₂
  refine ⟨q,hq,ha.trans hqa,hqb.trans_lt hb,?_⟩
  unfold A at hqa
  unfold B at hqb
  rw [le_div_iff₀ hd] at hqb
  rw [div_lt_iff₀ hd] at hqa
  constructor <;> linarith

/-- A fixed target band used for the last two finite lengths. -/
theorem target (hv : Bound) {X B : ℝ} (hx : 10^500 ≤ X) (hX : X ≤ 10^800)
    (hb : 10^16 ≤ B) (hfit : 10^20 * B^2 ≤ X) :
    ∃ p : ℕ, p.Prime ∧ X + (999/1000)*(X/B) < p ∧ (p:ℝ) ≤ X + X/B := by
  have hh : 10^64 ≤ X := le_trans (pow_le_pow_right₀ (by norm_num) (by decide : (64:ℕ) ≤ 500)) hx
  have hx0 : 0 < X := by linarith only [hh]
  have hb0 : 0 < B := by linarith
  let L := X/B
  let R := X+L
  have hL : B*L = X := by unfold L;field_simp
  have hlow : 10^10 ≤ L := by
    unfold L
    rw [le_div_iff₀ hb0]
    nlinarith only [hfit,hb, mul_le_mul_of_nonneg_right hb hb0.le]
  have hhigh : 10^16 * L ≤ X := by
    rw [← hL]; exact mul_le_mul_of_nonneg_right hb (by linarith)
  have hr : X ≤ R := by unfold R;linarith
  have hr' : R ≤ 2*X := by unfold R;linarith only [hhigh,hlow]
  have hp : 0 < R := hx0.trans_le hr
  have hlog : log R ≤ 10000 := by
    have hu : R ≤ 10^801 := hr'.trans ((mul_le_mul_of_nonneg_left hX (show (0:ℝ) ≤ 2 by norm_num)).trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity) |>.trans_eq (mul_comm _ _)))
    have ht := log_le_log hp hu
    rw [log_pow] at ht
    norm_num at ht
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  have hs : (log R)^2 ≤ 10000^2 :=
    pow_le_pow_left₀ (log_nonneg (by linarith only [hh,hr])) hlog 2
  have hfit' : 10^20 * X ≤ L^2 := by
    unfold L
    rw [div_pow,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hfit hx0.le]
  have hw : 38784*R*(log R)^2 < (L/1000)^2 := by
    have := mul_le_mul_of_nonneg_left hs hp.le
    linarith only [this,hfit',hr',hx0]
  have rr : Weird470.Range R (3*(L/1000)/(4*R)) := by
    have hl : 0 < L := by linarith
    constructor
    · linarith only [hh,hr]
    · positivity
    · rw [div_le_iff₀ (by positivity)]; linarith only [hhigh,hl,hr]
    · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right hlow hp.le,hp]
  apply in_band hv (H:=L/1000) _ (by linarith) _ rr hw
  · change L/1000 = R - (X + 999/1000*L)
    unfold R;ring
  · change 5*R/6 ≤ X+999/1000*L
    unfold R;linarith only [hlow,hx0]

end Finite470
