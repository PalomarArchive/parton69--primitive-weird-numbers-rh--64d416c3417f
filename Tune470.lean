module

public import Finish470

@[expose] public section

namespace Finite470
open WeirdPrefixWindows DeficientPrefix
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048

variable {m s p k d u v b f g q : ℕ}

/-- After a prime in the target band, the new centre is between
b*q and 1.01*b*q. We retain integer inequalities for the application. -/
theorem next (hv : Bound) (_a : Data m s p k) (hd : 0 < d) (he : s+d = 2*m)
    (hx : 10^500*d ≤ s) (hX : s ≤ 10^800*d) (hp : p*d ≤ s)
    (hb : 10^16 ≤ b) (hfit : 10^20 * b^2 * d ≤ s) :
    ∃ q r : ℕ, q.Prime ∧ p < q ∧ s < q*d ∧ 10^500 ≤ q ∧ q*d ≤ 2*s ∧
      0 < r ∧ s*(q+1)+r = 2*(m*q) ∧ b*q*r ≤ s*(q+1) ∧
      100*(s*(q+1)) ≤ 101*(b*q*r) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hb' : (10:ℝ)^16 ≤ b := by exact_mod_cast hb
  have hx' : (10:ℝ)^500 ≤ (s:ℝ)/d := (le_div_iff₀ hd').mpr (by exact_mod_cast hx)
  obtain ⟨q,hq,hl,hu⟩ := target hv hx' ((div_le_iff₀ hd').mpr (by exact_mod_cast hX))
    hb' ((le_div_iff₀ hd').mpr (by exact_mod_cast hfit))
  have hs : 0 < (s:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.mul_pos (show 0 < 10^500 by decide) hd) hx
  have hh : 1 ≤ (b:ℝ) := le_trans (by norm_num) hb'
  have hb0 : 0 < (b:ℝ) := zero_lt_one.trans_le hh
  have hq0 : s < q*d := by
    have := lt_of_le_of_lt (le_add_of_nonneg_right
      (show 0 ≤ 999/1000*((s:ℝ)/d/b) by positivity)) hl
    exact_mod_cast (div_lt_iff₀ hd').mp this
  have hlarge := Nat.le_of_mul_le_mul_right (hx.trans hq0.le) hd
  have hq1 : p < q := lt_of_mul_lt_mul_right (hp.trans_lt hq0) hd.le
  have hq2 : q*d ≤ 2*s := by
    have hlim := div_le_self (show 0 ≤ (s:ℝ)/d by positivity) hh
    have ht : (q:ℝ) ≤ 2*(s:ℝ)/d := by rw [mul_div_assoc]; linarith only [hu,hlim]
    exact_mod_cast (le_div_iff₀ hd').mp ht
  let r := q*d-s
  have hr : r+s = q*d := Nat.sub_add_cancel hq0.le
  have hr0 : 0 < r := Nat.sub_pos_of_lt hq0
  have hr' : (r:ℝ)+s = (q:ℝ)*d := by exact_mod_cast hr
  have hbr : b*r ≤ s := by
    field_simp at hu
    exact_mod_cast (show (b:ℝ)*r ≤ s by linarith only [hu,congrArg (fun z : ℝ => (b:ℝ)*z) hr'])
  have hlr : 999*s < 1000*(b*r) := by
    field_simp at hl
    exact_mod_cast (show 999*(s:ℝ) < 1000*((b:ℝ)*r) by
      linarith only [hl,congrArg (fun z : ℝ => (b:ℝ)*z) hr'])
  refine ⟨q,r,hq,hq1,hq0,hlarge,hq2,hr0,?_,?_,?_⟩
  · linarith only [hr,congrArg (fun z : ℕ => z*q) he]
  · linarith only [Nat.mul_le_mul_right q hbr,Nat.zero_le s]
  · have hq3 : 1000 ≤ q := le_trans (by decide) hlarge
    linarith only [Nat.mul_le_mul_right q hlr.le, Nat.mul_le_mul_left s hq3, Nat.zero_le s]

theorem tuned (hv : Bound) (a : Data m s p k) (hd : 0 < d) (he : s+d = 2*m)
    (hu : divisorPrefix m u ≤ f) (hw : divisorPrefix m v ≤ g)
    (hlo : 6*s < 10^15*u) (hhi : 10^14*u < 2*s)
    (hx : 10^500*d ≤ s) (hX : s ≤ 10^800*d) (hp : p*d ≤ s)
    (hb : 10^16 ≤ b) (hfit : 10^20*b^2*d ≤ s) (hcut : v*d ≤ s)
    (huv : u=b*v) (hf : 100*f ≤ 45*u) (hg : 100*g ≤ 46*v) :
    Result (k+2) := by
  obtain ⟨q,r,hq,hqp,hqs,hlarge,_,hr,he',hh,hh'⟩ := next hv a hd he hx hX hp hb hfit
  have hvq := lt_of_mul_lt_mul_right (hcut.trans_lt hqs) hd.le
  have hg' := (prefix_unchanged a.pos hq hvq.le).le.trans hw
  have hq0 := hq.pos
  have hq1 : 10^17 ≤ q := le_trans (by decide) hlarge
  have hq2 : 10^64 ≤ q := le_trans (by decide) hlarge
  have hs : 0 < s := lt_of_lt_of_le (Nat.mul_pos (show 0 < 10^500 by decide) hd) hx
  have hun : 0 < u := by by_contra! h; rw [Nat.eq_zero_of_le_zero h, mul_zero] at hlo;omega
  have hb1 : 2 ≤ b := le_trans (by decide) hb
  apply close hv (a.step hq hqp) hr he' (mul_cut a hq hu) hg'
  · linarith only [Nat.mul_lt_mul_of_pos_right hlo hq0,
      Nat.mul_le_mul_left s (show 5 ≤ q from le_trans (by decide) hq1)]
  · linarith only [Nat.mul_lt_mul_of_pos_right hhi hq0, hs]
  · exact (Nat.mul_le_mul_right r (hq2.trans (Nat.le_mul_of_pos_left q (by omega)))).trans hh
  · linarith only [hh, Nat.mul_le_mul_right (q*r) hb1, Nat.mul_pos hq0 hr]
  · rw [huv]; linarith only [Nat.mul_le_mul_right v hh]
  · linarith only [Nat.mul_le_mul_left q hf, Nat.mul_le_mul_right u hq1,hlo, hun]
  · rw [huv]
    have h1 := Nat.mul_le_mul_right g hh'
    have h2 := Nat.mul_le_mul_left (b*q*r) hg
    linarith only [h1,h2,Nat.zero_le (b*q*r*v)]

end Finite470
