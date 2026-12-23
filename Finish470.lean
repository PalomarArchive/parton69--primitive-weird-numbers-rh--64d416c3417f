module

public import Seed470
public import Bands470

@[expose] public section

namespace Finite470
open WeirdPrefixWindows DeficientPrefix
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {m s p k d u v b f g q : ℕ}

theorem close (hv : Bound) (a : Data m s p k) (hd : 0 < d) (he : s+d = 2*m)
    (hu : divisorPrefix m u ≤ f) (hw : divisorPrefix m v ≤ g)
    (hlo : 5 * s < 10^15 * u) (hhi : 10^14 * u < 2 * s)
    (hx : 10^64 * d ≤ s) (hp : 100*p*d < 99*s)
    (hc : u*d ≤ s*v) (hf : 100*f < 46*u) (hg : 100*s*g ≤ 48*u*d) :
    Result (k+1) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hs : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hc' : (u:ℝ)*d ≤ (s:ℝ)*v := by exact_mod_cast hc
  have hf' : 100*(f:ℝ) < 46*u := by exact_mod_cast hf
  have hg' : 100*(s:ℝ)*g ≤ 48*(u:ℝ)*d := by exact_mod_cast hg
  have hh : 100*(p:ℝ)*d < 99*(s:ℝ) := by exact_mod_cast hp
  have hj : 0 < (u:ℝ) := by exact_mod_cast (show 0 < u by omega)
  obtain ⟨q,hq,hqa,hqb,hq1,hq2⟩ := last hv (U:=u) hd' hs
    (by rw [le_div_iff₀ hd']; exact_mod_cast hx)
    (by rw [div_lt_div_iff₀ (by norm_num) hs,mul_comm (u:ℝ)];exact_mod_cast hlo)
    (by rw [div_lt_div_iff₀ hs (by norm_num),mul_comm (u:ℝ)];exact_mod_cast hhi)
  rw [← mul_div_assoc,div_lt_iff₀ hd'] at hqa
  rw [lt_div_iff₀ hd'] at hqb
  have hl : p < q := by
    have := lt_of_mul_lt_mul_right (show (p:ℝ)*d < (q:ℝ)*d by linarith) hd'.le
    exact_mod_cast this
  have hvcut : (s:ℝ) < (d+1*(v:ℝ))*q := by
    have h : 99/100*(u:ℝ) ≤ (q:ℝ)*v := by
      apply le_of_mul_le_mul_right _ hd'
      linarith only [mul_le_mul_of_nonneg_right hqa.le (Nat.cast_nonneg (α:=ℝ) v), hc']
    linarith
  have hmass : (d:ℝ)*q + (f+(q:ℝ)*g) < (s:ℝ) := by
    have hb : 100*(q:ℝ)*g ≤ 48*(u:ℝ) := by
      apply le_of_mul_le_mul_right _ hd'
      linarith only [mul_le_mul_of_nonneg_right hqb.le (Nat.cast_nonneg (α:=ℝ) g), hg']
    linarith
  apply a.done (by omega) hq hl
  apply weird_of_window (D:=d) (a:=v) (b:=u) (l:=q) (h:=q)
    a.pos (by rwa [a.sum]) hq (a.fresh hq hl) le_rfl le_rfl
  · rw [a.sum]
    exact_mod_cast (show (s:ℝ) < (d:ℝ)*q + (u:ℝ) by linarith)
  · rw [a.sum]
    rw [one_mul] at hvcut
    exact_mod_cast hvcut
  · rw [a.sum]
    refine lt_of_le_of_lt (Nat.add_le_add_left (Nat.add_le_add hu (Nat.mul_le_mul_left q hw)) _) ?_
    exact_mod_cast hmass

theorem mul_cut (a : Data m s p k) (hq : q.Prime)
    (hf : divisorPrefix m u ≤ f) : divisorPrefix (m*q) (q*u) ≤ s+q*f := by
  have h := prefix_scaled_le (W:=u) a.pos hq
  rw [a.sum] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left q hf) _)

theorem direct (hv : Bound) (a : Data m s p k) (hd : 0 < d) (he : s+d = 2*m)
    (hu : divisorPrefix m u ≤ f)
    (hlo : 5*s < 10^15*u) (hhi : 10^14*u < 2*s)
    (hx : 10^64*d ≤ s) (hp : 100*p*d < 99*s)
    (hc : u*d ≤ s) (hf : 100*f < 46*u) : Result (k+1) :=
  close hv a hd he hu (one m).le hlo hhi hx hp (by simpa using hc) hf (by simp)

end Finite470
