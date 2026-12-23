module

public import Weird470

@[expose] public section

/-! A short difference of the first Riesz mean. The length is strictly
less than one, so even at an integer endpoint there is at most one new term. -/
noncomputable section
namespace Smooth470
open ArithmeticFunction Chebyshev Real Weird470
set_option autoImplicit false
set_option maxHeartbeats 800000

def avg (y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, Λ n * (1 - (n:ℝ) / y)

def slope (e y : ℝ) : ℝ := ((1+e) * avg ((1+e)*y) - avg y) / e

lemma avg_eq {y : ℝ} (hy : 0 < y) :
    y * avg y = ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, Λ n * (y - (n:ℝ)) := by
  rw [avg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

lemma slope_bound {x e y : ℝ} (hx : 10^13 ≤ x) (hy : 2 ≤ y) (hu : y ≤ 2*x)
    (he : 0 < e) (hw : e * y < 1) :
    |slope e y - psi y| ≤ 2 * log x := by
  let z := (1+e)*y
  have hp : 0 < y := by linarith
  have hz : y < z := by dsimp [z]; nlinarith
  have hzp := hp.trans hz
  have hz1 : z < y+1 := by dsimp [z]; linarith
  let m := ⌊y⌋₊
  let n := m+1
  let f (t : ℝ) (i : ℕ) := Λ i * (t - (i:ℝ))
  have hA : (slope e y - psi y) * (e*y) =
      (∑ i ∈ Finset.Ioc 0 ⌊z⌋₊, f z i) - ∑ i ∈ Finset.Ioc 0 m, f z i := by
    have hB : (∑ i ∈ Finset.Ioc 0 m, f z i) =
        y * avg y + psi y * (e*y) := by
      rw [avg_eq hp, psi, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [f,z]; ring
    rw [hB, show (∑ i ∈ Finset.Ioc 0 ⌊z⌋₊, f z i) = z * avg z from (avg_eq hzp).symm]
    unfold slope z
    field_simp
    ring
  have hn : y < (n:ℝ) := by simpa [n,m] using Nat.lt_floor_add_one y
  have hl : m ≤ ⌊z⌋₊ := Nat.floor_mono hz.le
  have hr : ⌊z⌋₊ < n+1 := by
    apply (Nat.floor_lt hzp.le).mpr
    push_cast; linarith
  have hlog := log_large hx
  apply le_of_mul_le_mul_right _ (mul_pos he hp)
  rw [← abs_of_pos (mul_pos he hp), ← abs_mul, abs_of_pos (mul_pos he hp), hA]
  rcases Nat.eq_or_lt_of_le hl with h|h
  · rw [← h, sub_self, abs_zero]
    exact mul_nonneg (by linarith) (mul_pos he hp).le
  have hzfloor : ⌊z⌋₊ = n := by unfold n at *; omega
  have hmn : (n:ℝ) ≤ z := hzfloor ▸ Nat.floor_le hzp.le
  have hs : Finset.Ioc 0 ⌊z⌋₊ = insert n (Finset.Ioc 0 m) := by
    ext i
    simp only [Finset.mem_Ioc,Finset.mem_insert]
    unfold n at *
    omega
  rw [hs,Finset.sum_insert (by simp [n]),add_sub_cancel_right]
  have hn0 := hp.trans hn
  have hx0 : 0 < x := by linarith
  have hll : Λ n ≤ 2 * log x := by
    have hlx : (n:ℝ) ≤ x^2 := by nlinarith
    simpa [log_pow] using (vonMangoldt_le_log (n:=n)).trans (log_le_log hn0 hlx)
  unfold f
  rw [abs_of_nonneg (mul_nonneg vonMangoldt_nonneg (sub_nonneg.mpr hmn))]
  exact mul_le_mul hll (by unfold z; linarith) (sub_nonneg.mpr hmn) (by linarith)

end Smooth470
