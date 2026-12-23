module

public import Weird470
public import DeficientPrefix
public import TinyPrimes470

@[expose] public section

/-! Arithmetic data for adjoining a new largest prime. The factorization
field records the precise form of the integer, including the exponent of 2. -/
namespace Finite470
open WeirdPrefixWindows DeficientPrefix
set_option autoImplicit false
set_option maxHeartbeats 1300000

def Form (m : ℕ) : Prop := m.factorization 2 = 13 ∧
  ∀ r : ℕ, r.Prime → r ∣ m → r ≠ 2 → m.factorization r = 1

def Result (k : ℕ) : Prop :=
  ∃ n : ℕ, Erdos470.PrimitiveWeird n ∧ n.primeFactors.card = k ∧ Form n

structure Data (m s p k : ℕ) : Prop where
  pos : 0 < m
  sum : sigma m = s
  card : m.primeFactors.card = k
  form : Form m
  high : 16382 ≤ p
  bound : ∀ r : ℕ, r.Prime → r ∣ m → r ≤ p

theorem init : Data 8192 16383 16382 1 := by
  change Data (2^13) 16383 16382 1
  refine ⟨by decide, ?_, ?_, ⟨?_,?_⟩, by decide, ?_⟩
  · rw [sigma, Nat.sum_divisors_prime_pow Nat.prime_two]; decide
  · rw [Nat.primeFactors_pow 2 (by decide : (13:ℕ) ≠ 0), Nat.prime_two.primeFactors]
    rfl
  · rw [Nat.factorization_pow, Nat.prime_two.factorization, Finsupp.smul_apply, Finsupp.single_eq_same]; rfl
  · intro r hr hrm hne
    exact (hne ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hrm))).elim
  · intro r hr hrm
    rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hrm)]
    decide

variable {m s p k q : ℕ}
theorem Data.fresh (a : Data m s p k) (hq : q.Prime) (hl : p < q) : ¬q ∣ m :=
  fun hd => hl.not_ge (a.bound q hq hd)

theorem Data.step (a : Data m s p k) (hq : q.Prime) (hl : p < q) :
    Data (m*q) (s*(q+1)) q (k+1) := by
  have hc := (hq.coprime_iff_not_dvd.mpr (a.fresh hq hl)).symm
  have hn : q ∉ m.primeFactors := fun h => a.fresh hq hl (Nat.dvd_of_mem_primeFactors h)
  have he : (m*q).factorization = m.factorization + Finsupp.single q 1 := by
    rw [Nat.factorization_mul a.pos.ne' hq.ne_zero, hq.factorization]
  have h2 := a.high
  refine ⟨Nat.mul_pos a.pos hq.pos, ?_, ?_, ⟨?_,?_⟩, by omega, ?_⟩
  · rw [← a.sum]
    exact (Weird470.sigma_mul hc).trans (congrArg (Weird470.sigma m * ·) (Weird470.sigma_prime hq))
  · rw [Nat.primeFactors_mul a.pos.ne' hq.ne_zero,hq.primeFactors,
      Finset.union_comm,Finset.singleton_union,Finset.card_insert_of_notMem hn, a.card]
  · rw [he,Finsupp.add_apply,Finsupp.single_eq_of_ne (by omega : 2 ≠ q),add_zero]
    exact a.form.1
  · intro r hr hd hne
    rw [he,Finsupp.add_apply]
    rcases hr.dvd_mul.mp hd with h|h
    · have hlt := a.bound r hr h
      rw [Finsupp.single_eq_of_ne (by omega : r ≠ q),add_zero]
      exact a.form.2 r hr h hne
    · rw [(Nat.prime_dvd_prime_iff_eq hr hq).mp h, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (a.fresh hq hl),zero_add]
  · intro r hr hd
    rcases hr.dvd_mul.mp hd with h|h
    · exact (a.bound r hr h).trans hl.le
    · exact ((Nat.prime_dvd_prime_iff_eq hr hq).mp h).le

theorem Data.cap (a : Data m s p k) (hl : p < q) : Weird470.PowerCap m q := by
  intro r e hr hd
  have hm : r ∣ m := (dvd_pow_self _ (Nat.succ_ne_zero e)).trans hd
  have hle : e+1 ≤ m.factorization r := (hr.pow_dvd_iff_le_factorization a.pos.ne').mp hd
  by_cases hr2 : r = 2
  · subst r
    rw [a.form.1] at hle
    have hu := a.high
    unfold Weird470.sigma
    rw [Nat.sum_divisors_prime_pow Nat.prime_two]
    have hsum : ∑ i ∈ Finset.range (13+1), (2:ℕ)^i = 16383 := by decide
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ hle)) (fun _ _ _ => Nat.zero_le _)) ?_
    rw [hsum]; omega
  · rw [a.form.2 r hr hm hr2] at hle
    have he : e = 0 := by omega
    rw [he,zero_add,pow_one,Weird470.sigma_prime hr]
    exact Nat.succ_le_succ ((a.bound _ hr hm).trans hl.le)

theorem Data.done (a : Data m s p k) (hd : s < 2*m) (hq : q.Prime) (hl : p < q)
    (hw : (m*q).Weird) : Result (k+1) := by
  have hdef : m.Deficient := Weird470.deficient_iff.mpr (show sigma m < 2*m by rwa [a.sum])
  have h := a.step hq hl
  have hf := (hq.coprime_iff_not_dvd.mpr (a.fresh hq hl)).symm
  exact ⟨_,Weird470.primitive_of_deficient hw (Weird470.deletion hdef hq hf (a.cap hl)),
    h.card,h.form⟩

lemma one (m : ℕ) : divisorPrefix m 1 = 0 := by
  have h : m.divisors.filter (· < 1) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hd,hlt⟩ := Finset.mem_filter.mp hi
    exact hlt.not_ge (Nat.pos_of_mem_divisors hd)
  rw [divisorPrefix,h, Finset.sum_empty]

theorem Data.finish {u f : ℕ} (a : Data m s p k) (hd : s < 2*m)
    (b : divisorPrefix m u ≤ f) (hq : q.Prime) (hl : p < q)
    (h1 : s < (2*m-s)*q + u) (h2 : s < (2*m-s+1)*q)
    (h3 : (2*m-s)*q + f < s) : Result (k+1) := by
  apply a.done hd hq hl
  apply weird_of_window (D:=2*m-s) (a:=1) (b:=u) (l:=q) (h:=q)
    a.pos (by rw [a.sum];omega) hq (a.fresh hq hl) le_rfl le_rfl
  · rwa [a.sum]
  · rwa [a.sum]
  · rw [one,mul_zero,add_zero,a.sum]
    exact lt_of_le_of_lt (Nat.add_le_add_left b _) h3

theorem init_cut {u : ℕ} : divisorPrefix 8192 u ≤ 16383 := by
  rw [← init.sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

theorem k3 : Result 3 := by
  have a := init.step prime32749 (by decide)
  have h := prefix_unchanged init.pos prime32749 (by decide : 32749 ≤ 32749)
  exact a.finish (by decide) (h.le.trans init_cut) prime32783 (by decide)
    (by decide) (by decide) (by decide)

theorem k4 : Result 4 := by
  have a := init.step prime32587 (by decide)
  have b := a.step prime32987 (by decide)
  have h := prefix_unchanged init.pos prime32587 (by decide : 32587 ≤ 32587)
  have j := prefix_unchanged a.pos prime32987 (by decide : 32587 ≤ 32987)
  exact b.finish (by decide) (j.le.trans (h.le.trans init_cut)) prime27860641 (by decide)
    (by decide) (by decide) (by decide)

abbrev M0 : ℕ := 8192 * 36979 * 41729 * 99689
abbrev S0 : ℕ := 2520346886620758000
theorem core : Data M0 S0 99689 4 :=
  ((init.step prime36979 (by decide)).step prime41729 (by decide)).step prime99689 (by decide)
theorem cut0 : divisorPrefix M0 36979 ≤ 16383 := core_prefix.le

theorem k5 : Result 5 :=
  core.finish (by decide) cut0 prime157521680413795097 (by decide)
    (by decide) (by decide) (by decide)
end Finite470
