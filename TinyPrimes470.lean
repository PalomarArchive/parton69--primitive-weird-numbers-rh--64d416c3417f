module

public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section
namespace Finite470
set_option maxHeartbeats 1800000
private lemma pp {q p e : ℕ} (hq : q.Prime) (he : e ≠ 0) : q ∣ p^e ↔ q ∣ p :=
  ⟨hq.dvd_of_dvd_pow, fun h => dvd_trans h (dvd_pow_self p he)⟩

theorem prime32749 : Nat.Prime 32749 := by norm_num
theorem prime32783 : Nat.Prime 32783 := by norm_num
theorem prime32587 : Nat.Prime 32587 := by norm_num
theorem prime32987 : Nat.Prime 32987 := by norm_num
theorem prime2 : Nat.Prime 2 := by norm_num
theorem prime3 : Nat.Prime 3 := by norm_num
theorem prime5 : Nat.Prime 5 := by norm_num
theorem prime58043 : Nat.Prime 58043 := by norm_num

theorem prime27860641 : Nat.Prime 27860641 := by
  refine lucas_primality 27860641 11 (by change (11 : ZMod 27860641)^27860640 = 1; reduce_mod_char) ?_
  intro q hq hdiv
  have factors : 27860641 - 1 = 2^5 * 3 * 5 * 58043 := by norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 58043 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      pp hq (by decide : (5 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq prime2,
      Nat.prime_dvd_prime_iff_eq hq prime3,
      Nat.prime_dvd_prime_iff_eq hq prime5,
      Nat.prime_dvd_prime_iff_eq hq prime58043, or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl
  · have h : (11 : ZMod 27860641)^13930320 = 27860640 := by reduce_mod_char
    change (11 : ZMod 27860641)^13930320 ≠ 1
    rw [h]
    decide
  · have h : (11 : ZMod 27860641)^9286880 = 22516670 := by reduce_mod_char
    change (11 : ZMod 27860641)^9286880 ≠ 1
    rw [h]
    decide
  · have h : (11 : ZMod 27860641)^5572128 = 20658883 := by reduce_mod_char
    change (11 : ZMod 27860641)^5572128 ≠ 1
    rw [h]
    decide
  · have h : (11 : ZMod 27860641)^480 = 13973513 := by reduce_mod_char
    change (11 : ZMod 27860641)^480 ≠ 1
    rw [h]
    decide
theorem prime36979 : Nat.Prime 36979 := by norm_num
theorem prime41729 : Nat.Prime 41729 := by norm_num
theorem prime99689 : Nat.Prime 99689 := by norm_num
theorem prime7 : Nat.Prime 7 := by norm_num
theorem prime43 : Nat.Prime 43 := by norm_num
theorem prime367 : Nat.Prime 367 := by norm_num
theorem prime8831 : Nat.Prime 8831 := by norm_num
theorem prime411919 : Nat.Prime 411919 := by norm_num

theorem prime157521680413795097 : Nat.Prime 157521680413795097 := by
  refine lucas_primality 157521680413795097 3 (by change (3 : ZMod 157521680413795097)^157521680413795096 = 1; reduce_mod_char) ?_
  intro q hq hdiv
  have factors : 157521680413795097 - 1 = 2^3 * 7^3 * 43 * 367 * 8831 * 411919 := by norm_num
  have hq' : q = 2 ∨ q = 7 ∨ q = 43 ∨ q = 367 ∨ q = 8831 ∨ q = 411919 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      pp hq (by decide : (3 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq prime2,
      Nat.prime_dvd_prime_iff_eq hq prime7,
      Nat.prime_dvd_prime_iff_eq hq prime43,
      Nat.prime_dvd_prime_iff_eq hq prime367,
      Nat.prime_dvd_prime_iff_eq hq prime8831,
      Nat.prime_dvd_prime_iff_eq hq prime411919, or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
  · have h : (3 : ZMod 157521680413795097)^78760840206897548 = 157521680413795096 := by reduce_mod_char
    change (3 : ZMod 157521680413795097)^78760840206897548 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 157521680413795097)^22503097201970728 = 9731964289219020 := by reduce_mod_char
    change (3 : ZMod 157521680413795097)^22503097201970728 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 157521680413795097)^3663294893344072 = 69547238785565640 := by reduce_mod_char
    change (3 : ZMod 157521680413795097)^3663294893344072 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 157521680413795097)^429214388048488 = 35355969250143080 := by reduce_mod_char
    change (3 : ZMod 157521680413795097)^429214388048488 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 157521680413795097)^17837354819816 = 68477078420220069 := by reduce_mod_char
    change (3 : ZMod 157521680413795097)^17837354819816 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 157521680413795097)^382409358184 = 24845090698785873 := by reduce_mod_char
    change (3 : ZMod 157521680413795097)^382409358184 ≠ 1
    rw [h]
    decide
theorem prime13 : Nat.Prime 13 := by norm_num
theorem prime31 : Nat.Prime 31 := by norm_num
theorem prime11527 : Nat.Prime 11527 := by norm_num

theorem prime1429349 : Nat.Prime 1429349 := by
  refine lucas_primality 1429349 2 (by change (2 : ZMod 1429349)^1429348 = 1; reduce_mod_char) ?_
  intro q hq hdiv
  have factors : 1429349 - 1 = 2^2 * 31 * 11527 := by norm_num
  have hq' : q = 2 ∨ q = 31 ∨ q = 11527 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      pp hq (by decide : (2 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq prime2,
      Nat.prime_dvd_prime_iff_eq hq prime31,
      Nat.prime_dvd_prime_iff_eq hq prime11527, or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl
  · have h : (2 : ZMod 1429349)^714674 = 1429348 := by reduce_mod_char
    change (2 : ZMod 1429349)^714674 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 1429349)^46108 = 692407 := by reduce_mod_char
    change (2 : ZMod 1429349)^46108 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 1429349)^124 = 979739 := by reduce_mod_char
    change (2 : ZMod 1429349)^124 ≠ 1
    rw [h]
    decide
theorem prime17 : Nat.Prime 17 := by norm_num
theorem prime1901 : Nat.Prime 1901 := by norm_num

theorem prime1703297 : Nat.Prime 1703297 := by
  refine lucas_primality 1703297 3 (by change (3 : ZMod 1703297)^1703296 = 1; reduce_mod_char) ?_
  intro q hq hdiv
  have factors : 1703297 - 1 = 2^7 * 7 * 1901 := by norm_num
  have hq' : q = 2 ∨ q = 7 ∨ q = 1901 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      pp hq (by decide : (7 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq prime2,
      Nat.prime_dvd_prime_iff_eq hq prime7,
      Nat.prime_dvd_prime_iff_eq hq prime1901, or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl
  · have h : (3 : ZMod 1703297)^851648 = 1703296 := by reduce_mod_char
    change (3 : ZMod 1703297)^851648 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 1703297)^243328 = 774692 := by reduce_mod_char
    change (3 : ZMod 1703297)^243328 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 1703297)^896 = 1236865 := by reduce_mod_char
    change (3 : ZMod 1703297)^896 ≠ 1
    rw [h]
    decide

theorem prime115824197 : Nat.Prime 115824197 := by
  refine lucas_primality 115824197 2 (by change (2 : ZMod 115824197)^115824196 = 1; reduce_mod_char) ?_
  intro q hq hdiv
  have factors : 115824197 - 1 = 2^2 * 17 * 1703297 := by norm_num
  have hq' : q = 2 ∨ q = 17 ∨ q = 1703297 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      pp hq (by decide : (2 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq prime2,
      Nat.prime_dvd_prime_iff_eq hq prime17,
      Nat.prime_dvd_prime_iff_eq hq prime1703297, or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl
  · have h : (2 : ZMod 115824197)^57912098 = 115824196 := by reduce_mod_char
    change (2 : ZMod 115824197)^57912098 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 115824197)^6813188 = 55937062 := by reduce_mod_char
    change (2 : ZMod 115824197)^6813188 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 115824197)^68 = 38005002 := by reduce_mod_char
    change (2 : ZMod 115824197)^68 ≠ 1
    rw [h]
    decide

theorem prime1550817487524135064839857939415041 : Nat.Prime 1550817487524135064839857939415041 := by
  refine lucas_primality 1550817487524135064839857939415041 3 (by change (3 : ZMod 1550817487524135064839857939415041)^1550817487524135064839857939415040 = 1; reduce_mod_char) ?_
  intro q hq hdiv
  have factors : 1550817487524135064839857939415041 - 1 = 2^57 * 5 * 13 * 1429349 * 115824197 := by norm_num
  have hq' : q = 2 ∨ q = 5 ∨ q = 13 ∨ q = 1429349 ∨ q = 115824197 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      pp hq (by decide : (57 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq prime2,
      Nat.prime_dvd_prime_iff_eq hq prime5,
      Nat.prime_dvd_prime_iff_eq hq prime13,
      Nat.prime_dvd_prime_iff_eq hq prime1429349,
      Nat.prime_dvd_prime_iff_eq hq prime115824197, or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl | rfl
  · have h : (3 : ZMod 1550817487524135064839857939415041)^775408743762067532419928969707520 = 1550817487524135064839857939415040 := by reduce_mod_char
    change (3 : ZMod 1550817487524135064839857939415041)^775408743762067532419928969707520 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 1550817487524135064839857939415041)^310163497504827012967971587883008 = 422598277610980031148994285168844 := by reduce_mod_char
    change (3 : ZMod 1550817487524135064839857939415041)^310163497504827012967971587883008 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 1550817487524135064839857939415041)^119293652886471928064604456878080 = 1516686169069971456497570637373780 := by reduce_mod_char
    change (3 : ZMod 1550817487524135064839857939415041)^119293652886471928064604456878080 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 1550817487524135064839857939415041)^1084981685735348795038760960 = 1202784489306133929224429980184973 := by reduce_mod_char
    change (3 : ZMod 1550817487524135064839857939415041)^1084981685735348795038760960 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 1550817487524135064839857939415041)^13389408497467373461176320 = 1503702601666217120494239783136056 := by reduce_mod_char
    change (3 : ZMod 1550817487524135064839857939415041)^13389408497467373461176320 ≠ 1
    rw [h]
    decide
end Finite470
