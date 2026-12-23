module

public import DeficientLiteralEntrance
public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.Tactic.ReduceModChar

@[expose] public section

/-!
A fixed Lucas certificate for the first entrant of the deficient chain.
All modular powers are proved using Mathlib's `reduce_mod_char`.
-/

namespace DeficientLiteralEntrance

open DeficientEntrance DeficientExceptional

private theorem prime_dvd_positive_power {q a e : ℕ} (hq : q.Prime) (he : e ≠ 0) :
    q ∣ a ^ e ↔ q ∣ a :=
  ⟨hq.dvd_of_dvd_pow, fun h => dvd_trans h (dvd_pow_self a he)⟩

private theorem prime701 : Nat.Prime 701 := by norm_num
private theorem prime109 : Nat.Prime 109 := by norm_num
private theorem prime79 : Nat.Prime 79 := by norm_num
private theorem prime13 : Nat.Prime 13 := by norm_num
private theorem prime11 : Nat.Prime 11 := by norm_num

private theorem prime56081 : Nat.Prime 56081 := by
  refine lucas_primality 56081 3 (by change (3 : ZMod 56081)^56080 = 1; reduce_mod_char) ?_
  intro q hq hdiv
  have factors : 56081 - 1 = 2^4 * 5 * 701 := by norm_num
  have hq' : q = 2 ∨ q = 5 ∨ q = 701 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul, prime_dvd_positive_power hq (by decide : (4 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_five, Nat.prime_dvd_prime_iff_eq hq prime701,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl
  · have h : (3 : ZMod 56081)^28040 = 56080 := by reduce_mod_char
    change (3 : ZMod 56081)^28040 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 56081)^11216 = 55032 := by reduce_mod_char
    change (3 : ZMod 56081)^11216 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 56081)^80 = 47991 := by reduce_mod_char
    change (3 : ZMod 56081)^80 ≠ 1
    rw [h]
    decide

private theorem prime12225659 : Nat.Prime 12225659 := by
  refine lucas_primality 12225659 2
    (by change (2 : ZMod 12225659)^12225658 = 1; reduce_mod_char) ?_
  intro q hq hdiv
  have factors : 12225659 - 1 = 2 * 109 * 56081 := by norm_num
  have hq' : q = 2 ∨ q = 109 ∨ q = 56081 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq prime109, Nat.prime_dvd_prime_iff_eq hq prime56081,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl
  · have h : (2 : ZMod 12225659)^6112829 = 12225658 := by reduce_mod_char
    change (2 : ZMod 12225659)^6112829 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 12225659)^112162 = 10175658 := by reduce_mod_char
    change (2 : ZMod 12225659)^112162 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 12225659)^218 = 4409330 := by reduce_mod_char
    change (2 : ZMod 12225659)^218 ≠ 1
    rw [h]
    decide

private theorem prime208618645177 : Nat.Prime 208618645177 := by
  refine lucas_primality 208618645177 10
    (by change (10 : ZMod 208618645177)^208618645176 = 1; reduce_mod_char) ?_
  intro q hq hdiv
  have factors : 208618645177 - 1 = 2^3 * 3^3 * 79 * 12225659 := by norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 79 ∨ q = 12225659 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul, prime_dvd_positive_power hq (by decide : (3 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three, Nat.prime_dvd_prime_iff_eq hq prime79,
      Nat.prime_dvd_prime_iff_eq hq prime12225659, or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl
  · have h : (10 : ZMod 208618645177)^104309322588 = 208618645176 := by reduce_mod_char
    change (10 : ZMod 208618645177)^104309322588 ≠ 1
    rw [h]
    decide
  · have h : (10 : ZMod 208618645177)^69539548392 = 68056438599 := by reduce_mod_char
    change (10 : ZMod 208618645177)^69539548392 ≠ 1
    rw [h]
    decide
  · have h : (10 : ZMod 208618645177)^2640742344 = 139759387087 := by reduce_mod_char
    change (10 : ZMod 208618645177)^2640742344 ≠ 1
    rw [h]
    decide
  · have h : (10 : ZMod 208618645177)^17064 = 187164889795 := by reduce_mod_char
    change (10 : ZMod 208618645177)^17064 ≠ 1
    rw [h]
    decide

private theorem prime25169 : Nat.Prime 25169 := by
  refine lucas_primality 25169 3 (by change (3 : ZMod 25169)^25168 = 1; reduce_mod_char) ?_
  intro q hq hdiv
  have factors : 25169 - 1 = 2^4 * 11^2 * 13 := by norm_num
  have hq' : q = 2 ∨ q = 11 ∨ q = 13 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul, prime_dvd_positive_power hq (by decide : (4 : ℕ) ≠ 0),
      prime_dvd_positive_power hq (by decide : (2 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two, Nat.prime_dvd_prime_iff_eq hq prime11,
      Nat.prime_dvd_prime_iff_eq hq prime13, or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl
  · have h : (3 : ZMod 25169)^12584 = 25168 := by reduce_mod_char
    change (3 : ZMod 25169)^12584 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 25169)^2288 = 18324 := by reduce_mod_char
    change (3 : ZMod 25169)^2288 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 25169)^1936 = 19131 := by reduce_mod_char
    change (3 : ZMod 25169)^1936 ≠ 1
    rw [h]
    decide

theorem p1_prime : p1.Prime := by
  change Nat.Prime 157521680413797391
  refine lucas_primality 157521680413797391 15
    (by change (15 : ZMod 157521680413797391)^157521680413797390 = 1; reduce_mod_char) ?_
  intro q hq hdiv
  have factors : 157521680413797391 - 1 = 2 * 3 * 5 * 25169 * 208618645177 := by norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 25169 ∨ q = 208618645177 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three, Nat.prime_dvd_prime_iff_eq hq Nat.prime_five,
      Nat.prime_dvd_prime_iff_eq hq prime25169, Nat.prime_dvd_prime_iff_eq hq prime208618645177,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl | rfl
  · have h : (15 : ZMod 157521680413797391)^78760840206898695 = 157521680413797390 :=
      by reduce_mod_char
    change (15 : ZMod 157521680413797391)^78760840206898695 ≠ 1
    rw [h]
    decide
  · have h : (15 : ZMod 157521680413797391)^52507226804599130 = 119763028397498989 :=
      by reduce_mod_char
    change (15 : ZMod 157521680413797391)^52507226804599130 ≠ 1
    rw [h]
    decide
  · have h : (15 : ZMod 157521680413797391)^31504336082759478 = 72684481487673365 :=
      by reduce_mod_char
    change (15 : ZMod 157521680413797391)^31504336082759478 ≠ 1
    rw [h]
    decide
  · have h : (15 : ZMod 157521680413797391)^6258559355310 = 104554819485645696 :=
      by reduce_mod_char
    change (15 : ZMod 157521680413797391)^6258559355310 ≠ 1
    rw [h]
    decide
  · have h : (15 : ZMod 157521680413797391)^755070 = 83446476613256543 := by reduce_mod_char
    change (15 : ZMod 157521680413797391)^755070 ≠ 1
    rw [h]
    decide

theorem counted_and_infinite_of_last_four (h2 : p2.Prime) (h3 : p3.Prime) (h4 : p4.Prime)
    (h5 : p5.Prime) (hTheta : SchoenfeldTheta) (hVar : PrimeOnlyVariance202) :
    (∀ k : ℕ, 13 ≤ k → ∃ m : ℕ, Erdos470.PrimitiveWeird m ∧ m.primeFactors.card = k) ∧
    Set.Infinite Erdos470.PrimitiveWeird :=
  counted_and_infinite p1_prime h2 h3 h4 h5 hTheta hVar

#print axioms prime56081
#print axioms prime12225659
#print axioms prime208618645177
#print axioms prime25169
#print axioms p1_prime
#print axioms counted_and_infinite_of_last_four

end DeficientLiteralEntrance
