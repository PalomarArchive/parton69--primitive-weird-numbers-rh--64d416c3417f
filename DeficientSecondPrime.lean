module

public import DeficientFirstPrime

@[expose] public section

/-!
A fixed Lucas certificate for the second entrant of the deficient chain.
The nested certificates use the same proof-producing modular-power tactic
as the first entrant.
-/

namespace DeficientLiteralEntrance

open DeficientEntrance DeficientExceptional

private theorem prime7 : Nat.Prime 7 := by norm_num
private theorem prime11 : Nat.Prime 11 := by norm_num
private theorem prime13 : Nat.Prime 13 := by norm_num
private theorem prime31 : Nat.Prime 31 := by norm_num
private theorem prime37 : Nat.Prime 37 := by norm_num
private theorem prime317 : Nat.Prime 317 := by norm_num
private theorem prime367 : Nat.Prime 367 := by norm_num
private theorem prime719 : Nat.Prime 719 := by norm_num
private theorem prime937 : Nat.Prime 937 := by norm_num

private theorem prime3671 : Nat.Prime 3671 := by
  refine lucas_primality 3671 13 ?_ ?_
  · change (13 : ZMod 3671) ^ 3670 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 3671 - 1 = 2 * 5 * 367 := by
    norm_num
  have hq' : q = 2 ∨ q = 5 ∨ q = 367 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_five,
      Nat.prime_dvd_prime_iff_eq hq prime367,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl
  · have h : (13 : ZMod 3671) ^ 1835 = 3670 := by
      reduce_mod_char
    change (13 : ZMod 3671) ^ 1835 ≠ 1
    rw [h]
    decide
  · have h : (13 : ZMod 3671) ^ 734 = 846 := by
      reduce_mod_char
    change (13 : ZMod 3671) ^ 734 ≠ 1
    rw [h]
    decide
  · have h : (13 : ZMod 3671) ^ 10 = 830 := by
      reduce_mod_char
    change (13 : ZMod 3671) ^ 10 ≠ 1
    rw [h]
    decide

private theorem prime132157 : Nat.Prime 132157 := by
  refine lucas_primality 132157 2 ?_ ?_
  · change (2 : ZMod 132157) ^ 132156 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 132157 - 1 = 2^2 * 3^2 * 3671 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 3671 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq prime3671,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl
  · have h : (2 : ZMod 132157) ^ 66078 = 132156 := by
      reduce_mod_char
    change (2 : ZMod 132157) ^ 66078 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 132157) ^ 44052 = 22740 := by
      reduce_mod_char
    change (2 : ZMod 132157) ^ 44052 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 132157) ^ 36 = 83405 := by
      reduce_mod_char
    change (2 : ZMod 132157) ^ 36 ≠ 1
    rw [h]
    decide

private theorem prime528629 : Nat.Prime 528629 := by
  refine lucas_primality 528629 2 ?_ ?_
  · change (2 : ZMod 528629) ^ 528628 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 528629 - 1 = 2^2 * 132157 := by
    norm_num
  have hq' : q = 2 ∨ q = 132157 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq prime132157,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl
  · have h : (2 : ZMod 528629) ^ 264314 = 528628 := by
      reduce_mod_char
    change (2 : ZMod 528629) ^ 264314 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 528629) ^ 4 = 16 := by
      reduce_mod_char
    change (2 : ZMod 528629) ^ 4 ≠ 1
    rw [h]
    decide

private theorem prime7400807 : Nat.Prime 7400807 := by
  refine lucas_primality 7400807 5 ?_ ?_
  · change (5 : ZMod 7400807) ^ 7400806 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 7400807 - 1 = 2 * 7 * 528629 := by
    norm_num
  have hq' : q = 2 ∨ q = 7 ∨ q = 528629 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq prime7,
      Nat.prime_dvd_prime_iff_eq hq prime528629,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl
  · have h : (5 : ZMod 7400807) ^ 3700403 = 7400806 := by
      reduce_mod_char
    change (5 : ZMod 7400807) ^ 3700403 ≠ 1
    rw [h]
    decide
  · have h : (5 : ZMod 7400807) ^ 1057258 = 1854655 := by
      reduce_mod_char
    change (5 : ZMod 7400807) ^ 1057258 ≠ 1
    rw [h]
    decide
  · have h : (5 : ZMod 7400807) ^ 14 = 5250657 := by
      reduce_mod_char
    change (5 : ZMod 7400807) ^ 14 ≠ 1
    rw [h]
    decide

private theorem prime487964808739 : Nat.Prime 487964808739 := by
  refine lucas_primality 487964808739 2 ?_ ?_
  · change (2 : ZMod 487964808739) ^ 487964808738 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 487964808739 - 1 = 2 * 3^4 * 11 * 37 * 7400807 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 37 ∨ q = 7400807 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (4 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq prime11,
      Nat.prime_dvd_prime_iff_eq hq prime37,
      Nat.prime_dvd_prime_iff_eq hq prime7400807,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl | rfl
  · have h : (2 : ZMod 487964808739) ^ 243982404369 = 487964808738 := by
      reduce_mod_char
    change (2 : ZMod 487964808739) ^ 243982404369 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 487964808739) ^ 162654936246 = 73201424338 := by
      reduce_mod_char
    change (2 : ZMod 487964808739) ^ 162654936246 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 487964808739) ^ 44360437158 = 195107750975 := by
      reduce_mod_char
    change (2 : ZMod 487964808739) ^ 44360437158 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 487964808739) ^ 13188238074 = 242003852115 := by
      reduce_mod_char
    change (2 : ZMod 487964808739) ^ 13188238074 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 487964808739) ^ 65934 = 199068526231 := by
      reduce_mod_char
    change (2 : ZMod 487964808739) ^ 65934 ≠ 1
    rw [h]
    decide

private theorem prime8629 : Nat.Prime 8629 := by
  refine lucas_primality 8629 6 ?_ ?_
  · change (6 : ZMod 8629) ^ 8628 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 8629 - 1 = 2^2 * 3 * 719 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 719 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq prime719,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl
  · have h : (6 : ZMod 8629) ^ 4314 = 8628 := by
      reduce_mod_char
    change (6 : ZMod 8629) ^ 4314 ≠ 1
    rw [h]
    decide
  · have h : (6 : ZMod 8629) ^ 2876 = 3306 := by
      reduce_mod_char
    change (6 : ZMod 8629) ^ 2876 ≠ 1
    rw [h]
    decide
  · have h : (6 : ZMod 8629) ^ 12 = 4909 := by
      reduce_mod_char
    change (6 : ZMod 8629) ^ 12 ≠ 1
    rw [h]
    decide

private theorem prime615478888366442044933 : Nat.Prime 615478888366442044933 := by
  refine lucas_primality 615478888366442044933 5 ?_ ?_
  · change (5 : ZMod 615478888366442044933) ^ 615478888366442044932 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 615478888366442044933 - 1 = 2^2 * 3 * 13 * 937 * 8629 * 487964808739 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 937 ∨ q = 8629 ∨ q = 487964808739 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq prime13,
      Nat.prime_dvd_prime_iff_eq hq prime937,
      Nat.prime_dvd_prime_iff_eq hq prime8629,
      Nat.prime_dvd_prime_iff_eq hq prime487964808739,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
  · have h : (5 : ZMod 615478888366442044933) ^ 307739444183221022466 = 615478888366442044932 := by
      reduce_mod_char
    change (5 : ZMod 615478888366442044933) ^ 307739444183221022466 ≠ 1
    rw [h]
    decide
  · have h : (5 : ZMod 615478888366442044933) ^ 205159629455480681644 = 554330689520691150185 := by
      reduce_mod_char
    change (5 : ZMod 615478888366442044933) ^ 205159629455480681644 ≠ 1
    rw [h]
    decide
  · have h : (5 : ZMod 615478888366442044933) ^ 47344529874341695764 = 504614152772156866655 := by
      reduce_mod_char
    change (5 : ZMod 615478888366442044933) ^ 47344529874341695764 ≠ 1
    rw [h]
    decide
  · have h : (5 : ZMod 615478888366442044933) ^ 656861140198977636 = 85527723961019339681 := by
      reduce_mod_char
    change (5 : ZMod 615478888366442044933) ^ 656861140198977636 ≠ 1
    rw [h]
    decide
  · have h : (5 : ZMod 615478888366442044933) ^ 71326792022997108 = 390103753100317854790 := by
      reduce_mod_char
    change (5 : ZMod 615478888366442044933) ^ 71326792022997108 ≠ 1
    rw [h]
    decide
  · have h : (5 : ZMod 615478888366442044933) ^ 1261318188 = 166879009817133878794 := by
      reduce_mod_char
    change (5 : ZMod 615478888366442044933) ^ 1261318188 ≠ 1
    rw [h]
    decide

private theorem prime432389 : Nat.Prime 432389 := by
  refine lucas_primality 432389 2 ?_ ?_
  · change (2 : ZMod 432389) ^ 432388 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 432389 - 1 = 2^2 * 11 * 31 * 317 := by
    norm_num
  have hq' : q = 2 ∨ q = 11 ∨ q = 31 ∨ q = 317 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq prime11,
      Nat.prime_dvd_prime_iff_eq hq prime31,
      Nat.prime_dvd_prime_iff_eq hq prime317,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl
  · have h : (2 : ZMod 432389) ^ 216194 = 432388 := by
      reduce_mod_char
    change (2 : ZMod 432389) ^ 216194 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 432389) ^ 39308 = 63988 := by
      reduce_mod_char
    change (2 : ZMod 432389) ^ 39308 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 432389) ^ 13948 = 197174 := by
      reduce_mod_char
    change (2 : ZMod 432389) ^ 13948 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 432389) ^ 1364 = 350369 := by
      reduce_mod_char
    change (2 : ZMod 432389) ^ 1364 ≠ 1
    rw [h]
    decide

private theorem prime6607 : Nat.Prime 6607 := by
  refine lucas_primality 6607 3 ?_ ?_
  · change (3 : ZMod 6607) ^ 6606 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 6607 - 1 = 2 * 3^2 * 367 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 367 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq prime367,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl
  · have h : (3 : ZMod 6607) ^ 3303 = 6606 := by
      reduce_mod_char
    change (3 : ZMod 6607) ^ 3303 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 6607) ^ 2202 = 1518 := by
      reduce_mod_char
    change (3 : ZMod 6607) ^ 2202 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 6607) ^ 18 = 5830 := by
      reduce_mod_char
    change (3 : ZMod 6607) ^ 18 ≠ 1
    rw [h]
    decide

theorem p2_prime : p2.Prime := by
  change Nat.Prime 1550817487524157389267302161965439
  refine lucas_primality 1550817487524157389267302161965439 3 ?_ ?_
  · change (3 : ZMod 1550817487524157389267302161965439) ^ 1550817487524157389267302161965438 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 1550817487524157389267302161965439 - 1 = 2 * 3^2 * 7^2 * 6607 * 432389 * 615478888366442044933 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 6607 ∨ q = 432389 ∨ q = 615478888366442044933 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq prime7,
      Nat.prime_dvd_prime_iff_eq hq prime6607,
      Nat.prime_dvd_prime_iff_eq hq prime432389,
      Nat.prime_dvd_prime_iff_eq hq prime615478888366442044933,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
  · have h : (3 : ZMod 1550817487524157389267302161965439) ^ 775408743762078694633651080982719 = 1550817487524157389267302161965438 := by
      reduce_mod_char
    change (3 : ZMod 1550817487524157389267302161965439) ^ 775408743762078694633651080982719 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 1550817487524157389267302161965439) ^ 516939162508052463089100720655146 = 735267699840259888205065804990485 := by
      reduce_mod_char
    change (3 : ZMod 1550817487524157389267302161965439) ^ 516939162508052463089100720655146 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 1550817487524157389267302161965439) ^ 221545355360593912752471737423634 = 369948552386492440718943219287182 := by
      reduce_mod_char
    change (3 : ZMod 1550817487524157389267302161965439) ^ 221545355360593912752471737423634 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 1550817487524157389267302161965439) ^ 234723397536575963261283814434 = 847590926923008199517702282915665 := by
      reduce_mod_char
    change (3 : ZMod 1550817487524157389267302161965439) ^ 234723397536575963261283814434 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 1550817487524157389267302161965439) ^ 3586625671615506845149395942 = 263826977185425267022724592843307 := by
      reduce_mod_char
    change (3 : ZMod 1550817487524157389267302161965439) ^ 3586625671615506845149395942 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 1550817487524157389267302161965439) ^ 2519692416486 = 655169706550427673480369469520212 := by
      reduce_mod_char
    change (3 : ZMod 1550817487524157389267302161965439) ^ 2519692416486 ≠ 1
    rw [h]
    decide

theorem counted_and_infinite_of_last_three (h3 : p3.Prime) (h4 : p4.Prime) (h5 : p5.Prime)
    (hTheta : SchoenfeldTheta) (hVar : PrimeOnlyVariance202) :
    (∀ k : ℕ, 13 ≤ k → ∃ m : ℕ, Erdos470.PrimitiveWeird m ∧ m.primeFactors.card = k) ∧
    Set.Infinite Erdos470.PrimitiveWeird :=
  counted_and_infinite_of_last_four p2_prime h3 h4 h5 hTheta hVar

#print axioms prime3671
#print axioms prime132157
#print axioms prime528629
#print axioms prime7400807
#print axioms prime487964808739
#print axioms prime8629
#print axioms prime615478888366442044933
#print axioms prime432389
#print axioms prime6607
#print axioms p2_prime
#print axioms counted_and_infinite_of_last_three

end DeficientLiteralEntrance
