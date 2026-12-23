module

public import DeficientSecondPrime

@[expose] public section

/-!
The fixed Lucas certificate for the third entrant of the deficient chain.
Mathlib proves each modular power using the same tactic as for the first two entrants.
-/

namespace DeficientLiteralEntrance

open DeficientEntrance DeficientExceptional

private theorem prime7 : Nat.Prime 7 := by norm_num
private theorem prime11 : Nat.Prime 11 := by norm_num
private theorem prime13 : Nat.Prime 13 := by norm_num
private theorem prime31 : Nat.Prime 31 := by norm_num
private theorem prime61 : Nat.Prime 61 := by norm_num
private theorem prime73 : Nat.Prime 73 := by norm_num
private theorem prime101 : Nat.Prime 101 := by norm_num
private theorem prime103 : Nat.Prime 103 := by norm_num
private theorem prime131 : Nat.Prime 131 := by norm_num
private theorem prime199 : Nat.Prime 199 := by norm_num
private theorem prime317 : Nat.Prime 317 := by norm_num
private theorem prime431 : Nat.Prime 431 := by norm_num
private theorem prime463 : Nat.Prime 463 := by norm_num
private theorem prime557 : Nat.Prime 557 := by norm_num
private theorem prime809 : Nat.Prime 809 := by norm_num
private theorem prime1033 : Nat.Prime 1033 := by norm_num
private theorem prime1069 : Nat.Prime 1069 := by norm_num
private theorem prime1601 : Nat.Prime 1601 := by norm_num

private theorem prime131221 : Nat.Prime 131221 := by
  refine lucas_primality 131221 2 ?_ ?_
  · change (2 : ZMod 131221) ^ 131220 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 131221 - 1 = 2^2 * 3^8 * 5 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 5 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0),
      hq.prime.dvd_pow_iff_dvd (by decide : (8 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_five,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl
  · have h : (2 : ZMod 131221) ^ 65610 =
        131220 := by
      reduce_mod_char
    change (2 : ZMod 131221) ^ 65610 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 131221) ^ 43740 =
        76803 := by
      reduce_mod_char
    change (2 : ZMod 131221) ^ 43740 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 131221) ^ 26244 =
        117694 := by
      reduce_mod_char
    change (2 : ZMod 131221) ^ 26244 ≠ 1
    rw [h]
    decide

private theorem prime542205173 : Nat.Prime 542205173 := by
  refine lucas_primality 542205173 2 ?_ ?_
  · change (2 : ZMod 542205173) ^ 542205172 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 542205173 - 1 = 2^2 * 1033 * 131221 := by
    norm_num
  have hq' : q = 2 ∨ q = 1033 ∨ q = 131221 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq prime1033,
      Nat.prime_dvd_prime_iff_eq hq prime131221,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl
  · have h : (2 : ZMod 542205173) ^ 271102586 =
        542205172 := by
      reduce_mod_char
    change (2 : ZMod 542205173) ^ 271102586 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 542205173) ^ 524884 =
        89234941 := by
      reduce_mod_char
    change (2 : ZMod 542205173) ^ 524884 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 542205173) ^ 4132 =
        3246 := by
      reduce_mod_char
    change (2 : ZMod 542205173) ^ 4132 ≠ 1
    rw [h]
    decide

private theorem prime96211 : Nat.Prime 96211 := by
  refine lucas_primality 96211 2 ?_ ?_
  · change (2 : ZMod 96211) ^ 96210 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 96211 - 1 = 2 * 3^2 * 5 * 1069 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 1069 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_five,
      Nat.prime_dvd_prime_iff_eq hq prime1069,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl
  · have h : (2 : ZMod 96211) ^ 48105 =
        96210 := by
      reduce_mod_char
    change (2 : ZMod 96211) ^ 48105 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 96211) ^ 32070 =
        71726 := by
      reduce_mod_char
    change (2 : ZMod 96211) ^ 32070 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 96211) ^ 19242 =
        71863 := by
      reduce_mod_char
    change (2 : ZMod 96211) ^ 19242 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 96211) ^ 90 =
        29794 := by
      reduce_mod_char
    change (2 : ZMod 96211) ^ 90 ≠ 1
    rw [h]
    decide

private theorem prime39638933 : Nat.Prime 39638933 := by
  refine lucas_primality 39638933 2 ?_ ?_
  · change (2 : ZMod 39638933) ^ 39638932 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 39638933 - 1 = 2^2 * 103 * 96211 := by
    norm_num
  have hq' : q = 2 ∨ q = 103 ∨ q = 96211 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq prime103,
      Nat.prime_dvd_prime_iff_eq hq prime96211,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl
  · have h : (2 : ZMod 39638933) ^ 19819466 =
        39638932 := by
      reduce_mod_char
    change (2 : ZMod 39638933) ^ 19819466 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 39638933) ^ 384844 =
        18694872 := by
      reduce_mod_char
    change (2 : ZMod 39638933) ^ 384844 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 39638933) ^ 412 =
        27043760 := by
      reduce_mod_char
    change (2 : ZMod 39638933) ^ 412 ≠ 1
    rw [h]
    decide

private theorem prime554945063 : Nat.Prime 554945063 := by
  refine lucas_primality 554945063 5 ?_ ?_
  · change (5 : ZMod 554945063) ^ 554945062 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 554945063 - 1 = 2 * 7 * 39638933 := by
    norm_num
  have hq' : q = 2 ∨ q = 7 ∨ q = 39638933 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq prime7,
      Nat.prime_dvd_prime_iff_eq hq prime39638933,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl
  · have h : (5 : ZMod 554945063) ^ 277472531 =
        554945062 := by
      reduce_mod_char
    change (5 : ZMod 554945063) ^ 277472531 ≠ 1
    rw [h]
    decide
  · have h : (5 : ZMod 554945063) ^ 79277866 =
        11650844 := by
      reduce_mod_char
    change (5 : ZMod 554945063) ^ 79277866 ≠ 1
    rw [h]
    decide
  · have h : (5 : ZMod 554945063) ^ 14 =
        554064995 := by
      reduce_mod_char
    change (5 : ZMod 554945063) ^ 14 ≠ 1
    rw [h]
    decide

private theorem prime63969627302137 : Nat.Prime 63969627302137 := by
  refine lucas_primality 63969627302137 10 ?_ ?_
  · change (10 : ZMod 63969627302137) ^ 63969627302136 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 63969627302137 - 1 = 2^3 * 3^2 * 1601 * 554945063 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 1601 ∨ q = 554945063 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0),
      hq.prime.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq prime1601,
      Nat.prime_dvd_prime_iff_eq hq prime554945063,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl
  · have h : (10 : ZMod 63969627302137) ^ 31984813651068 =
        63969627302136 := by
      reduce_mod_char
    change (10 : ZMod 63969627302137) ^ 31984813651068 ≠ 1
    rw [h]
    decide
  · have h : (10 : ZMod 63969627302137) ^ 21323209100712 =
        37306412443334 := by
      reduce_mod_char
    change (10 : ZMod 63969627302137) ^ 21323209100712 ≠ 1
    rw [h]
    decide
  · have h : (10 : ZMod 63969627302137) ^ 39956044536 =
        29504785075223 := by
      reduce_mod_char
    change (10 : ZMod 63969627302137) ^ 39956044536 ≠ 1
    rw [h]
    decide
  · have h : (10 : ZMod 63969627302137) ^ 115272 =
        45358108804404 := by
      reduce_mod_char
    change (10 : ZMod 63969627302137) ^ 115272 ≠ 1
    rw [h]
    decide

private theorem prime32969 : Nat.Prime 32969 := by
  refine lucas_primality 32969 3 ?_ ?_
  · change (3 : ZMod 32969) ^ 32968 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 32969 - 1 = 2^3 * 13 * 317 := by
    norm_num
  have hq' : q = 2 ∨ q = 13 ∨ q = 317 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq prime13,
      Nat.prime_dvd_prime_iff_eq hq prime317,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl
  · have h : (3 : ZMod 32969) ^ 16484 =
        32968 := by
      reduce_mod_char
    change (3 : ZMod 32969) ^ 16484 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 32969) ^ 2536 =
        18448 := by
      reduce_mod_char
    change (3 : ZMod 32969) ^ 2536 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 32969) ^ 104 =
        25463 := by
      reduce_mod_char
    change (3 : ZMod 32969) ^ 104 ≠ 1
    rw [h]
    decide

private theorem prime3975863587 : Nat.Prime 3975863587 := by
  refine lucas_primality 3975863587 3 ?_ ?_
  · change (3 : ZMod 3975863587) ^ 3975863586 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 3975863587 - 1 = 2 * 3 * 101 * 199 * 32969 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 101 ∨ q = 199 ∨ q = 32969 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq prime101,
      Nat.prime_dvd_prime_iff_eq hq prime199,
      Nat.prime_dvd_prime_iff_eq hq prime32969,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl | rfl
  · have h : (3 : ZMod 3975863587) ^ 1987931793 =
        3975863586 := by
      reduce_mod_char
    change (3 : ZMod 3975863587) ^ 1987931793 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 3975863587) ^ 1325287862 =
        1365074209 := by
      reduce_mod_char
    change (3 : ZMod 3975863587) ^ 1325287862 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 3975863587) ^ 39364986 =
        3597941939 := by
      reduce_mod_char
    change (3 : ZMod 3975863587) ^ 39364986 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 3975863587) ^ 19979214 =
        1962900463 := by
      reduce_mod_char
    change (3 : ZMod 3975863587) ^ 19979214 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 3975863587) ^ 120594 =
        1301984001 := by
      reduce_mod_char
    change (3 : ZMod 3975863587) ^ 120594 ≠ 1
    rw [h]
    decide

private theorem prime527407 : Nat.Prime 527407 := by
  refine lucas_primality 527407 5 ?_ ?_
  · change (5 : ZMod 527407) ^ 527406 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 527407 - 1 = 2 * 3 * 11 * 61 * 131 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 61 ∨ q = 131 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq prime11,
      Nat.prime_dvd_prime_iff_eq hq prime61,
      Nat.prime_dvd_prime_iff_eq hq prime131,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl | rfl
  · have h : (5 : ZMod 527407) ^ 263703 =
        527406 := by
      reduce_mod_char
    change (5 : ZMod 527407) ^ 263703 ≠ 1
    rw [h]
    decide
  · have h : (5 : ZMod 527407) ^ 175802 =
        497791 := by
      reduce_mod_char
    change (5 : ZMod 527407) ^ 175802 ≠ 1
    rw [h]
    decide
  · have h : (5 : ZMod 527407) ^ 47946 =
        264808 := by
      reduce_mod_char
    change (5 : ZMod 527407) ^ 47946 ≠ 1
    rw [h]
    decide
  · have h : (5 : ZMod 527407) ^ 8646 =
        298587 := by
      reduce_mod_char
    change (5 : ZMod 527407) ^ 8646 ≠ 1
    rw [h]
    decide
  · have h : (5 : ZMod 527407) ^ 4026 =
        433823 := by
      reduce_mod_char
    change (5 : ZMod 527407) ^ 4026 ≠ 1
    rw [h]
    decide

private theorem prime440929943340409 : Nat.Prime 440929943340409 := by
  refine lucas_primality 440929943340409 7 ?_ ?_
  · change (7 : ZMod 440929943340409) ^ 440929943340408 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 440929943340409 - 1 = 2^3 * 3^2 * 31 * 463 * 809 * 527407 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 31 ∨ q = 463 ∨ q = 809 ∨ q = 527407 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0),
      hq.prime.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq prime31,
      Nat.prime_dvd_prime_iff_eq hq prime463,
      Nat.prime_dvd_prime_iff_eq hq prime809,
      Nat.prime_dvd_prime_iff_eq hq prime527407,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
  · have h : (7 : ZMod 440929943340409) ^ 220464971670204 =
        440929943340408 := by
      reduce_mod_char
    change (7 : ZMod 440929943340409) ^ 220464971670204 ≠ 1
    rw [h]
    decide
  · have h : (7 : ZMod 440929943340409) ^ 146976647780136 =
        173701591346061 := by
      reduce_mod_char
    change (7 : ZMod 440929943340409) ^ 146976647780136 ≠ 1
    rw [h]
    decide
  · have h : (7 : ZMod 440929943340409) ^ 14223546559368 =
        82260208285076 := by
      reduce_mod_char
    change (7 : ZMod 440929943340409) ^ 14223546559368 ≠ 1
    rw [h]
    decide
  · have h : (7 : ZMod 440929943340409) ^ 952332491016 =
        322540084191997 := by
      reduce_mod_char
    change (7 : ZMod 440929943340409) ^ 952332491016 ≠ 1
    rw [h]
    decide
  · have h : (7 : ZMod 440929943340409) ^ 545030832312 =
        381487326636339 := by
      reduce_mod_char
    change (7 : ZMod 440929943340409) ^ 545030832312 ≠ 1
    rw [h]
    decide
  · have h : (7 : ZMod 440929943340409) ^ 836033544 =
        219251944941275 := by
      reduce_mod_char
    change (7 : ZMod 440929943340409) ^ 836033544 ≠ 1
    rw [h]
    decide

private theorem prime73629246858094422129057487 : Nat.Prime 73629246858094422129057487 := by
  refine lucas_primality 73629246858094422129057487 6 ?_ ?_
  · change (6 : ZMod 73629246858094422129057487) ^ 73629246858094422129057486 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 73629246858094422129057487 - 1 = 2 * 3 * 7 * 3975863587 * 440929943340409 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 3975863587 ∨ q = 440929943340409 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq prime7,
      Nat.prime_dvd_prime_iff_eq hq prime3975863587,
      Nat.prime_dvd_prime_iff_eq hq prime440929943340409,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl | rfl
  · have h : (6 : ZMod 73629246858094422129057487) ^ 36814623429047211064528743 =
        73629246858094422129057486 := by
      reduce_mod_char
    change (6 : ZMod 73629246858094422129057487) ^ 36814623429047211064528743 ≠ 1
    rw [h]
    decide
  · have h : (6 : ZMod 73629246858094422129057487) ^ 24543082286031474043019162 =
        5375274342283665519176076 := by
      reduce_mod_char
    change (6 : ZMod 73629246858094422129057487) ^ 24543082286031474043019162 ≠ 1
    rw [h]
    decide
  · have h : (6 : ZMod 73629246858094422129057487) ^ 10518463836870631732722498 =
        69513670382765359870173430 := by
      reduce_mod_char
    change (6 : ZMod 73629246858094422129057487) ^ 10518463836870631732722498 ≠ 1
    rw [h]
    decide
  · have h : (6 : ZMod 73629246858094422129057487) ^ 18519057620297178 =
        756865718820308147284814 := by
      reduce_mod_char
    change (6 : ZMod 73629246858094422129057487) ^ 18519057620297178 ≠ 1
    rw [h]
    decide
  · have h : (6 : ZMod 73629246858094422129057487) ^ 166986270654 =
        23225453717050220873837687 := by
      reduce_mod_char
    change (6 : ZMod 73629246858094422129057487) ^ 166986270654 ≠ 1
    rw [h]
    decide

private theorem prime294516987432377688516229949 : Nat.Prime 294516987432377688516229949 := by
  refine lucas_primality 294516987432377688516229949 2 ?_ ?_
  · change (2 : ZMod 294516987432377688516229949) ^ 294516987432377688516229948 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 294516987432377688516229949 - 1 = 2^2 * 73629246858094422129057487 := by
    norm_num
  have hq' : q = 2 ∨ q = 73629246858094422129057487 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq prime73629246858094422129057487,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl
  · have h : (2 : ZMod 294516987432377688516229949) ^ 147258493716188844258114974 =
        294516987432377688516229948 := by
      reduce_mod_char
    change (2 : ZMod 294516987432377688516229949) ^ 147258493716188844258114974 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 294516987432377688516229949) ^ 4 =
        16 := by
      reduce_mod_char
    change (2 : ZMod 294516987432377688516229949) ^ 4 ≠ 1
    rw [h]
    decide

private theorem prime33619 : Nat.Prime 33619 := by
  refine lucas_primality 33619 2 ?_ ?_
  · change (2 : ZMod 33619) ^ 33618 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 33619 - 1 = 2 * 3 * 13 * 431 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 431 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq prime13,
      Nat.prime_dvd_prime_iff_eq hq prime431,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl
  · have h : (2 : ZMod 33619) ^ 16809 =
        33618 := by
      reduce_mod_char
    change (2 : ZMod 33619) ^ 16809 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 33619) ^ 11206 =
        19651 := by
      reduce_mod_char
    change (2 : ZMod 33619) ^ 11206 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 33619) ^ 2586 =
        15835 := by
      reduce_mod_char
    change (2 : ZMod 33619) ^ 2586 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 33619) ^ 78 =
        10542 := by
      reduce_mod_char
    change (2 : ZMod 33619) ^ 78 ≠ 1
    rw [h]
    decide

private theorem prime19802733200978211020454269310863 :
    Nat.Prime 19802733200978211020454269310863 := by
  refine lucas_primality 19802733200978211020454269310863 5 ?_ ?_
  · change (5 : ZMod 19802733200978211020454269310863) ^ 19802733200978211020454269310862 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 19802733200978211020454269310863 - 1 =
      2 * 33619 * 294516987432377688516229949 := by
    norm_num
  have hq' : q = 2 ∨ q = 33619 ∨ q = 294516987432377688516229949 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq prime33619,
      Nat.prime_dvd_prime_iff_eq hq prime294516987432377688516229949,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl
  · have h : (5 : ZMod 19802733200978211020454269310863) ^ 9901366600489105510227134655431 =
        19802733200978211020454269310862 := by
      reduce_mod_char
    change (5 : ZMod 19802733200978211020454269310863) ^ 9901366600489105510227134655431 ≠ 1
    rw [h]
    decide
  · have h : (5 : ZMod 19802733200978211020454269310863) ^ 589033974864755377032459898 =
        1388359508714420374862784140302 := by
      reduce_mod_char
    change (5 : ZMod 19802733200978211020454269310863) ^ 589033974864755377032459898 ≠ 1
    rw [h]
    decide
  · have h : (5 : ZMod 19802733200978211020454269310863) ^ 67238 =
        8583192786301081376671269080300 := by
      reduce_mod_char
    change (5 : ZMod 19802733200978211020454269310863) ^ 67238 ≠ 1
    rw [h]
    decide

private theorem prime80209 : Nat.Prime 80209 := by
  refine lucas_primality 80209 14 ?_ ?_
  · change (14 : ZMod 80209) ^ 80208 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 80209 - 1 = 2^4 * 3^2 * 557 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 557 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0),
      hq.prime.dvd_pow_iff_dvd (by decide : (4 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq prime557,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl
  · have h : (14 : ZMod 80209) ^ 40104 =
        80208 := by
      reduce_mod_char
    change (14 : ZMod 80209) ^ 40104 ≠ 1
    rw [h]
    decide
  · have h : (14 : ZMod 80209) ^ 26736 =
        68680 := by
      reduce_mod_char
    change (14 : ZMod 80209) ^ 26736 ≠ 1
    rw [h]
    decide
  · have h : (14 : ZMod 80209) ^ 144 =
        72177 := by
      reduce_mod_char
    change (14 : ZMod 80209) ^ 144 ≠ 1
    rw [h]
    decide

private theorem prime3710402950213122461599744113994104217313 :
    Nat.Prime 3710402950213122461599744113994104217313 := by
  refine lucas_primality 3710402950213122461599744113994104217313 3 ?_ ?_
  · change (3 : ZMod 3710402950213122461599744113994104217313) ^ 3710402950213122461599744113994104217312 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 3710402950213122461599744113994104217313 - 1 =
      2^5 * 73 * 80209 * 19802733200978211020454269310863 := by
    norm_num
  have hq' : q = 2 ∨ q = 73 ∨ q = 80209 ∨ q = 19802733200978211020454269310863 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (5 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq prime73,
      Nat.prime_dvd_prime_iff_eq hq prime80209,
      Nat.prime_dvd_prime_iff_eq hq prime19802733200978211020454269310863,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl
  · have h : (3 : ZMod 3710402950213122461599744113994104217313) ^ 1855201475106561230799872056997052108656 =
        3710402950213122461599744113994104217312 := by
      reduce_mod_char
    change (3 : ZMod 3710402950213122461599744113994104217313) ^ 1855201475106561230799872056997052108656 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 3710402950213122461599744113994104217313) ^ 50827437674152362487667727588960331744 =
        2397414216033063879446200230498176382083 := by
      reduce_mod_char
    change (3 : ZMod 3710402950213122461599744113994104217313) ^ 50827437674152362487667727588960331744 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 3710402950213122461599744113994104217313) ^ 46259184757485100943781173110175968 =
        1847596246831039015738355777660442343890 := by
      reduce_mod_char
    change (3 : ZMod 3710402950213122461599744113994104217313) ^ 46259184757485100943781173110175968 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 3710402950213122461599744113994104217313) ^ 187368224 =
        1701098897098193775547175355670065870639 := by
      reduce_mod_char
    change (3 : ZMod 3710402950213122461599744113994104217313) ^ 187368224 ≠ 1
    rw [h]
    decide

theorem p3_prime : p3.Prime := by
  change Nat.Prime 37578669993917813432917774826581790747078775825522124123800416597
  refine lucas_primality 37578669993917813432917774826581790747078775825522124123800416597 2 ?_ ?_
  · change (2 : ZMod 37578669993917813432917774826581790747078775825522124123800416597) ^ 37578669993917813432917774826581790747078775825522124123800416596 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 37578669993917813432917774826581790747078775825522124123800416597 - 1 =
      2^2 * 73 * 542205173 * 63969627302137 * 3710402950213122461599744113994104217313 := by
    norm_num
  have hq' :
      q = 2 ∨ q = 73 ∨ q = 542205173 ∨ q = 63969627302137 ∨ q = 3710402950213122461599744113994104217313 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq prime73,
      Nat.prime_dvd_prime_iff_eq hq prime542205173,
      Nat.prime_dvd_prime_iff_eq hq prime63969627302137,
      Nat.prime_dvd_prime_iff_eq hq prime3710402950213122461599744113994104217313,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl | rfl
  · have h : (2 : ZMod 37578669993917813432917774826581790747078775825522124123800416597) ^ 18789334996958906716458887413290895373539387912761062061900208298 =
        37578669993917813432917774826581790747078775825522124123800416596 := by
      reduce_mod_char
    change (2 : ZMod 37578669993917813432917774826581790747078775825522124123800416597) ^ 18789334996958906716458887413290895373539387912761062061900208298 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 37578669993917813432917774826581790747078775825522124123800416597) ^ 514776301286545389492024312692901243110668161993453755120553652 =
        27148075426904528048133480804896341092515225705009060717038856583 := by
      reduce_mod_char
    change (2 : ZMod 37578669993917813432917774826581790747078775825522124123800416597) ^ 514776301286545389492024312692901243110668161993453755120553652 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 37578669993917813432917774826581790747078775825522124123800416597) ^ 69307103408837844918380693550818982590339055701930981252 =
        34850831673626750082165497745530870180448382167993351710870775446 := by
      reduce_mod_char
    change (2 : ZMod 37578669993917813432917774826581790747078775825522124123800416597) ^ 69307103408837844918380693550818982590339055701930981252 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 37578669993917813432917774826581790747078775825522124123800416597) ^ 587445504667844803739267533312500259453441629963508 =
        1829407266197488724713388309003802892765757135499389577774174914 := by
      reduce_mod_char
    change (2 : ZMod 37578669993917813432917774826581790747078775825522124123800416597) ^ 587445504667844803739267533312500259453441629963508 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 37578669993917813432917774826581790747078775825522124123800416597) ^ 10127921548725408883572692 =
        22443385276028658616274606011481460604776693898453737068856974201 := by
      reduce_mod_char
    change (2 : ZMod 37578669993917813432917774826581790747078775825522124123800416597) ^ 10127921548725408883572692 ≠ 1
    rw [h]
    decide

theorem counted_and_infinite_of_last_two (h4 : p4.Prime) (h5 : p5.Prime)
    (hTheta : SchoenfeldTheta) (hVar : PrimeOnlyVariance202) :
    (∀ k : ℕ, 13 ≤ k → ∃ m : ℕ, Erdos470.PrimitiveWeird m ∧ m.primeFactors.card = k) ∧
    Set.Infinite Erdos470.PrimitiveWeird :=
  counted_and_infinite_of_last_three p3_prime h4 h5 hTheta hVar

#print axioms prime131221
#print axioms prime542205173
#print axioms prime96211
#print axioms prime39638933
#print axioms prime554945063
#print axioms prime63969627302137
#print axioms prime32969
#print axioms prime3975863587
#print axioms prime527407
#print axioms prime440929943340409
#print axioms prime73629246858094422129057487
#print axioms prime294516987432377688516229949
#print axioms prime33619
#print axioms prime19802733200978211020454269310863
#print axioms prime80209
#print axioms prime3710402950213122461599744113994104217313
#print axioms p3_prime
#print axioms counted_and_infinite_of_last_two

end DeficientLiteralEntrance
