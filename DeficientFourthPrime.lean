module

public import DeficientThirdPrime

@[expose] public section

/-!
The fourth entrant's fixed Lucas certificate.
Each predecessor is completely factored into smaller certified primes.
-/

namespace DeficientLiteralEntrance

open DeficientEntrance DeficientExceptional

private theorem prime7 : Nat.Prime 7 := by norm_num
private theorem prime11 : Nat.Prime 11 := by norm_num
private theorem prime13 : Nat.Prime 13 := by norm_num
private theorem prime17 : Nat.Prime 17 := by norm_num
private theorem prime19 : Nat.Prime 19 := by norm_num
private theorem prime23 : Nat.Prime 23 := by norm_num
private theorem prime29 : Nat.Prime 29 := by norm_num
private theorem prime31 : Nat.Prime 31 := by norm_num
private theorem prime37 : Nat.Prime 37 := by norm_num
private theorem prime43 : Nat.Prime 43 := by norm_num
private theorem prime47 : Nat.Prime 47 := by norm_num
private theorem prime59 : Nat.Prime 59 := by norm_num
private theorem prime61 : Nat.Prime 61 := by norm_num
private theorem prime67 : Nat.Prime 67 := by norm_num
private theorem prime73 : Nat.Prime 73 := by norm_num
private theorem prime79 : Nat.Prime 79 := by norm_num
private theorem prime103 : Nat.Prime 103 := by norm_num
private theorem prime139 : Nat.Prime 139 := by norm_num
private theorem prime197 : Nat.Prime 197 := by norm_num
private theorem prime251 : Nat.Prime 251 := by norm_num
private theorem prime263 : Nat.Prime 263 := by norm_num
private theorem prime397 : Nat.Prime 397 := by norm_num
private theorem prime461 : Nat.Prime 461 := by norm_num
private theorem prime509 : Nat.Prime 509 := by norm_num
private theorem prime1009 : Nat.Prime 1009 := by norm_num
private theorem prime1051 : Nat.Prime 1051 := by norm_num
private theorem prime1361 : Nat.Prime 1361 := by norm_num
private theorem prime1901 : Nat.Prime 1901 := by norm_num

private theorem prime4729 : Nat.Prime 4729 := by
  refine lucas_primality 4729 17 ?_ ?_
  · change
      (17 : ZMod 4729) ^
        4728 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 4729 - 1 = 2^3 * 3 * 197 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 197 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq prime197,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl
  · have h : (17 : ZMod 4729) ^ 2364 = 4728 := by
      reduce_mod_char
    change (17 : ZMod 4729) ^ 2364 ≠ 1
    rw [h]
    decide
  · have h : (17 : ZMod 4729) ^ 1576 = 2036 := by
      reduce_mod_char
    change (17 : ZMod 4729) ^ 1576 ≠ 1
    rw [h]
    decide
  · have h : (17 : ZMod 4729) ^ 24 = 4307 := by
      reduce_mod_char
    change (17 : ZMod 4729) ^ 24 ≠ 1
    rw [h]
    decide

private theorem prime774042721 : Nat.Prime 774042721 := by
  refine lucas_primality 774042721 53 ?_ ?_
  · change
      (53 : ZMod 774042721) ^
        774042720 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 774042721 - 1 = 2^5 * 3 * 5 * 11 * 31 * 4729 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 31 ∨ q = 4729 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (5 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_five,
      Nat.prime_dvd_prime_iff_eq hq prime11,
      Nat.prime_dvd_prime_iff_eq hq prime31,
      Nat.prime_dvd_prime_iff_eq hq prime4729,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
  · have h : (53 : ZMod 774042721) ^ 387021360 = 774042720 := by
      reduce_mod_char
    change (53 : ZMod 774042721) ^ 387021360 ≠ 1
    rw [h]
    decide
  · have h : (53 : ZMod 774042721) ^ 258014240 = 187194907 := by
      reduce_mod_char
    change (53 : ZMod 774042721) ^ 258014240 ≠ 1
    rw [h]
    decide
  · have h : (53 : ZMod 774042721) ^ 154808544 = 192213256 := by
      reduce_mod_char
    change (53 : ZMod 774042721) ^ 154808544 ≠ 1
    rw [h]
    decide
  · have h : (53 : ZMod 774042721) ^ 70367520 = 135537487 := by
      reduce_mod_char
    change (53 : ZMod 774042721) ^ 70367520 ≠ 1
    rw [h]
    decide
  · have h : (53 : ZMod 774042721) ^ 24969120 = 543828929 := by
      reduce_mod_char
    change (53 : ZMod 774042721) ^ 24969120 ≠ 1
    rw [h]
    decide
  · have h : (53 : ZMod 774042721) ^ 163680 = 418124353 := by
      reduce_mod_char
    change (53 : ZMod 774042721) ^ 163680 ≠ 1
    rw [h]
    decide

private theorem prime92461 : Nat.Prime 92461 := by
  refine lucas_primality 92461 2 ?_ ?_
  · change
      (2 : ZMod 92461) ^
        92460 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 92461 - 1 = 2^2 * 3 * 5 * 23 * 67 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 23 ∨ q = 67 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_five,
      Nat.prime_dvd_prime_iff_eq hq prime23,
      Nat.prime_dvd_prime_iff_eq hq prime67,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl | rfl
  · have h : (2 : ZMod 92461) ^ 46230 = 92460 := by
      reduce_mod_char
    change (2 : ZMod 92461) ^ 46230 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 92461) ^ 30820 = 31088 := by
      reduce_mod_char
    change (2 : ZMod 92461) ^ 30820 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 92461) ^ 18492 = 28301 := by
      reduce_mod_char
    change (2 : ZMod 92461) ^ 18492 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 92461) ^ 4020 = 74019 := by
      reduce_mod_char
    change (2 : ZMod 92461) ^ 4020 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 92461) ^ 1380 = 48545 := by
      reduce_mod_char
    change (2 : ZMod 92461) ^ 1380 ≠ 1
    rw [h]
    decide

private theorem prime10091 : Nat.Prime 10091 := by
  refine lucas_primality 10091 2 ?_ ?_
  · change
      (2 : ZMod 10091) ^
        10090 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 10091 - 1 = 2 * 5 * 1009 := by
    norm_num
  have hq' : q = 2 ∨ q = 5 ∨ q = 1009 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_five,
      Nat.prime_dvd_prime_iff_eq hq prime1009,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl
  · have h : (2 : ZMod 10091) ^ 5045 = 10090 := by
      reduce_mod_char
    change (2 : ZMod 10091) ^ 5045 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 10091) ^ 2018 = 6116 := by
      reduce_mod_char
    change (2 : ZMod 10091) ^ 2018 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 10091) ^ 10 = 1024 := by
      reduce_mod_char
    change (2 : ZMod 10091) ^ 10 ≠ 1
    rw [h]
    decide

private theorem prime11657 : Nat.Prime 11657 := by
  refine lucas_primality 11657 3 ?_ ?_
  · change
      (3 : ZMod 11657) ^
        11656 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 11657 - 1 = 2^3 * 31 * 47 := by
    norm_num
  have hq' : q = 2 ∨ q = 31 ∨ q = 47 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq prime31,
      Nat.prime_dvd_prime_iff_eq hq prime47,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl
  · have h : (3 : ZMod 11657) ^ 5828 = 11656 := by
      reduce_mod_char
    change (3 : ZMod 11657) ^ 5828 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 11657) ^ 376 = 1158 := by
      reduce_mod_char
    change (3 : ZMod 11657) ^ 376 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 11657) ^ 248 = 3151 := by
      reduce_mod_char
    change (3 : ZMod 11657) ^ 248 ≠ 1
    rw [h]
    decide

private theorem prime16333 : Nat.Prime 16333 := by
  refine lucas_primality 16333 2 ?_ ?_
  · change
      (2 : ZMod 16333) ^
        16332 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 16333 - 1 = 2^2 * 3 * 1361 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 1361 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq prime1361,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl
  · have h : (2 : ZMod 16333) ^ 8166 = 16332 := by
      reduce_mod_char
    change (2 : ZMod 16333) ^ 8166 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 16333) ^ 5444 = 14783 := by
      reduce_mod_char
    change (2 : ZMod 16333) ^ 5444 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 16333) ^ 12 = 4096 := by
      reduce_mod_char
    change (2 : ZMod 16333) ^ 12 ≠ 1
    rw [h]
    decide

private theorem prime1706082115935049 : Nat.Prime 1706082115935049 := by
  refine lucas_primality 1706082115935049 7 ?_ ?_
  · change
      (7 : ZMod 1706082115935049) ^
        1706082115935048 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 1706082115935049 - 1 = 2^3 * 3 * 37 * 10091 * 11657 * 16333 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 37 ∨ q = 10091 ∨ q = 11657 ∨ q = 16333 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq prime37,
      Nat.prime_dvd_prime_iff_eq hq prime10091,
      Nat.prime_dvd_prime_iff_eq hq prime11657,
      Nat.prime_dvd_prime_iff_eq hq prime16333,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
  · have h : (7 : ZMod 1706082115935049) ^ 853041057967524 = 1706082115935048 := by
      reduce_mod_char
    change (7 : ZMod 1706082115935049) ^ 853041057967524 ≠ 1
    rw [h]
    decide
  · have h : (7 : ZMod 1706082115935049) ^ 568694038645016 = 3226245063640 := by
      reduce_mod_char
    change (7 : ZMod 1706082115935049) ^ 568694038645016 ≠ 1
    rw [h]
    decide
  · have h : (7 : ZMod 1706082115935049) ^ 46110327457704 = 22723003504033 := by
      reduce_mod_char
    change (7 : ZMod 1706082115935049) ^ 46110327457704 ≠ 1
    rw [h]
    decide
  · have h : (7 : ZMod 1706082115935049) ^ 169069677528 = 1070004386186773 := by
      reduce_mod_char
    change (7 : ZMod 1706082115935049) ^ 169069677528 ≠ 1
    rw [h]
    decide
  · have h : (7 : ZMod 1706082115935049) ^ 146356877064 = 367997527159142 := by
      reduce_mod_char
    change (7 : ZMod 1706082115935049) ^ 146356877064 ≠ 1
    rw [h]
    decide
  · have h : (7 : ZMod 1706082115935049) ^ 104456138856 = 133575329190102 := by
      reduce_mod_char
    change (7 : ZMod 1706082115935049) ^ 104456138856 ≠ 1
    rw [h]
    decide

private theorem prime630984234085882262357 : Nat.Prime 630984234085882262357 := by
  refine lucas_primality 630984234085882262357 2 ?_ ?_
  · change
      (2 : ZMod 630984234085882262357) ^
        630984234085882262356 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 630984234085882262357 - 1 = 2^2 * 92461 * 1706082115935049 := by
    norm_num
  have hq' : q = 2 ∨ q = 92461 ∨ q = 1706082115935049 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq prime92461,
      Nat.prime_dvd_prime_iff_eq hq prime1706082115935049,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl
  · have h : (2 : ZMod 630984234085882262357) ^ 315492117042941131178 = 630984234085882262356 := by
      reduce_mod_char
    change (2 : ZMod 630984234085882262357) ^ 315492117042941131178 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 630984234085882262357) ^ 6824328463740196 = 415779838110492524556 := by
      reduce_mod_char
    change (2 : ZMod 630984234085882262357) ^ 6824328463740196 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 630984234085882262357) ^ 369844 = 271224489098469388354 := by
      reduce_mod_char
    change (2 : ZMod 630984234085882262357) ^ 369844 ≠ 1
    rw [h]
    decide

private theorem prime1052481702455251613611477 : Nat.Prime 1052481702455251613611477 := by
  refine lucas_primality 1052481702455251613611477 2 ?_ ?_
  · change
      (2 : ZMod 1052481702455251613611477) ^
        1052481702455251613611476 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 1052481702455251613611477 - 1 = 2^2 * 3 * 139 * 630984234085882262357 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 139 ∨ q = 630984234085882262357 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq prime139,
      Nat.prime_dvd_prime_iff_eq hq prime630984234085882262357,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl
  · have h :
        (2 : ZMod 1052481702455251613611477) ^
          526240851227625806805738 =
          1052481702455251613611476 := by
      reduce_mod_char
    change
      (2 : ZMod 1052481702455251613611477) ^
        526240851227625806805738 ≠ 1
    rw [h]
    decide
  · have h :
        (2 : ZMod 1052481702455251613611477) ^
          350827234151750537870492 =
          831996730912650179658610 := by
      reduce_mod_char
    change
      (2 : ZMod 1052481702455251613611477) ^
        350827234151750537870492 ≠ 1
    rw [h]
    decide
  · have h :
        (2 : ZMod 1052481702455251613611477) ^
          7571810809030587148284 =
          881302014638294965592996 := by
      reduce_mod_char
    change
      (2 : ZMod 1052481702455251613611477) ^
        7571810809030587148284 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 1052481702455251613611477) ^ 1668 = 245153012174536189912510 := by
      reduce_mod_char
    change (2 : ZMod 1052481702455251613611477) ^ 1668 ≠ 1
    rw [h]
    decide

private theorem prime87721 : Nat.Prime 87721 := by
  refine lucas_primality 87721 11 ?_ ?_
  · change
      (11 : ZMod 87721) ^
        87720 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 87721 - 1 = 2^3 * 3 * 5 * 17 * 43 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 17 ∨ q = 43 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_five,
      Nat.prime_dvd_prime_iff_eq hq prime17,
      Nat.prime_dvd_prime_iff_eq hq prime43,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl | rfl
  · have h : (11 : ZMod 87721) ^ 43860 = 87720 := by
      reduce_mod_char
    change (11 : ZMod 87721) ^ 43860 ≠ 1
    rw [h]
    decide
  · have h : (11 : ZMod 87721) ^ 29240 = 77120 := by
      reduce_mod_char
    change (11 : ZMod 87721) ^ 29240 ≠ 1
    rw [h]
    decide
  · have h : (11 : ZMod 87721) ^ 17544 = 5029 := by
      reduce_mod_char
    change (11 : ZMod 87721) ^ 17544 ≠ 1
    rw [h]
    decide
  · have h : (11 : ZMod 87721) ^ 5160 = 65247 := by
      reduce_mod_char
    change (11 : ZMod 87721) ^ 5160 ≠ 1
    rw [h]
    decide
  · have h : (11 : ZMod 87721) ^ 2040 = 84457 := by
      reduce_mod_char
    change (11 : ZMod 87721) ^ 2040 ≠ 1
    rw [h]
    decide

private theorem prime6121 : Nat.Prime 6121 := by
  refine lucas_primality 6121 7 ?_ ?_
  · change
      (7 : ZMod 6121) ^
        6120 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 6121 - 1 = 2^3 * 3^2 * 5 * 17 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 17 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0),
      hq.prime.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_five,
      Nat.prime_dvd_prime_iff_eq hq prime17,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl
  · have h : (7 : ZMod 6121) ^ 3060 = 6120 := by
      reduce_mod_char
    change (7 : ZMod 6121) ^ 3060 ≠ 1
    rw [h]
    decide
  · have h : (7 : ZMod 6121) ^ 2040 = 4968 := by
      reduce_mod_char
    change (7 : ZMod 6121) ^ 2040 ≠ 1
    rw [h]
    decide
  · have h : (7 : ZMod 6121) ^ 1224 = 2234 := by
      reduce_mod_char
    change (7 : ZMod 6121) ^ 1224 ≠ 1
    rw [h]
    decide
  · have h : (7 : ZMod 6121) ^ 360 = 110 := by
      reduce_mod_char
    change (7 : ZMod 6121) ^ 360 ≠ 1
    rw [h]
    decide

private theorem prime428471 : Nat.Prime 428471 := by
  refine lucas_primality 428471 7 ?_ ?_
  · change
      (7 : ZMod 428471) ^
        428470 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 428471 - 1 = 2 * 5 * 7 * 6121 := by
    norm_num
  have hq' : q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 6121 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_five,
      Nat.prime_dvd_prime_iff_eq hq prime7,
      Nat.prime_dvd_prime_iff_eq hq prime6121,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl
  · have h : (7 : ZMod 428471) ^ 214235 = 428470 := by
      reduce_mod_char
    change (7 : ZMod 428471) ^ 214235 ≠ 1
    rw [h]
    decide
  · have h : (7 : ZMod 428471) ^ 85694 = 349264 := by
      reduce_mod_char
    change (7 : ZMod 428471) ^ 85694 ≠ 1
    rw [h]
    decide
  · have h : (7 : ZMod 428471) ^ 61210 = 5843 := by
      reduce_mod_char
    change (7 : ZMod 428471) ^ 61210 ≠ 1
    rw [h]
    decide
  · have h : (7 : ZMod 428471) ^ 70 = 65557 := by
      reduce_mod_char
    change (7 : ZMod 428471) ^ 70 ≠ 1
    rw [h]
    decide

private theorem prime29947 : Nat.Prime 29947 := by
  refine lucas_primality 29947 3 ?_ ?_
  · change
      (3 : ZMod 29947) ^
        29946 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 29947 - 1 = 2 * 3 * 7 * 23 * 31 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 23 ∨ q = 31 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq prime7,
      Nat.prime_dvd_prime_iff_eq hq prime23,
      Nat.prime_dvd_prime_iff_eq hq prime31,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl | rfl
  · have h : (3 : ZMod 29947) ^ 14973 = 29946 := by
      reduce_mod_char
    change (3 : ZMod 29947) ^ 14973 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 29947) ^ 9982 = 4091 := by
      reduce_mod_char
    change (3 : ZMod 29947) ^ 9982 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 29947) ^ 4278 = 21872 := by
      reduce_mod_char
    change (3 : ZMod 29947) ^ 4278 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 29947) ^ 1302 = 29724 := by
      reduce_mod_char
    change (3 : ZMod 29947) ^ 1302 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 29947) ^ 966 = 13724 := by
      reduce_mod_char
    change (3 : ZMod 29947) ^ 966 ≠ 1
    rw [h]
    decide

private theorem prime129550723 : Nat.Prime 129550723 := by
  refine lucas_primality 129550723 2 ?_ ?_
  · change
      (2 : ZMod 129550723) ^
        129550722 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 129550723 - 1 = 2 * 3 * 7 * 103 * 29947 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 103 ∨ q = 29947 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq prime7,
      Nat.prime_dvd_prime_iff_eq hq prime103,
      Nat.prime_dvd_prime_iff_eq hq prime29947,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl | rfl
  · have h : (2 : ZMod 129550723) ^ 64775361 = 129550722 := by
      reduce_mod_char
    change (2 : ZMod 129550723) ^ 64775361 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 129550723) ^ 43183574 = 2780363 := by
      reduce_mod_char
    change (2 : ZMod 129550723) ^ 43183574 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 129550723) ^ 18507246 = 91571463 := by
      reduce_mod_char
    change (2 : ZMod 129550723) ^ 18507246 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 129550723) ^ 1257774 = 84207542 := by
      reduce_mod_char
    change (2 : ZMod 129550723) ^ 1257774 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 129550723) ^ 4326 = 115539795 := by
      reduce_mod_char
    change (2 : ZMod 129550723) ^ 4326 ≠ 1
    rw [h]
    decide

private theorem prime666104734014397 : Nat.Prime 666104734014397 := by
  refine lucas_primality 666104734014397 5 ?_ ?_
  · change
      (5 : ZMod 666104734014397) ^
        666104734014396 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 666104734014397 - 1 = 2^2 * 3 * 428471 * 129550723 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 428471 ∨ q = 129550723 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq prime428471,
      Nat.prime_dvd_prime_iff_eq hq prime129550723,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl
  · have h : (5 : ZMod 666104734014397) ^ 333052367007198 = 666104734014396 := by
      reduce_mod_char
    change (5 : ZMod 666104734014397) ^ 333052367007198 ≠ 1
    rw [h]
    decide
  · have h : (5 : ZMod 666104734014397) ^ 222034911338132 = 305162974131052 := by
      reduce_mod_char
    change (5 : ZMod 666104734014397) ^ 222034911338132 ≠ 1
    rw [h]
    decide
  · have h : (5 : ZMod 666104734014397) ^ 1554608676 = 595959927876128 := by
      reduce_mod_char
    change (5 : ZMod 666104734014397) ^ 1554608676 ≠ 1
    rw [h]
    decide
  · have h : (5 : ZMod 666104734014397) ^ 5141652 = 528622095123127 := by
      reduce_mod_char
    change (5 : ZMod 666104734014397) ^ 5141652 ≠ 1
    rw [h]
    decide

private theorem prime19983142020431911 : Nat.Prime 19983142020431911 := by
  refine lucas_primality 19983142020431911 3 ?_ ?_
  · change
      (3 : ZMod 19983142020431911) ^
        19983142020431910 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 19983142020431911 - 1 = 2 * 3 * 5 * 666104734014397 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 666104734014397 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_five,
      Nat.prime_dvd_prime_iff_eq hq prime666104734014397,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl
  · have h : (3 : ZMod 19983142020431911) ^ 9991571010215955 = 19983142020431910 := by
      reduce_mod_char
    change (3 : ZMod 19983142020431911) ^ 9991571010215955 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 19983142020431911) ^ 6661047340143970 = 6054335093044597 := by
      reduce_mod_char
    change (3 : ZMod 19983142020431911) ^ 6661047340143970 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 19983142020431911) ^ 3996628404086382 = 14635828998728351 := by
      reduce_mod_char
    change (3 : ZMod 19983142020431911) ^ 3996628404086382 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 19983142020431911) ^ 30 = 205891132094649 := by
      reduce_mod_char
    change (3 : ZMod 19983142020431911) ^ 30 ≠ 1
    rw [h]
    decide

private theorem prime49598158494712003103 : Nat.Prime 49598158494712003103 := by
  refine lucas_primality 49598158494712003103 5 ?_ ?_
  · change
      (5 : ZMod 49598158494712003103) ^
        49598158494712003102 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 49598158494712003103 - 1 = 2 * 17 * 73 * 19983142020431911 := by
    norm_num
  have hq' : q = 2 ∨ q = 17 ∨ q = 73 ∨ q = 19983142020431911 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq prime17,
      Nat.prime_dvd_prime_iff_eq hq prime73,
      Nat.prime_dvd_prime_iff_eq hq prime19983142020431911,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl
  · have h : (5 : ZMod 49598158494712003103) ^ 24799079247356001551 = 49598158494712003102 := by
      reduce_mod_char
    change (5 : ZMod 49598158494712003103) ^ 24799079247356001551 ≠ 1
    rw [h]
    decide
  · have h : (5 : ZMod 49598158494712003103) ^ 2917538734983059006 = 36235016981764040289 := by
      reduce_mod_char
    change (5 : ZMod 49598158494712003103) ^ 2917538734983059006 ≠ 1
    rw [h]
    decide
  · have h : (5 : ZMod 49598158494712003103) ^ 679426828694684974 = 11875647271754641326 := by
      reduce_mod_char
    change (5 : ZMod 49598158494712003103) ^ 679426828694684974 ≠ 1
    rw [h]
    decide
  · have h : (5 : ZMod 49598158494712003103) ^ 2482 = 11436312174062303779 := by
      reduce_mod_char
    change (5 : ZMod 49598158494712003103) ^ 2482 ≠ 1
    rw [h]
    decide

private theorem prime974579213734477483820410913 : Nat.Prime 974579213734477483820410913 := by
  refine lucas_primality 974579213734477483820410913 5 ?_ ?_
  · change
      (5 : ZMod 974579213734477483820410913) ^
        974579213734477483820410912 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 974579213734477483820410913 - 1 = 2^5 * 7 * 87721 * 49598158494712003103 := by
    norm_num
  have hq' : q = 2 ∨ q = 7 ∨ q = 87721 ∨ q = 49598158494712003103 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (5 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq prime7,
      Nat.prime_dvd_prime_iff_eq hq prime87721,
      Nat.prime_dvd_prime_iff_eq hq prime49598158494712003103,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl
  · have h :
        (5 : ZMod 974579213734477483820410913) ^
          487289606867238741910205456 =
          974579213734477483820410912 := by
      reduce_mod_char
    change
      (5 : ZMod 974579213734477483820410913) ^
        487289606867238741910205456 ≠ 1
    rw [h]
    decide
  · have h :
        (5 : ZMod 974579213734477483820410913) ^
          139225601962068211974344416 =
          578361147297447205038188923 := by
      reduce_mod_char
    change
      (5 : ZMod 974579213734477483820410913) ^
        139225601962068211974344416 ≠ 1
    rw [h]
    decide
  · have h :
        (5 : ZMod 974579213734477483820410913) ^
          11109987502815488695072 =
          435990701169141197708184988 := by
      reduce_mod_char
    change
      (5 : ZMod 974579213734477483820410913) ^
        11109987502815488695072 ≠ 1
    rw [h]
    decide
  · have h : (5 : ZMod 974579213734477483820410913) ^ 19649504 = 436453623368413482151552570 := by
      reduce_mod_char
    change (5 : ZMod 974579213734477483820410913) ^ 19649504 ≠ 1
    rw [h]
    decide

private theorem prime4409 : Nat.Prime 4409 := by
  refine lucas_primality 4409 3 ?_ ?_
  · change
      (3 : ZMod 4409) ^
        4408 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 4409 - 1 = 2^3 * 19 * 29 := by
    norm_num
  have hq' : q = 2 ∨ q = 19 ∨ q = 29 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq prime19,
      Nat.prime_dvd_prime_iff_eq hq prime29,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl
  · have h : (3 : ZMod 4409) ^ 2204 = 4408 := by
      reduce_mod_char
    change (3 : ZMod 4409) ^ 2204 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 4409) ^ 232 = 209 := by
      reduce_mod_char
    change (3 : ZMod 4409) ^ 232 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 4409) ^ 152 = 3965 := by
      reduce_mod_char
    change (3 : ZMod 4409) ^ 152 ≠ 1
    rw [h]
    decide

private theorem prime7177 : Nat.Prime 7177 := by
  refine lucas_primality 7177 10 ?_ ?_
  · change
      (10 : ZMod 7177) ^
        7176 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 7177 - 1 = 2^3 * 3 * 13 * 23 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 23 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq prime13,
      Nat.prime_dvd_prime_iff_eq hq prime23,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl
  · have h : (10 : ZMod 7177) ^ 3588 = 7176 := by
      reduce_mod_char
    change (10 : ZMod 7177) ^ 3588 ≠ 1
    rw [h]
    decide
  · have h : (10 : ZMod 7177) ^ 2392 = 5138 := by
      reduce_mod_char
    change (10 : ZMod 7177) ^ 2392 ≠ 1
    rw [h]
    decide
  · have h : (10 : ZMod 7177) ^ 552 = 3569 := by
      reduce_mod_char
    change (10 : ZMod 7177) ^ 552 ≠ 1
    rw [h]
    decide
  · have h : (10 : ZMod 7177) ^ 312 = 3822 := by
      reduce_mod_char
    change (10 : ZMod 7177) ^ 312 ≠ 1
    rw [h]
    decide

private theorem prime25219979 : Nat.Prime 25219979 := by
  refine lucas_primality 25219979 2 ?_ ?_
  · change
      (2 : ZMod 25219979) ^
        25219978 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 25219979 - 1 = 2 * 7 * 251 * 7177 := by
    norm_num
  have hq' : q = 2 ∨ q = 7 ∨ q = 251 ∨ q = 7177 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq prime7,
      Nat.prime_dvd_prime_iff_eq hq prime251,
      Nat.prime_dvd_prime_iff_eq hq prime7177,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl
  · have h : (2 : ZMod 25219979) ^ 12609989 = 25219978 := by
      reduce_mod_char
    change (2 : ZMod 25219979) ^ 12609989 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 25219979) ^ 3602854 = 10695404 := by
      reduce_mod_char
    change (2 : ZMod 25219979) ^ 3602854 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 25219979) ^ 100478 = 14188065 := by
      reduce_mod_char
    change (2 : ZMod 25219979) ^ 100478 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 25219979) ^ 3514 = 8226051 := by
      reduce_mod_char
    change (2 : ZMod 25219979) ^ 3514 ≠ 1
    rw [h]
    decide

private theorem prime667169324467 : Nat.Prime 667169324467 := by
  refine lucas_primality 667169324467 3 ?_ ?_
  · change
      (3 : ZMod 667169324467) ^
        667169324466 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 667169324467 - 1 = 2 * 3 * 4409 * 25219979 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 4409 ∨ q = 25219979 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq prime4409,
      Nat.prime_dvd_prime_iff_eq hq prime25219979,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl
  · have h : (3 : ZMod 667169324467) ^ 333584662233 = 667169324466 := by
      reduce_mod_char
    change (3 : ZMod 667169324467) ^ 333584662233 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 667169324467) ^ 222389774822 = 170881330226 := by
      reduce_mod_char
    change (3 : ZMod 667169324467) ^ 222389774822 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 667169324467) ^ 151319874 = 461852834802 := by
      reduce_mod_char
    change (3 : ZMod 667169324467) ^ 151319874 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 667169324467) ^ 26454 = 196570983909 := by
      reduce_mod_char
    change (3 : ZMod 667169324467) ^ 26454 ≠ 1
    rw [h]
    decide

private theorem prime1526053 : Nat.Prime 1526053 := by
  refine lucas_primality 1526053 2 ?_ ?_
  · change
      (2 : ZMod 1526053) ^
        1526052 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 1526053 - 1 = 2^2 * 3 * 11^2 * 1051 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 1051 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq prime11,
      Nat.prime_dvd_prime_iff_eq hq prime1051,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl
  · have h : (2 : ZMod 1526053) ^ 763026 = 1526052 := by
      reduce_mod_char
    change (2 : ZMod 1526053) ^ 763026 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 1526053) ^ 508684 = 1431028 := by
      reduce_mod_char
    change (2 : ZMod 1526053) ^ 508684 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 1526053) ^ 138732 = 1258977 := by
      reduce_mod_char
    change (2 : ZMod 1526053) ^ 138732 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 1526053) ^ 1452 = 932050 := by
      reduce_mod_char
    change (2 : ZMod 1526053) ^ 1452 ≠ 1
    rw [h]
    decide

private theorem prime5942450383 : Nat.Prime 5942450383 := by
  refine lucas_primality 5942450383 3 ?_ ?_
  · change
      (3 : ZMod 5942450383) ^
        5942450382 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 5942450383 - 1 = 2 * 3 * 11 * 59 * 1526053 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 59 ∨ q = 1526053 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq prime11,
      Nat.prime_dvd_prime_iff_eq hq prime59,
      Nat.prime_dvd_prime_iff_eq hq prime1526053,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl | rfl
  · have h : (3 : ZMod 5942450383) ^ 2971225191 = 5942450382 := by
      reduce_mod_char
    change (3 : ZMod 5942450383) ^ 2971225191 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 5942450383) ^ 1980816794 = 3015052231 := by
      reduce_mod_char
    change (3 : ZMod 5942450383) ^ 1980816794 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 5942450383) ^ 540222762 = 1384698521 := by
      reduce_mod_char
    change (3 : ZMod 5942450383) ^ 540222762 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 5942450383) ^ 100719498 = 4509471413 := by
      reduce_mod_char
    change (3 : ZMod 5942450383) ^ 100719498 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 5942450383) ^ 3894 = 772338169 := by
      reduce_mod_char
    change (3 : ZMod 5942450383) ^ 3894 ≠ 1
    rw [h]
    decide

private theorem prime28309833624613 : Nat.Prime 28309833624613 := by
  refine lucas_primality 28309833624613 2 ?_ ?_
  · change
      (2 : ZMod 28309833624613) ^
        28309833624612 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 28309833624613 - 1 = 2^2 * 3 * 397 * 5942450383 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 397 ∨ q = 5942450383 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq prime397,
      Nat.prime_dvd_prime_iff_eq hq prime5942450383,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl
  · have h : (2 : ZMod 28309833624613) ^ 14154916812306 = 28309833624612 := by
      reduce_mod_char
    change (2 : ZMod 28309833624613) ^ 14154916812306 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 28309833624613) ^ 9436611208204 = 24811351363707 := by
      reduce_mod_char
    change (2 : ZMod 28309833624613) ^ 9436611208204 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 28309833624613) ^ 71309404596 = 27596489076389 := by
      reduce_mod_char
    change (2 : ZMod 28309833624613) ^ 71309404596 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 28309833624613) ^ 4764 = 2925974811959 := by
      reduce_mod_char
    change (2 : ZMod 28309833624613) ^ 4764 ≠ 1
    rw [h]
    decide

private theorem prime3803 : Nat.Prime 3803 := by
  refine lucas_primality 3803 2 ?_ ?_
  · change
      (2 : ZMod 3803) ^
        3802 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 3803 - 1 = 2 * 1901 := by
    norm_num
  have hq' : q = 2 ∨ q = 1901 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq prime1901,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl
  · have h : (2 : ZMod 3803) ^ 1901 = 3802 := by
      reduce_mod_char
    change (2 : ZMod 3803) ^ 1901 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 3803) ^ 2 = 4 := by
      reduce_mod_char
    change (2 : ZMod 3803) ^ 2 ≠ 1
    rw [h]
    decide

private theorem prime7607 : Nat.Prime 7607 := by
  refine lucas_primality 7607 5 ?_ ?_
  · change
      (5 : ZMod 7607) ^
        7606 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 7607 - 1 = 2 * 3803 := by
    norm_num
  have hq' : q = 2 ∨ q = 3803 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq prime3803,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl
  · have h : (5 : ZMod 7607) ^ 3803 = 7606 := by
      reduce_mod_char
    change (5 : ZMod 7607) ^ 3803 ≠ 1
    rw [h]
    decide
  · have h : (5 : ZMod 7607) ^ 2 = 25 := by
      reduce_mod_char
    change (5 : ZMod 7607) ^ 2 ≠ 1
    rw [h]
    decide

private theorem prime6101 : Nat.Prime 6101 := by
  refine lucas_primality 6101 2 ?_ ?_
  · change
      (2 : ZMod 6101) ^
        6100 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 6101 - 1 = 2^2 * 5^2 * 61 := by
    norm_num
  have hq' : q = 2 ∨ q = 5 ∨ q = 61 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_five,
      Nat.prime_dvd_prime_iff_eq hq prime61,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl
  · have h : (2 : ZMod 6101) ^ 3050 = 6100 := by
      reduce_mod_char
    change (2 : ZMod 6101) ^ 3050 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 6101) ^ 1220 = 1774 := by
      reduce_mod_char
    change (2 : ZMod 6101) ^ 1220 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 6101) ^ 100 = 2058 := by
      reduce_mod_char
    change (2 : ZMod 6101) ^ 100 ≠ 1
    rw [h]
    decide

private theorem prime12203 : Nat.Prime 12203 := by
  refine lucas_primality 12203 2 ?_ ?_
  · change
      (2 : ZMod 12203) ^
        12202 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 12203 - 1 = 2 * 6101 := by
    norm_num
  have hq' : q = 2 ∨ q = 6101 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq prime6101,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl
  · have h : (2 : ZMod 12203) ^ 6101 = 12202 := by
      reduce_mod_char
    change (2 : ZMod 12203) ^ 6101 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 12203) ^ 2 = 4 := by
      reduce_mod_char
    change (2 : ZMod 12203) ^ 2 ≠ 1
    rw [h]
    decide

private theorem prime24407 : Nat.Prime 24407 := by
  refine lucas_primality 24407 5 ?_ ?_
  · change
      (5 : ZMod 24407) ^
        24406 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 24407 - 1 = 2 * 12203 := by
    norm_num
  have hq' : q = 2 ∨ q = 12203 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq prime12203,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl
  · have h : (5 : ZMod 24407) ^ 12203 = 24406 := by
      reduce_mod_char
    change (5 : ZMod 24407) ^ 12203 ≠ 1
    rw [h]
    decide
  · have h : (5 : ZMod 24407) ^ 2 = 25 := by
      reduce_mod_char
    change (5 : ZMod 24407) ^ 2 ≠ 1
    rw [h]
    decide

private theorem prime5153 : Nat.Prime 5153 := by
  refine lucas_primality 5153 5 ?_ ?_
  · change
      (5 : ZMod 5153) ^
        5152 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 5153 - 1 = 2^5 * 7 * 23 := by
    norm_num
  have hq' : q = 2 ∨ q = 7 ∨ q = 23 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (5 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq prime7,
      Nat.prime_dvd_prime_iff_eq hq prime23,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl
  · have h : (5 : ZMod 5153) ^ 2576 = 5152 := by
      reduce_mod_char
    change (5 : ZMod 5153) ^ 2576 ≠ 1
    rw [h]
    decide
  · have h : (5 : ZMod 5153) ^ 736 = 3632 := by
      reduce_mod_char
    change (5 : ZMod 5153) ^ 736 ≠ 1
    rw [h]
    decide
  · have h : (5 : ZMod 5153) ^ 224 = 3290 := by
      reduce_mod_char
    change (5 : ZMod 5153) ^ 224 ≠ 1
    rw [h]
    decide

private theorem prime4328521 : Nat.Prime 4328521 := by
  refine lucas_primality 4328521 11 ?_ ?_
  · change
      (11 : ZMod 4328521) ^
        4328520 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 4328521 - 1 = 2^3 * 3 * 5 * 7 * 5153 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 5153 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_five,
      Nat.prime_dvd_prime_iff_eq hq prime7,
      Nat.prime_dvd_prime_iff_eq hq prime5153,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl | rfl
  · have h : (11 : ZMod 4328521) ^ 2164260 = 4328520 := by
      reduce_mod_char
    change (11 : ZMod 4328521) ^ 2164260 ≠ 1
    rw [h]
    decide
  · have h : (11 : ZMod 4328521) ^ 1442840 = 2331165 := by
      reduce_mod_char
    change (11 : ZMod 4328521) ^ 1442840 ≠ 1
    rw [h]
    decide
  · have h : (11 : ZMod 4328521) ^ 865704 = 3639769 := by
      reduce_mod_char
    change (11 : ZMod 4328521) ^ 865704 ≠ 1
    rw [h]
    decide
  · have h : (11 : ZMod 4328521) ^ 618360 = 1378609 := by
      reduce_mod_char
    change (11 : ZMod 4328521) ^ 618360 ≠ 1
    rw [h]
    decide
  · have h : (11 : ZMod 4328521) ^ 840 = 2747261 := by
      reduce_mod_char
    change (11 : ZMod 4328521) ^ 840 ≠ 1
    rw [h]
    decide

private theorem prime660965156701 : Nat.Prime 660965156701 := by
  refine lucas_primality 660965156701 2 ?_ ?_
  · change
      (2 : ZMod 660965156701) ^
        660965156700 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 660965156701 - 1 = 2^2 * 3 * 5^2 * 509 * 4328521 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 509 ∨ q = 4328521 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_five,
      Nat.prime_dvd_prime_iff_eq hq prime509,
      Nat.prime_dvd_prime_iff_eq hq prime4328521,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl | rfl
  · have h : (2 : ZMod 660965156701) ^ 330482578350 = 660965156700 := by
      reduce_mod_char
    change (2 : ZMod 660965156701) ^ 330482578350 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 660965156701) ^ 220321718900 = 200195733729 := by
      reduce_mod_char
    change (2 : ZMod 660965156701) ^ 220321718900 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 660965156701) ^ 132193031340 = 493305672265 := by
      reduce_mod_char
    change (2 : ZMod 660965156701) ^ 132193031340 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 660965156701) ^ 1298556300 = 423569061015 := by
      reduce_mod_char
    change (2 : ZMod 660965156701) ^ 1298556300 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 660965156701) ^ 152700 = 179919304762 := by
      reduce_mod_char
    change (2 : ZMod 660965156701) ^ 152700 ≠ 1
    rw [h]
    decide

private theorem prime11989319683566676111 : Nat.Prime 11989319683566676111 := by
  refine lucas_primality 11989319683566676111 6 ?_ ?_
  · change
      (6 : ZMod 11989319683566676111) ^
        11989319683566676110 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 11989319683566676111 - 1 = 2 * 3 * 5 * 11^2 * 19 * 263 * 660965156701 := by
    norm_num
  have hq' : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 19 ∨ q = 263 ∨ q = 660965156701 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_five,
      Nat.prime_dvd_prime_iff_eq hq prime11,
      Nat.prime_dvd_prime_iff_eq hq prime19,
      Nat.prime_dvd_prime_iff_eq hq prime263,
      Nat.prime_dvd_prime_iff_eq hq prime660965156701,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : (6 : ZMod 11989319683566676111) ^ 5994659841783338055 = 11989319683566676110 := by
      reduce_mod_char
    change (6 : ZMod 11989319683566676111) ^ 5994659841783338055 ≠ 1
    rw [h]
    decide
  · have h : (6 : ZMod 11989319683566676111) ^ 3996439894522225370 = 612300470987101302 := by
      reduce_mod_char
    change (6 : ZMod 11989319683566676111) ^ 3996439894522225370 ≠ 1
    rw [h]
    decide
  · have h : (6 : ZMod 11989319683566676111) ^ 2397863936713335222 = 9944060498049710249 := by
      reduce_mod_char
    change (6 : ZMod 11989319683566676111) ^ 2397863936713335222 ≠ 1
    rw [h]
    decide
  · have h : (6 : ZMod 11989319683566676111) ^ 1089938153051516010 = 11670056732494261482 := by
      reduce_mod_char
    change (6 : ZMod 11989319683566676111) ^ 1089938153051516010 ≠ 1
    rw [h]
    decide
  · have h : (6 : ZMod 11989319683566676111) ^ 631016825450877690 = 9679943742800305672 := by
      reduce_mod_char
    change (6 : ZMod 11989319683566676111) ^ 631016825450877690 ≠ 1
    rw [h]
    decide
  · have h : (6 : ZMod 11989319683566676111) ^ 45586766857667970 = 11021308252864087917 := by
      reduce_mod_char
    change (6 : ZMod 11989319683566676111) ^ 45586766857667970 ≠ 1
    rw [h]
    decide
  · have h : (6 : ZMod 11989319683566676111) ^ 18139110 = 3460981807182390943 := by
      reduce_mod_char
    change (6 : ZMod 11989319683566676111) ^ 18139110 ≠ 1
    rw [h]
    decide

private theorem prime3588288847176697211362611503669 :
    Nat.Prime 3588288847176697211362611503669 := by
  refine lucas_primality 3588288847176697211362611503669 2 ?_ ?_
  · change
      (2 : ZMod 3588288847176697211362611503669) ^
        3588288847176697211362611503668 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 3588288847176697211362611503669 - 1 =
      2^2 * 13 * 31 * 7607 * 24407 *
      11989319683566676111 := by
    norm_num
  have hq' : q = 2 ∨ q = 13 ∨ q = 31 ∨ q = 7607 ∨ q = 24407 ∨ q = 11989319683566676111 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq prime13,
      Nat.prime_dvd_prime_iff_eq hq prime31,
      Nat.prime_dvd_prime_iff_eq hq prime7607,
      Nat.prime_dvd_prime_iff_eq hq prime24407,
      Nat.prime_dvd_prime_iff_eq hq prime11989319683566676111,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
  · have h :
        (2 : ZMod 3588288847176697211362611503669) ^
          1794144423588348605681305751834 =
          3588288847176697211362611503668 := by
      reduce_mod_char
    change
      (2 : ZMod 3588288847176697211362611503669) ^
        1794144423588348605681305751834 ≠ 1
    rw [h]
    decide
  · have h :
        (2 : ZMod 3588288847176697211362611503669) ^
          276022219013592093181739346436 =
          507621470594565940514146999009 := by
      reduce_mod_char
    change
      (2 : ZMod 3588288847176697211362611503669) ^
        276022219013592093181739346436 ≠ 1
    rw [h]
    decide
  · have h :
        (2 : ZMod 3588288847176697211362611503669) ^
          115751253134732168108471338828 =
          1193110153969870998225649388075 := by
      reduce_mod_char
    change
      (2 : ZMod 3588288847176697211362611503669) ^
        115751253134732168108471338828 ≠ 1
    rw [h]
    decide
  · have h :
        (2 : ZMod 3588288847176697211362611503669) ^
          471708800733100724511977324 =
          230657731088781118140569295164 := by
      reduce_mod_char
    change
      (2 : ZMod 3588288847176697211362611503669) ^
        471708800733100724511977324 ≠ 1
    rw [h]
    decide
  · have h :
        (2 : ZMod 3588288847176697211362611503669) ^
          147018840790621428744319724 =
          2563630303493419867266487543227 := by
      reduce_mod_char
    change
      (2 : ZMod 3588288847176697211362611503669) ^
        147018840790621428744319724 ≠ 1
    rw [h]
    decide
  · have h :
        (2 : ZMod 3588288847176697211362611503669) ^
          299290446988 =
          2444675291993809606731851546396 := by
      reduce_mod_char
    change
      (2 : ZMod 3588288847176697211362611503669) ^
        299290446988 ≠ 1
    rw [h]
    decide

private theorem prime7176577694353394422725223007339 :
    Nat.Prime 7176577694353394422725223007339 := by
  refine lucas_primality 7176577694353394422725223007339 2 ?_ ?_
  · change
      (2 : ZMod 7176577694353394422725223007339) ^
        7176577694353394422725223007338 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 7176577694353394422725223007339 - 1 = 2 * 3588288847176697211362611503669 := by
    norm_num
  have hq' : q = 2 ∨ q = 3588288847176697211362611503669 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq prime3588288847176697211362611503669,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl
  · have h :
        (2 : ZMod 7176577694353394422725223007339) ^
          3588288847176697211362611503669 =
          7176577694353394422725223007338 := by
      reduce_mod_char
    change
      (2 : ZMod 7176577694353394422725223007339) ^
        3588288847176697211362611503669 ≠ 1
    rw [h]
    decide
  · have h : (2 : ZMod 7176577694353394422725223007339) ^ 2 = 4 := by
      reduce_mod_char
    change (2 : ZMod 7176577694353394422725223007339) ^ 2 ≠ 1
    rw [h]
    decide

private theorem prime57412621554827155381801784058713 :
    Nat.Prime 57412621554827155381801784058713 := by
  refine lucas_primality 57412621554827155381801784058713 3 ?_ ?_
  · change
      (3 : ZMod 57412621554827155381801784058713) ^
        57412621554827155381801784058712 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 57412621554827155381801784058713 - 1 =
      2^3 *
      7176577694353394422725223007339 := by
    norm_num
  have hq' : q = 2 ∨ q = 7176577694353394422725223007339 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq prime7176577694353394422725223007339,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl
  · have h :
        (3 : ZMod 57412621554827155381801784058713) ^
          28706310777413577690900892029356 =
          57412621554827155381801784058712 := by
      reduce_mod_char
    change
      (3 : ZMod 57412621554827155381801784058713) ^
        28706310777413577690900892029356 ≠ 1
    rw [h]
    decide
  · have h : (3 : ZMod 57412621554827155381801784058713) ^ 8 = 6561 := by
      reduce_mod_char
    change (3 : ZMod 57412621554827155381801784058713) ^ 8 ≠ 1
    rw [h]
    decide

private theorem prime1804405269603986602622398646655737460593738693782976660467073 :
    Nat.Prime 1804405269603986602622398646655737460593738693782976660467073 := by
  refine lucas_primality 1804405269603986602622398646655737460593738693782976660467073 3 ?_ ?_
  · change
      (3 : ZMod 1804405269603986602622398646655737460593738693782976660467073) ^
        1804405269603986602622398646655737460593738693782976660467072 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 1804405269603986602622398646655737460593738693782976660467073 - 1 =
      2^7 * 13 * 667169324467 * 28309833624613 *
      57412621554827155381801784058713 := by
    norm_num
  have hq' :
      q = 2 ∨ q = 13 ∨
      q = 667169324467 ∨ q = 28309833624613 ∨ q = 57412621554827155381801784058713 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      hq.prime.dvd_pow_iff_dvd (by decide : (7 : ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq prime13,
      Nat.prime_dvd_prime_iff_eq hq prime667169324467,
      Nat.prime_dvd_prime_iff_eq hq prime28309833624613,
      Nat.prime_dvd_prime_iff_eq hq prime57412621554827155381801784058713,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl | rfl
  · have h :
        (3 : ZMod 1804405269603986602622398646655737460593738693782976660467073) ^
          902202634801993301311199323327868730296869346891488330233536 =
          1804405269603986602622398646655737460593738693782976660467072 := by
      reduce_mod_char
    change
      (3 : ZMod 1804405269603986602622398646655737460593738693782976660467073) ^
        902202634801993301311199323327868730296869346891488330233536 ≠ 1
    rw [h]
    decide
  · have h :
        (3 : ZMod 1804405269603986602622398646655737460593738693782976660467073) ^
          138800405354152815586338357435056727737979899521767435420544 =
          1536717139453132058007253440713199743638507106769045227883462 := by
      reduce_mod_char
    change
      (3 : ZMod 1804405269603986602622398646655737460593738693782976660467073) ^
        138800405354152815586338357435056727737979899521767435420544 ≠ 1
    rw [h]
    decide
  · have h :
        (3 : ZMod 1804405269603986602622398646655737460593738693782976660467073) ^
          2704568695578924761515325280495181392066654706816 =
          522784765320362059054933830014858023916750322141566594041495 := by
      reduce_mod_char
    change
      (3 : ZMod 1804405269603986602622398646655737460593738693782976660467073) ^
        2704568695578924761515325280495181392066654706816 ≠ 1
    rw [h]
    decide
  · have h :
        (3 : ZMod 1804405269603986602622398646655737460593738693782976660467073) ^
          63737756057852957947815835720282944227917135744 =
          1424814520778865220186834661435205571939358930153385049306731 := by
      reduce_mod_char
    change
      (3 : ZMod 1804405269603986602622398646655737460593738693782976660467073) ^
        63737756057852957947815835720282944227917135744 ≠ 1
    rw [h]
    decide
  · have h :
        (3 : ZMod 1804405269603986602622398646655737460593738693782976660467073) ^
          31428721084976745544445634944 =
          719131763937878403502514635120292511055642173939490240907224 := by
      reduce_mod_char
    change
      (3 : ZMod 1804405269603986602622398646655737460593738693782976660467073) ^
        31428721084976745544445634944 ≠ 1
    rw [h]
    decide

theorem p4_prime : p4.Prime := by
  change Nat.Prime 4069615096575732093001041464327504749759444605372667911373481806661229002829343503657752467120870982521448565350064146270342707
  refine lucas_primality 4069615096575732093001041464327504749759444605372667911373481806661229002829343503657752467120870982521448565350064146270342707 2 ?_ ?_
  · change
      (2 : ZMod 4069615096575732093001041464327504749759444605372667911373481806661229002829343503657752467120870982521448565350064146270342707) ^
        4069615096575732093001041464327504749759444605372667911373481806661229002829343503657752467120870982521448565350064146270342706 = 1
    reduce_mod_char
  intro q hq hdiv
  have factors : 4069615096575732093001041464327504749759444605372667911373481806661229002829343503657752467120870982521448565350064146270342707 - 1 =
      2 * 3 * 13 * 79 * 461 * 774042721 * 1052481702455251613611477 * 974579213734477483820410913 *
      1804405269603986602622398646655737460593738693782976660467073 := by
    norm_num
  have hq' :
      q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 79 ∨
      q = 461 ∨ q = 774042721 ∨ q = 1052481702455251613611477 ∨ q = 974579213734477483820410913 ∨ q = 1804405269603986602622398646655737460593738693782976660467073 := by
    rw [factors] at hdiv
    simpa only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq prime13,
      Nat.prime_dvd_prime_iff_eq hq prime79,
      Nat.prime_dvd_prime_iff_eq hq prime461,
      Nat.prime_dvd_prime_iff_eq hq prime774042721,
      Nat.prime_dvd_prime_iff_eq hq prime1052481702455251613611477,
      Nat.prime_dvd_prime_iff_eq hq prime974579213734477483820410913,
      Nat.prime_dvd_prime_iff_eq hq prime1804405269603986602622398646655737460593738693782976660467073,
      or_assoc] using hdiv
  rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h :
        (2 : ZMod 4069615096575732093001041464327504749759444605372667911373481806661229002829343503657752467120870982521448565350064146270342707) ^
          2034807548287866046500520732163752374879722302686333955686740903330614501414671751828876233560435491260724282675032073135171353 =
          4069615096575732093001041464327504749759444605372667911373481806661229002829343503657752467120870982521448565350064146270342706 := by
      reduce_mod_char
    change
      (2 : ZMod 4069615096575732093001041464327504749759444605372667911373481806661229002829343503657752467120870982521448565350064146270342707) ^
        2034807548287866046500520732163752374879722302686333955686740903330614501414671751828876233560435491260724282675032073135171353 ≠ 1
    rw [h]
    decide
  · have h :
        (2 : ZMod 4069615096575732093001041464327504749759444605372667911373481806661229002829343503657752467120870982521448565350064146270342707) ^
          1356538365525244031000347154775834916586481535124222637124493935553743000943114501219250822373623660840482855116688048756780902 =
          2819407670879406642636123418144771633290632807858549995390586716294201527629439319263537294143806399069850023255576175562440322 := by
      reduce_mod_char
    change
      (2 : ZMod 4069615096575732093001041464327504749759444605372667911373481806661229002829343503657752467120870982521448565350064146270342707) ^
        1356538365525244031000347154775834916586481535124222637124493935553743000943114501219250822373623660840482855116688048756780902 ≠ 1
    rw [h]
    decide
  · have h :
        (2 : ZMod 4069615096575732093001041464327504749759444605372667911373481806661229002829343503657752467120870982521448565350064146270342707) ^
          313047315121210161000080112640577288443034200413282147028729369743171461756103346435211728240066998655496043488466472790026362 =
          962111503868722652543999904202955720867199486868982164323600191901711480148805321853144597344728704465705500978958812882720704 := by
      reduce_mod_char
    change
      (2 : ZMod 4069615096575732093001041464327504749759444605372667911373481806661229002829343503657752467120870982521448565350064146270342707) ^
        313047315121210161000080112640577288443034200413282147028729369743171461756103346435211728240066998655496043488466472790026362 ≠ 1
    rw [h]
    decide
  · have h :
        (2 : ZMod 4069615096575732093001041464327504749759444605372667911373481806661229002829343503657752467120870982521448565350064146270342707) ^
          51514115146528254341785334991487401895689172219907188751563060843813025352270170932376613507859126361030994498102077800890414 =
          1451206649481798677293514426286396035752295384921236688276356239721948604347882839698474014098909482835473832048630184203240579 := by
      reduce_mod_char
    change
      (2 : ZMod 4069615096575732093001041464327504749759444605372667911373481806661229002829343503657752467120870982521448565350064146270342707) ^
        51514115146528254341785334991487401895689172219907188751563060843813025352270170932376613507859126361030994498102077800890414 ≠ 1
    rw [h]
    decide
  · have h :
        (2 : ZMod 4069615096575732093001041464327504749759444605372667911373481806661229002829343503657752467120870982521448565350064146270342707) ^
          8827798474133909095446944608085693600345866822934203712306901966727177880323955539387749386379329680089910120065215067831546 =
          3954547502570292687970805481872628805556895983557398274939255700336225204000722843213144430507192014373715692487577290009470562 := by
      reduce_mod_char
    change
      (2 : ZMod 4069615096575732093001041464327504749759444605372667911373481806661229002829343503657752467120870982521448565350064146270342707) ^
        8827798474133909095446944608085693600345866822934203712306901966727177880323955539387749386379329680089910120065215067831546 ≠ 1
    rw [h]
    decide
  · have h :
        (2 : ZMod 4069615096575732093001041464327504749759444605372667911373481806661229002829343503657752467120870982521448565350064146270342707) ^
          5257610447286580830725286885460556833735078306320857335952496873439662515512943508007941679385511568581042912940284786 =
          1669925046015398970522916333325967542516017078966423230540339187785846633338466842958904454003333425359102767546208044457257692 := by
      reduce_mod_char
    change
      (2 : ZMod 4069615096575732093001041464327504749759444605372667911373481806661229002829343503657752467120870982521448565350064146270342707) ^
        5257610447286580830725286885460556833735078306320857335952496873439662515512943508007941679385511568581042912940284786 ≠ 1
    rw [h]
    decide
  · have h :
        (2 : ZMod 4069615096575732093001041464327504749759444605372667911373481806661229002829343503657752467120870982521448565350064146270342707) ^
          3866684890656101456101831375365589371355619097929877196476790009721598860985482307682547026595821417578 =
          1205291040852485250696811765836938891679809020565845054858163909263098562515126251053235853122831211650795951534526267249130609 := by
      reduce_mod_char
    change
      (2 : ZMod 4069615096575732093001041464327504749759444605372667911373481806661229002829343503657752467120870982521448565350064146270342707) ^
        3866684890656101456101831375365589371355619097929877196476790009721598860985482307682547026595821417578 ≠ 1
    rw [h]
    decide
  · have h :
        (2 : ZMod 4069615096575732093001041464327504749759444605372667911373481806661229002829343503657752467120870982521448565350064146270342707) ^
          4175766360726519747094906380537699751076892160520076610900788970454706948399223601154115406632779762 =
          4001086278220101955259292160454879711246812433439557295378967553181489529298980616143118637377402227903804963752983996057186837 := by
      reduce_mod_char
    change
      (2 : ZMod 4069615096575732093001041464327504749759444605372667911373481806661229002829343503657752467120870982521448565350064146270342707) ^
        4175766360726519747094906380537699751076892160520076610900788970454706948399223601154115406632779762 ≠ 1
    rw [h]
    decide
  · have h :
        (2 : ZMod 4069615096575732093001041464327504749759444605372667911373481806661229002829343503657752467120870982521448565350064146270342707) ^
          2255377528058811206119292542712268595273636690606836716415408892722 =
          2654587802611282367922516124883853974867331117293148060005470721814933547318332872688053661919892737893316584691279291659191283 := by
      reduce_mod_char
    change
      (2 : ZMod 4069615096575732093001041464327504749759444605372667911373481806661229002829343503657752467120870982521448565350064146270342707) ^
        2255377528058811206119292542712268595273636690606836716415408892722 ≠ 1
    rw [h]
    decide

theorem counted_and_infinite_of_last_one (h5 : p5.Prime)
    (hTheta : SchoenfeldTheta) (hVar : PrimeOnlyVariance202) :
    (∀ k : ℕ, 13 ≤ k → ∃ m : ℕ, Erdos470.PrimitiveWeird m ∧ m.primeFactors.card = k) ∧
    Set.Infinite Erdos470.PrimitiveWeird :=
  counted_and_infinite_of_last_two p4_prime h5 hTheta hVar

#print axioms prime4729
#print axioms prime774042721
#print axioms prime92461
#print axioms prime10091
#print axioms prime11657
#print axioms prime16333
#print axioms prime1706082115935049
#print axioms prime630984234085882262357
#print axioms prime1052481702455251613611477
#print axioms prime87721
#print axioms prime6121
#print axioms prime428471
#print axioms prime29947
#print axioms prime129550723
#print axioms prime666104734014397
#print axioms prime19983142020431911
#print axioms prime49598158494712003103
#print axioms prime974579213734477483820410913
#print axioms prime4409
#print axioms prime7177
#print axioms prime25219979
#print axioms prime667169324467
#print axioms prime1526053
#print axioms prime5942450383
#print axioms prime28309833624613
#print axioms prime3803
#print axioms prime7607
#print axioms prime6101
#print axioms prime12203
#print axioms prime24407
#print axioms prime5153
#print axioms prime4328521
#print axioms prime660965156701
#print axioms prime11989319683566676111
#print axioms prime3588288847176697211362611503669
#print axioms prime7176577694353394422725223007339
#print axioms prime57412621554827155381801784058713
#print axioms prime1804405269603986602622398646655737460593738693782976660467073
#print axioms p4_prime
#print axioms counted_and_infinite_of_last_one

end DeficientLiteralEntrance
