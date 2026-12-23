module

public import DeficientTerminal

@[expose] public section

/-!
# The alternating strict-prefix telescope (DC6)

The chain is indexed from zero, so list position `j` is the entrant
`p_{j+1}` in the prose proof. All normalized prefix bounds are rational.
-/

namespace DeficientPrefix

open Finset WeirdPrefixWindows

private theorem prefix_eq_sigma_of_lt {m W : ℕ} (h : m < W) :
    divisorPrefix m W = sigma m := by
  have hall : m.divisors.filter (· < W) = m.divisors := by
    refine filter_eq_self.mpr ?_
    intro d hd
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
      (Nat.dvd_of_mem_divisors hd)).trans_lt h
  simp only [divisorPrefix, hall, sigma]

private theorem prefix_one (m : ℕ) : divisorPrefix m 1 = 0 := by
  have hempty : m.divisors.filter (· < 1) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨hdvd, hlt⟩ := mem_filter.mp hd
    have hdpos := Nat.pos_of_mem_divisors hdvd
    omega
  simp only [divisorPrefix, hempty, sum_empty]

theorem prefix_scaled_le {m p W : ℕ} (hm : 0 < m) (hp : p.Prime) :
    divisorPrefix (m * p) (p * W) ≤ sigma m + p * divisorPrefix m W := by
  by_cases h : p * W = 0
  · simp [h, divisorPrefix]
  obtain ⟨E, hE⟩ := Nat.exists_eq_succ_of_ne_zero h
  have hcut : E < p * W := by omega
  have hprefix := DeficientTerminal.boundedDivisorMass_le hm hp
    (U := max (m + 1) (p * W)) (V := W) (E := E) (hcut.trans_le (le_max_right _ _)) hcut
  rw [prefix_eq_sigma_of_lt ((Nat.lt_succ_self m).trans_le (le_max_left _ _))] at hprefix
  simpa only [hE, Nat.succ_eq_add_one] using hprefix

theorem prefix_unchanged {m p W : ℕ} (hm : 0 < m) (hp : p.Prime) (hWp : W ≤ p) :
    divisorPrefix (m * p) W = divisorPrefix m W := by
  by_cases h : W = 0
  · simp [h, divisorPrefix]
  obtain ⟨E, hE⟩ := Nat.exists_eq_succ_of_ne_zero h
  have upper := DeficientTerminal.boundedDivisorMass_le hm hp
    (U := W) (V := 1) (E := E) (by omega) (by omega)
  rw [prefix_one, mul_zero, add_zero] at upper
  apply le_antisymm (by simpa only [hE, Nat.succ_eq_add_one] using upper)
  unfold divisorPrefix
  apply sum_le_sum_of_subset
  intro d hd
  obtain ⟨hd, hcut⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨(Nat.dvd_of_mem_divisors hd).trans (dvd_mul_right m p), (Nat.mul_pos hm hp.pos).ne'⟩, hcut⟩

def normalized (m W : ℕ) : ℚ := (divisorPrefix m W : ℚ) / (W : ℚ)

private theorem normalized_scaled_le {m p W : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hW : 0 < W) :
    normalized (m * p) (p * W) ≤ normalized m W + (sigma m : ℚ) / (↑(p * W) : ℚ) := by
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hWQ : (0 : ℚ) < W := by exact_mod_cast hW
  have hnum : (divisorPrefix (m * p) (p * W) : ℚ) ≤ sigma m + (p : ℚ) * divisorPrefix m W := by
    exact_mod_cast prefix_scaled_le (W := W) hm hp
  unfold normalized
  calc
    _ ≤ ((sigma m : ℚ) + (p : ℚ) * divisorPrefix m W) / (↑(p * W) : ℚ) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = _ := by
      push_cast
      field_simp [hpQ.ne', hWQ.ne']
      ring

def entrant (ps : List ℕ) (j : ℕ) : ℕ := ps.getD j 0

def fullProduct (ps : List ℕ) (i : ℕ) : ℕ := ∏ j ∈ range i, entrant ps j

def chosenProduct (ps : List ℕ) (choose : ℕ → Bool) (i : ℕ) : ℕ :=
  ∏ j ∈ range i, if choose j = true then entrant ps j else 1

def seedAt (m₀ : ℕ) (ps : List ℕ) (i : ℕ) : ℕ := m₀ * fullProduct ps i

def largeCut (u : ℕ) (ps : List ℕ) (i : ℕ) : ℕ := u * fullProduct ps i

def parityCut (u : ℕ) (ps : List ℕ) (e i : ℕ) : ℕ :=
  u * chosenProduct ps (fun j => decide (j % 2 = e)) i

def sameParityProduct (ps : List ℕ) (j : ℕ) : ℕ :=
  chosenProduct ps (fun r => decide (r % 2 = j % 2)) j

def oppositeParityProduct (ps : List ℕ) (j : ℕ) : ℕ :=
  chosenProduct ps (fun r => decide (r % 2 ≠ j % 2)) j

def FreshPrimes (m₀ : ℕ) (ps : List ℕ) : Prop :=
  ∀ j < ps.length, (entrant ps j).Prime ∧ ¬ entrant ps j ∣ seedAt m₀ ps j

def stepError (m₀ u : ℕ) (ps : List ℕ) (j : ℕ) : ℚ :=
  (sigma (seedAt m₀ ps j) : ℚ) / (↑(entrant ps j * (u * sameParityProduct ps j)) : ℚ)

def C (ps : List ℕ) (j : ℕ) : ℚ := (entrant ps j : ℚ) / (oppositeParityProduct ps j : ℚ)

def dc6Error (m₀ u : ℕ) (ps : List ℕ) (j : ℕ) : ℚ :=
  (sigma m₀ : ℚ) / ((u : ℚ) * C ps j) *
    ∏ k ∈ range j, (1 + 1 / (entrant ps k : ℚ))

theorem seedAt_succ (m₀ : ℕ) (ps : List ℕ) (i : ℕ) :
    seedAt m₀ ps (i + 1) = seedAt m₀ ps i * entrant ps i := by
  simp only [seedAt, fullProduct, prod_range_succ, mul_assoc]

theorem fullProduct_pos {m₀ : ℕ} {ps : List ℕ} (hf : FreshPrimes m₀ ps)
    {i : ℕ} (hi : i ≤ ps.length) : 0 < fullProduct ps i :=
  prod_pos fun j hj => (hf j ((mem_range.mp hj).trans_le hi)).1.pos

private theorem chosenProduct_pos {m₀ : ℕ} {ps : List ℕ} (hf : FreshPrimes m₀ ps)
    {i : ℕ} (hi : i ≤ ps.length) (choose : ℕ → Bool) : 0 < chosenProduct ps choose i := by
  apply prod_pos
  intro j hj
  by_cases h : choose j = true
  · simpa only [if_pos h] using (hf j ((mem_range.mp hj).trans_le hi)).1.pos
  · simp [h]

theorem sigma_seedAt {m₀ : ℕ} {ps : List ℕ} (hf : FreshPrimes m₀ ps)
    {i : ℕ} (hi : i ≤ ps.length) :
    sigma (seedAt m₀ ps i) = sigma m₀ * ∏ j ∈ range i, (entrant ps j + 1) := by
  induction i with
  | zero => simp [seedAt, fullProduct]
  | succ i ih =>
    obtain ⟨hp, fresh⟩ := hf i (by omega)
    have cop := ((hp.coprime_iff_not_dvd).2 fresh).symm
    rw [seedAt_succ]
    have hmul : sigma (seedAt m₀ ps i * entrant ps i) =
        sigma (seedAt m₀ ps i) * (entrant ps i + 1) := by
      unfold sigma
      rw [cop.sum_divisors_mul, hp.sum_divisors]
    rw [hmul, ih (by omega), prod_range_succ, mul_assoc]

theorem split_parity_products (ps : List ℕ) (j : ℕ) :
    sameParityProduct ps j * oppositeParityProduct ps j = fullProduct ps j := by
  unfold sameParityProduct oppositeParityProduct fullProduct chosenProduct
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun r _ => ?_
  by_cases h : r % 2 = j % 2 <;> simp [h]

theorem stepError_eq_dc6Error {m₀ u : ℕ} {ps : List ℕ} (hu : 0 < u)
    (hf : FreshPrimes m₀ ps) {j : ℕ} (hj : j < ps.length) :
    stepError m₀ u ps j = dc6Error m₀ u ps j := by
  have hp : (0 : ℚ) < entrant ps j := by exact_mod_cast (hf j hj).1.pos
  have hs : (0 : ℚ) < sameParityProduct ps j := by
    exact_mod_cast chosenProduct_pos hf hj.le (fun r => decide (r % 2 = j % 2))
  have ho : (0 : ℚ) < oppositeParityProduct ps j := by
    exact_mod_cast chosenProduct_pos hf hj.le (fun r => decide (r % 2 ≠ j % 2))
  have huQ : (0 : ℚ) < u := by exact_mod_cast hu
  have hprod : (↑(∏ k ∈ range j, (entrant ps k + 1)) : ℚ) =
      (fullProduct ps j : ℚ) * ∏ k ∈ range j, (1 + 1 / (entrant ps k : ℚ)) := by
    unfold fullProduct
    push_cast
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun k hk => ?_
    have hpk : (0 : ℚ) < entrant ps k := by
      exact_mod_cast (hf k ((mem_range.mp hk).trans hj)).1.pos
    field_simp [hpk.ne']
  unfold stepError dc6Error C
  rw [sigma_seedAt hf hj.le, Nat.cast_mul, hprod, ← split_parity_products]
  push_cast
  field_simp [hp.ne', hs.ne', ho.ne', huQ.ne']

private theorem chosen_telescope {m₀ u : ℕ} {ps : List ℕ} (hm₀ : 0 < m₀) (hu : 0 < u)
    (hf : FreshPrimes m₀ ps) (choose : ℕ → Bool)
    (hskip : ∀ j < ps.length, choose j ≠ true → u * chosenProduct ps choose j ≤ entrant ps j)
    (hscale : ∀ j < ps.length, choose j = true → sameParityProduct ps j ≤ chosenProduct ps choose j)
    {i : ℕ} (hi : i ≤ ps.length) :
    normalized (seedAt m₀ ps i) (u * chosenProduct ps choose i) ≤
      normalized m₀ u + ∑ j ∈ range i, stepError m₀ u ps j := by
  induction i with
  | zero => simp [seedAt, fullProduct, chosenProduct]
  | succ i ih =>
    have hi' : i < ps.length := by omega
    let m := seedAt m₀ ps i
    let p := entrant ps i
    let W := u * chosenProduct ps choose i
    have hm : 0 < m := Nat.mul_pos hm₀ (fullProduct_pos hf hi'.le)
    have hp : p.Prime := (hf i hi').1
    have hW : 0 < W := Nat.mul_pos hu (chosenProduct_pos hf hi'.le choose)
    have hind := ih hi'.le
    rw [seedAt_succ, sum_range_succ]
    by_cases h : choose i = true
    · have hcut : u * chosenProduct ps choose (i + 1) = p * W := by
        simp only [chosenProduct, prod_range_succ, if_pos h, p, W]
        ac_rfl
      rw [hcut]
      have hden : p * (u * sameParityProduct ps i) ≤ p * W := by
        exact Nat.mul_le_mul_left p (Nat.mul_le_mul_left u (hscale i hi' h))
      have hpos : 0 < p * (u * sameParityProduct ps i) :=
        Nat.mul_pos hp.pos (Nat.mul_pos hu (chosenProduct_pos hf hi'.le _))
      have herr : (sigma m : ℚ) / (↑(p * W) : ℚ) ≤ stepError m₀ u ps i := by
        unfold stepError
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hpos)
          (by exact_mod_cast hden)
      exact (normalized_scaled_le hm hp hW).trans (by
        simpa only [add_assoc] using add_le_add hind herr)
    · have hcut : u * chosenProduct ps choose (i + 1) = W := by
        simp only [chosenProduct, prod_range_succ, if_neg h, mul_one, W]
      rw [hcut]
      have hkeep : divisorPrefix (m * p) W = divisorPrefix m W :=
        prefix_unchanged hm hp (hskip i hi' h)
      have hz : 0 ≤ stepError m₀ u ps i := by unfold stepError; positivity
      have hnorm : normalized (m * p) W = normalized m W := by simp only [normalized, hkeep]
      rw [show seedAt m₀ ps i * entrant ps i = m * p from rfl, hnorm]
      exact hind.trans (by rw [← add_assoc]; exact le_add_of_nonneg_right hz)

theorem largeCut_telescope {m₀ u : ℕ} {ps : List ℕ} (hm₀ : 0 < m₀) (hu : 0 < u)
    (hf : FreshPrimes m₀ ps) {i : ℕ} (hi : i ≤ ps.length) :
    normalized (seedAt m₀ ps i) (largeCut u ps i) ≤
      normalized m₀ u + ∑ j ∈ range i, stepError m₀ u ps j := by
  have h := chosen_telescope hm₀ hu hf (fun _ => true)
    (by simp) (by
      intro j hj _
      unfold sameParityProduct chosenProduct
      apply prod_le_prod'
      intro r hr
      have hp := (hf r ((mem_range.mp hr).trans hj)).1
      by_cases he : r % 2 = j % 2 <;> simp [he, hp.one_lt.le]) hi
  simpa [largeCut, fullProduct, chosenProduct] using h

theorem parityCut_telescope {m₀ u : ℕ} {ps : List ℕ} (hm₀ : 0 < m₀) (hu : 0 < u)
    (hf : FreshPrimes m₀ ps)
    (hopp : ∀ j < ps.length, u * oppositeParityProduct ps j < entrant ps j)
    {e i : ℕ} (he : e < 2) (hi : i ≤ ps.length) :
    normalized (seedAt m₀ ps i) (parityCut u ps e i) ≤
      normalized m₀ u + ∑ j ∈ range i, stepError m₀ u ps j := by
  apply chosen_telescope hm₀ hu hf (fun j => decide (j % 2 = e)) ?_ ?_ hi
  · intro j hj h
    have hne : j % 2 ≠ e := by simpa using h
    have hchoose : (fun r : ℕ => decide (r % 2 = e)) =
        (fun r : ℕ => decide (r % 2 ≠ j % 2)) := by
      funext r
      have hparity : r % 2 = e ↔ r % 2 ≠ j % 2 := by omega
      simp [hparity]
    rw [hchoose]
    exact (hopp j hj).le
  · intro j _ h
    have hparity : j % 2 = e := by simpa using h
    simp [sameParityProduct, hparity]

theorem dc6_telescope {m₀ u : ℕ} {ps : List ℕ} (hm₀ : 0 < m₀) (hu : 0 < u)
    (hf : FreshPrimes m₀ ps)
    (hopp : ∀ j < ps.length, u * oppositeParityProduct ps j < entrant ps j)
    {i : ℕ} (hi : i ≤ ps.length) :
    let bound := normalized m₀ u + ∑ j ∈ range i, dc6Error m₀ u ps j
    normalized (seedAt m₀ ps i) (largeCut u ps i) ≤ bound ∧
      ∀ e < 2, normalized (seedAt m₀ ps i) (parityCut u ps e i) ≤ bound := by
  have hsum : ∑ j ∈ range i, stepError m₀ u ps j = ∑ j ∈ range i, dc6Error m₀ u ps j :=
    sum_congr rfl fun _ hj => stepError_eq_dc6Error hu hf ((mem_range.mp hj).trans_le hi)
  exact ⟨hsum ▸ largeCut_telescope hm₀ hu hf hi,
    fun _ he => hsum ▸ parityCut_telescope hm₀ hu hf hopp he hi⟩

/-- The strict cut excludes the first odd factor even at equality. -/
theorem core_prefix : divisorPrefix (2 ^ 13 * 36979 * 41729 * 99689) 36979 = 16383 := by
  rw [prefix_unchanged (by decide : 0 < 2 ^ 13 * 36979 * 41729)
      (by norm_num : Nat.Prime 99689) (by decide : 36979 ≤ 99689),
    prefix_unchanged (by decide : 0 < 2 ^ 13 * 36979)
      (by norm_num : Nat.Prime 41729) (by decide : 36979 ≤ 41729),
    prefix_unchanged (by decide : 0 < 2 ^ 13)
      (by norm_num : Nat.Prime 36979) (by decide : 36979 ≤ 36979),
    prefix_eq_sigma_of_lt (by decide : 2 ^ 13 < 36979)]
  unfold sigma
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  decide

#print axioms prefix_scaled_le
#print axioms prefix_unchanged
#print axioms sigma_seedAt
#print axioms stepError_eq_dc6Error
#print axioms dc6_telescope
#print axioms core_prefix

end DeficientPrefix
