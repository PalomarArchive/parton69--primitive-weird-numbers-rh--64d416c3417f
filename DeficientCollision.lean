/- Adapted for standalone verification of RH470. Only the imports were changed. -/
module

public import Mathlib.NumberTheory.Harmonic.Bounds
public import DeficientOverlap

@[expose] public section

/-!
# Least-label counting of the ordered reciprocal collisions

Each row retains both integer labels `(v,v')` at fixed `p,p'`.
The value `H+1` denotes a second first-generation label with no qualifying
integer up to `H`.
-/

namespace DeficientCollision

open Finset DeficientOverlap

private def qualifies (lambda eps : ℝ) (h : ℕ) : Prop :=
  ∃ k : ℤ, |(h : ℝ) * lambda - (k : ℝ)| ≤ 2 * eps

private noncomputable def candidates (lambda eps : ℝ) (H : ℕ) : Finset ℕ := by
  classical
  exact insert (H + 1) ((Icc 1 H).filter (qualifies lambda eps))

private noncomputable def leastHeight (lambda eps : ℝ) (H : ℕ) : ℕ :=
  (candidates lambda eps H).min' ⟨H + 1, by simp [candidates]⟩

private theorem height_range (lambda eps : ℝ) (H : ℕ) :
    leastHeight lambda eps H ∈ Icc 1 (H + 1) := by
  have hm := min'_mem (candidates lambda eps H) ⟨H + 1, by simp [candidates]⟩
  change leastHeight lambda eps H ∈ candidates lambda eps H at hm
  simp only [candidates, mem_insert, mem_filter, mem_Icc] at hm
  rw [mem_Icc]
  rcases hm with heq | ⟨⟨hlo, hhi⟩, _⟩
  · omega
  · omega

private theorem height_qualifies {lambda eps : ℝ} {H h : ℕ}
    (hh : h ≤ H) (heq : leastHeight lambda eps H = h) : qualifies lambda eps h := by
  have hm := min'_mem (candidates lambda eps H) ⟨H + 1, by simp [candidates]⟩
  change leastHeight lambda eps H ∈ candidates lambda eps H at hm
  rw [heq] at hm
  simp only [candidates, mem_insert, mem_filter] at hm
  exact (hm.resolve_left (by omega)).2

private theorem height_excludes {lambda eps : ℝ} {H : ℕ} {j k : ℤ}
    (hj : 0 < j) (hlt : j < (leastHeight lambda eps H : ℤ)) :
    2 * eps < |(j : ℝ) * lambda - (k : ℝ)| := by
  classical
  by_contra! hnear
  have hjz : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj.le
  have hjpos : 1 ≤ j.toNat := by omega
  have hjlt : j.toNat < leastHeight lambda eps H := by omega
  have hh := (mem_Icc.mp (height_range lambda eps H)).2
  have hmem : j.toNat ∈ candidates lambda eps H := by
    unfold candidates
    apply mem_insert_of_mem
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hjpos, by omega⟩, k, ?_⟩
    have hcast : (j.toNat : ℝ) = (j : ℝ) := by exact_mod_cast hjz
    simpa only [hcast] using hnear
  have hmin : leastHeight lambda eps H ≤ j.toNat :=
    min'_le (candidates lambda eps H) j.toNat hmem
  omega

private theorem qualified_card_le (P : Finset ℤ) (lambda : ℤ → ℝ)
    {h : ℕ} (hh : 0 < h) {eps m : ℝ} (he : 0 ≤ eps) (hsmall : eps < 1 / 2)
    (hm : 0 < m) (hrange : ∀ p ∈ P, 0 < lambda p ∧ lambda p < 5)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p < q → m * ((q : ℝ) - p) ≤ lambda p - lambda q)
    (hqual : ∀ p ∈ P, qualifies (lambda p) eps h) :
    (P.card : ℝ) ≤ 6 * (h : ℝ) + 24 * eps / m := by
  classical
  let centers := Icc (0 : ℤ) (5 * (h : ℤ))
  let cell (k : ℤ) := P.filter (fun p => |(h : ℝ) * lambda p - (k : ℝ)| ≤ 2 * eps)
  have hhR : 0 < (h : ℝ) := by exact_mod_cast hh
  have hcover : P ⊆ centers.biUnion cell := by
    intro p hp
    obtain ⟨k, hk⟩ := hqual p hp
    obtain ⟨hl, hu⟩ := hrange p hp
    have hleft := mul_pos hhR hl
    have hright := mul_lt_mul_of_pos_left hu hhR
    have hlo : (-1 : ℝ) < k := by linarith [(abs_le.mp hk).2]
    have hhi : (k : ℝ) < 5 * (h : ℝ) + 1 := by linarith [(abs_le.mp hk).1]
    have hlo' : (-1 : ℤ) < k := by exact_mod_cast hlo
    have hhi' : (k : ℤ) < 5 * (h : ℤ) + 1 := by exact_mod_cast hhi
    exact mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨by omega, by omega⟩, mem_filter.mpr ⟨hp, hk⟩⟩
  have hcell (k : ℤ) : ((cell k).card : ℝ) ≤ 1 + 4 * eps / ((h : ℝ) * m) := by
    have h := inverse_cell_card_le (cell k) (fun p => -lambda p)
      (target := -(k : ℝ)) hm hhR (by positivity : 0 ≤ 2 * eps)
      (fun p hp q hq hpq => by
        have h := hsep p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hpq
        linarith)
      (fun p hp => by
        have hnear := (mem_filter.mp hp).2
        rw [show (h : ℝ) * -lambda p - -(k : ℝ) = -((h : ℝ) * lambda p - (k : ℝ)) by ring,
          abs_neg]
        exact hnear)
    convert h using 1
    ring
  have hc : (centers.card : ℤ) = 5 * (h : ℤ) + 1 := by
    simpa only [centers, sub_zero] using
      (Int.card_Icc_of_le (a := 0) (b := 5 * (h : ℤ)) (by positivity))
  have hcR : (centers.card : ℝ) = 5 * (h : ℝ) + 1 := by exact_mod_cast hc
  calc
    (P.card : ℝ) ≤ ∑ k ∈ centers, ((cell k).card : ℝ) := by
      exact_mod_cast ((card_le_card hcover).trans card_biUnion_le)
    _ ≤ ∑ _k ∈ centers, (1 + 4 * eps / ((h : ℝ) * m)) :=
      sum_le_sum fun k _ => hcell k
    _ = (5 * (h : ℝ) + 1) * (1 + 4 * eps / ((h : ℝ) * m)) := by
      rw [sum_const, nsmul_eq_mul, hcR]
    _ ≤ 6 * (h : ℝ) * (1 + 4 * eps / ((h : ℝ) * m)) := by
      have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by field_simp [hhR.ne', hm.ne']; ring

private theorem row_card_le (row : Finset (ℤ × ℤ)) {lambda beta eps W l u : ℝ}
    {H h : ℕ} (hh : 0 < h) (hle : h ≤ leastHeight lambda eps H)
    (hW : (h : ℝ) ≤ W) (hsmall : eps < 1 / 2) (hlu : l ≤ u) (hwidth : u - l ≤ 2 * W)
    (hbox : ∀ z ∈ row, l ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ u)
    (hstrip : ∀ z ∈ row, |(z.2 : ℝ) - lambda * (z.1 : ℝ) - beta| ≤ eps) :
    (row.card : ℝ) ≤ 4 * W / (h : ℝ) := by
  have hhR : 0 < (h : ℝ) := by exact_mod_cast hh
  have hcard := affine_strip_card_le row (h := (h : ℤ)) (by exact_mod_cast hh) hsmall hlu
    (fun j k hj hlt => height_excludes (H := H) (k := k) hj (by omega)) hbox hstrip
  have hcard' : (row.card : ℝ) ≤ 1 + (u - l) / (h : ℝ) := by simpa using hcard
  apply (le_div_iff₀ hhR).2
  have h := (le_div_iff₀ hhR).1
    (show (row.card : ℝ) - 1 ≤ (u - l) / (h : ℝ) by linarith)
  nlinarith only [h, hW, hwidth]

/-- The least-height partition with the exact harmonic cutoff and the
unclassified labels. Here `Pscale` is the width of the first band and
`kappa` is `U^(-1/4)`. -/
theorem sum_rows_le (P : Finset ℤ) (row : ℤ → Finset (ℤ × ℤ))
    (lambda beta : ℤ → ℝ) {Pscale kappa W l u : ℝ} {H : ℕ}
    (hP : 0 < Pscale) (hk : 0 ≤ kappa) (hH : 0 < H) (hHW : (H : ℝ) ≤ W)
    (hsmall : 200 * kappa < 1 / 2) (hlu : l ≤ u) (hwidth : u - l ≤ 2 * W)
    (hPcard : (P.card : ℝ) ≤ 2 * Pscale)
    (hrange : ∀ p ∈ P, 0 < lambda p ∧ lambda p < 5)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p < q →
      (1 / (20 * Pscale)) * ((q : ℝ) - p) ≤ lambda p - lambda q)
    (hbox : ∀ p ∈ P, ∀ z ∈ row p, l ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ u)
    (hstrip : ∀ p ∈ P, ∀ z ∈ row p,
      |(z.2 : ℝ) - lambda p * (z.1 : ℝ) - beta p| ≤ 200 * kappa) :
    (∑ p ∈ P, ((row p).card : ℝ)) ≤
      800000 * W * ((H : ℝ) + (Pscale * kappa) * (1 + Real.log H)) +
        8 * Pscale * W / (H : ℝ) := by
  classical
  let height (p : ℤ) := leastHeight (lambda p) (200 * kappa) H
  let pop (h : ℕ) := P.filter (fun p => height p = h)
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hW : 0 < W := hHR.trans_le hHW
  have hsum : (∑ h ∈ Icc 1 (H + 1), ∑ p ∈ pop h, ((row p).card : ℝ)) =
      ∑ p ∈ P, ((row p).card : ℝ) :=
    sum_fiberwise_of_maps_to (fun p _ => height_range (lambda p) (200 * kappa) H) _
  have hsplit : Icc 1 (H + 1) = insert (H + 1) (Icc 1 H) := by
    ext h
    simp only [mem_Icc, mem_insert]
    omega
  have hcounts (h : ℕ) (hh : h ∈ Icc 1 H) :
      (∑ p ∈ pop h, ((row p).card : ℝ)) ≤
        800000 * W * (1 + Pscale * kappa * (h : ℝ)⁻¹) := by
    obtain ⟨hh1, hhH⟩ := mem_Icc.mp hh
    have hhn : 0 < h := by omega
    have hhR : 0 < (h : ℝ) := by exact_mod_cast hhn
    have hhW : (h : ℝ) ≤ W := (by exact_mod_cast hhH : (h : ℝ) ≤ H).trans hHW
    have hpop := qualified_card_le (pop h) lambda hhn (show 0 ≤ 200 * kappa by positivity)
      hsmall (show 0 < 1 / (20 * Pscale) by positivity)
      (fun p hp => hrange p (mem_filter.mp hp).1)
      (fun p hp q hq hpq => hsep p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hpq)
      (fun p hp => height_qualifies hhH (mem_filter.mp hp).2)
    have hpop' : ((pop h).card : ℝ) ≤ 200000 * ((h : ℝ) + Pscale * kappa) := by
      have hconst : 24 * (200 * kappa) / (1 / (20 * Pscale)) = 96000 * (Pscale * kappa) := by
        field_simp [hP.ne']
        ring
      rw [hconst] at hpop
      nlinarith only [hpop, mul_nonneg hP.le hk, hhR.le]
    have hlocal (p : ℤ) (hp : p ∈ pop h) : ((row p).card : ℝ) ≤ 4 * W / (h : ℝ) := by
      obtain ⟨hpP, heq⟩ := mem_filter.mp hp
      exact row_card_le (row p) hhn (by change h ≤ height p; rw [heq]) hhW hsmall hlu hwidth
        (hbox p hpP) (hstrip p hpP)
    calc
      _ ≤ ∑ _p ∈ pop h, 4 * W / (h : ℝ) := sum_le_sum hlocal
      _ = ((pop h).card : ℝ) * (4 * W / (h : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (200000 * ((h : ℝ) + Pscale * kappa)) * (4 * W / (h : ℝ)) :=
        mul_le_mul_of_nonneg_right hpop' (by positivity)
      _ = _ := by field_simp [hhR.ne']; ring
  have hlast : (∑ p ∈ pop (H + 1), ((row p).card : ℝ)) ≤ 8 * Pscale * W / (H : ℝ) := by
    calc
      _ ≤ ∑ _p ∈ pop (H + 1), 4 * W / (H : ℝ) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpP, heq⟩ := mem_filter.mp hp
        exact row_card_le (row p) hH (by change H ≤ height p; rw [heq]; omega) hHW
          hsmall hlu hwidth (hbox p hpP) (hstrip p hpP)
      _ = ((pop (H + 1)).card : ℝ) * (4 * W / (H : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * Pscale) * (4 * W / (H : ℝ)) :=
        mul_le_mul_of_nonneg_right
          ((by exact_mod_cast card_le_card (filter_subset _ _) : ((pop (H + 1)).card : ℝ) ≤ P.card).trans hPcard)
          (by positivity)
      _ = _ := by ring
  have hharm : (∑ h ∈ Icc 1 H, (h : ℝ)⁻¹) ≤ 1 + Real.log H := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log H
  have hbudget :
      (∑ h ∈ Icc 1 H, (800000 * W * (1 + Pscale * kappa * (h : ℝ)⁻¹))) ≤
        800000 * W * ((H : ℝ) + (Pscale * kappa) * (1 + Real.log H)) := by
    simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((Icc 1 H).card : ℝ) = H := by simp
    rw [hcard]
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hharm (mul_nonneg hP.le hk)))
      (by positivity)
  rw [← hsum, hsplit, sum_insert (by simp)]
  exact (add_le_add hlast ((sum_le_sum hcounts).trans hbudget)).trans (by rw [add_comm])

/-- The finite difference giving the lower slope, with both real
thresholds and both original labels. -/
theorem threshold_difference (X a b : ℝ) (ha : X < a) (hb : X < b) :
    threshold X a - threshold X b =
      (b - a) * (X * (X + 1)) / ((a - X) * (b - X)) := by
  unfold threshold
  field_simp [(sub_pos.mpr ha).ne', (sub_pos.mpr hb).ne']
  ring

private theorem threshold_decrease {X P U a b : ℝ}
    (hP : 0 < P) (hU : 0 < U) (hXP : U * P ≤ X * (X + 1))
    (ha : X + P ≤ a) (ha' : a ≤ X + 2 * P) (hb : X + P ≤ b)
    (hb' : b ≤ X + 2 * P) (hab : a < b) :
    (U / (4 * P)) * (b - a) ≤ threshold X a - threshold X b := by
  have ha0 : X < a := by linarith
  have hb0 : X < b := (show X < X + P by linarith).trans_le hb
  have hden := mul_pos (sub_pos.mpr ha0) (sub_pos.mpr hb0)
  have hdenmax : (a - X) * (b - X) ≤ (2 * P) * (2 * P) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hc : U / (4 * P) ≤ X * (X + 1) / ((a - X) * (b - X)) := by
    rw [div_le_div_iff₀ (by positivity : 0 < 4 * P) hden]
    calc
      _ ≤ U * ((2 * P) * (2 * P)) := mul_le_mul_of_nonneg_left hdenmax hU.le
      _ = (U * P) * (4 * P) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hXP (by positivity)
  rw [threshold_difference X a b ha0 hb0, mul_div_assoc, mul_comm (b - a)]
  exact mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hab.le)

theorem finite_slope_lower {X P U y a b : ℝ}
    (hP : 0 < P) (hU : 100 ≤ U) (hXP : U * P ≤ X * (X + 1))
    (hy : U / 2 ≤ y) (hy' : y ≤ 101 * U / 100)
    (ha : X + P ≤ a) (ha' : a ≤ X + 2 * P) (hb : X + P ≤ b) (hb' : b ≤ X + 2 * P)
    (hab : a < b) (hYa : U / 2 ≤ threshold X a) (hYb : U / 2 ≤ threshold X b) :
    (1 / (20 * P)) * (b - a) ≤
      DeficientOverlap.slope y (threshold X a) - DeficientOverlap.slope y (threshold X b) := by
  have hU0 : 0 < U := by linarith
  have hy0 : 0 < y := by linarith
  have hden : 0 < y * (y + 1) := by positivity
  have hdenmax : y * (y + 1) ≤ 2 * U ^ 2 := by
    calc
      _ ≤ (101 * U / 100) * (102 * U / 100) :=
        mul_le_mul hy' (by linarith) (by positivity) (by positivity)
      _ ≤ _ := by nlinarith
  have hform :
      DeficientOverlap.slope y (threshold X a) - DeficientOverlap.slope y (threshold X b) =
        (threshold X a - threshold X b) * (threshold X a + threshold X b + 1) /
          (y * (y + 1)) := by unfold DeficientOverlap.slope; rw [← sub_div]; ring
  have hdiff := threshold_decrease hP hU0 hXP ha ha' hb hb' hab
  have hab0 : 0 < b - a := sub_pos.mpr hab
  have hcoeff : (1 / (20 * P)) * (2 * U ^ 2) ≤ (U / (4 * P)) * U := by
    field_simp [hP.ne']
    nlinarith
  rw [hform, le_div_iff₀ hden]
  calc
    _ ≤ ((1 / (20 * P)) * (b - a)) * (2 * U ^ 2) :=
      mul_le_mul_of_nonneg_left hdenmax (by positivity)
    _ = ((1 / (20 * P)) * (2 * U ^ 2)) * (b - a) := by ring
    _ ≤ ((U / (4 * P)) * U) * (b - a) := mul_le_mul_of_nonneg_right hcoeff hab0.le
    _ = ((U / (4 * P)) * (b - a)) * U := by ring
    _ ≤ _ := mul_le_mul hdiff (by linarith) hU0.le ((by positivity :
      0 ≤ (U / (4 * P)) * (b - a)).trans hdiff)

private theorem slope_range {U y y' : ℝ}
    (hU : 100 ≤ U)
    (hy : U / 2 ≤ y)
    (hz : U / 2 ≤ y') (hz' : y' ≤ 101 * U / 100) :
    0 < DeficientOverlap.slope y y' ∧ DeficientOverlap.slope y y' < 5 := by
  have hy0 : 0 < y := by linarith
  have hz0 : 0 < y' := by linarith
  have hU0 : 0 < U := by linarith
  unfold DeficientOverlap.slope
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).2 ?_⟩
  have htop : y' * (y' + 1) ≤ (101 * U / 100) * (102 * U / 100) :=
    mul_le_mul hz' (by linarith) (by positivity) (by positivity)
  have hbot : (U / 2) * (U / 2) ≤ y * (y + 1) :=
    mul_le_mul hy (by linarith) (by positivity) (by positivity)
  nlinarith only [htop, hbot, sq_pos_of_pos hU0]

private theorem inner_width {U y : ℝ} (hU : 100 ≤ U) (hy : U / 2 ≤ y)
    (hy' : y ≤ 101 * U / 100) :
    0 < y ^ (3 / 8 : ℝ) ∧ y ^ (3 / 8 : ℝ) ≤ (101 / 100 : ℝ) * U ^ (3 / 8 : ℝ) := by
  have hU0 : 0 < U := by linarith
  have hy0 : 0 < y := by linarith
  refine ⟨by positivity, ?_⟩
  have hpow : (101 / 100 : ℝ) ^ (3 / 8 : ℝ) ≤ (101 / 100 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 101 / 100)
        (by norm_num : (3 / 8 : ℝ) ≤ 1)
  have h := Real.rpow_le_rpow hy0.le
    (show y ≤ (101 / 100 : ℝ) * U by linarith) (by norm_num : (0 : ℝ) ≤ 3 / 8)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 101 / 100) hU0.le] at h
  exact h.trans (mul_le_mul_of_nonneg_right hpow (by positivity))

/-- Quantitative (DC4) for the labeled rows, with scalar scale inequalities
as inputs. The overlap premise admits either of the original placements. -/
theorem collision_bound (P : Finset ℤ) (rows : ℤ → ℤ → Finset (ℤ × ℤ))
    {X B U : ℝ} (hB : 2 ≤ B) (hU : 100 ≤ U) (hXP : U * (B ^ 2) ≤ X * (X + 1))
    (hH : (⌊B⌋₊ : ℝ) ≤ U ^ (3 / 8 : ℝ))
    (hsmall : 200 * U ^ (-1 / 4 : ℝ) < 1 / 2)
    (hlog : B ^ 2 * U ^ (-1 / 4 : ℝ) * (1 + Real.log B) ≤ B)
    (hP : ∀ p ∈ P, X + B ^ 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ X + 2 * B ^ 2)
    (hY : ∀ p ∈ P, U / 2 ≤ threshold X p ∧ threshold X p ≤ 101 * U / 100)
    (hrows : ∀ p ∈ P, ∀ q ∈ P, ∀ z ∈ rows p q,
      (threshold X p + threshold X p ^ (3 / 8 : ℝ) ≤ (z.1 : ℝ) ∧
        (z.1 : ℝ) ≤ threshold X p + 2 * threshold X p ^ (3 / 8 : ℝ)) ∧
      (threshold X q + threshold X q ^ (3 / 8 : ℝ) ≤ (z.2 : ℝ) ∧
        (z.2 : ℝ) ≤ threshold X q + 2 * threshold X q ^ (3 / 8 : ℝ)) ∧
      |threshold (threshold X p) z.1 - threshold (threshold X q) z.2| ≤ U) :
    (∑ p ∈ P, ∑ q ∈ P, ((rows p q).card : ℝ)) ≤
      100000000 * (B ^ 2 * B) * U ^ (3 / 8 : ℝ) := by
  let H := ⌊B⌋₊
  let W := U ^ (3 / 8 : ℝ)
  let kappa := U ^ (-1 / 4 : ℝ)
  have hB0 : 0 < B := by linarith
  have hU0 : 0 < U := by linarith
  have hP0 : 0 < B ^ 2 := by positivity
  have hHlo : B / 2 ≤ (H : ℝ) := by
    have h := floor_at_least_half hB
    rw [← Int.natCast_floor_eq_floor hB0.le, Int.cast_natCast] at h
    exact h
  have hHhi : (H : ℝ) ≤ B := Nat.floor_le hB0.le
  have hHR : (0 : ℝ) < H := by linarith
  have hHn : 0 < H := by exact_mod_cast hHR
  have hW : 0 < W := by dsimp [W]; positivity
  have hk : 0 ≤ kappa := by dsimp [kappa]; positivity
  have hcard : (P.card : ℝ) ≤ 2 * B ^ 2 := by
    have hcard := spacing_card_le P (g := 1) one_pos (by linarith [hP0] :
      X + B ^ 2 ≤ X + 2 * B ^ 2) hP
      (fun p _ q _ hpq => by
        exact_mod_cast (show (1 : ℤ) ≤ q - p by omega))
    nlinarith only [hcard, hB]
  have hrpow : 72 * W ^ 2 / U = 72 * kappa := by
    dsimp only [W, kappa]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hU0.le,
      show (3 / 8 : ℝ) * (2 : ℕ) = 3 / 4 by norm_num, mul_div_assoc]
    congr 1
    calc
      _ = U ^ (3 / 4 : ℝ) / U ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hU0]; norm_num
  have hrow (p : ℤ) (hp : p ∈ P) :
      (∑ q ∈ P, ((rows p q).card : ℝ)) ≤ 1600016 * B * W := by
    let y := threshold X p
    let lam (q : ℤ) := DeficientOverlap.slope y (threshold X q)
    have hy := hY p hp
    have hyPow := inner_width hU hy.1 hy.2
    have hbnd := sum_rows_le P (rows p) lam (fun q => threshold X q - lam q * y)
      (W := W) (H := H) hP0 hk hHn hH hsmall
      (by linarith [hyPow.1] : y + y ^ (3 / 8 : ℝ) ≤ y + 2 * y ^ (3 / 8 : ℝ))
      (by linarith [hyPow.2])
      hcard (fun q hq => slope_range hU hy.1 (hY q hq).1 (hY q hq).2)
      (fun a ha b hb hab => finite_slope_lower hP0 hU hXP hy.1 hy.2
        (hP a ha).1 (hP a ha).2 (hP b hb).1 (hP b hb).2 (by exact_mod_cast hab)
        (hY a ha).1 (hY b hb).1)
      (fun q hq z hz => (hrows p hp q hq z hz).1) (by
        intro q hq z hz
        have hqY := hY q hq
        have hqPow := inner_width hU hqY.1 hqY.2
        obtain ⟨hz1, hz2, hzZ⟩ := hrows p hp q hq z hz
        have h := reciprocal_overlap_bound hU0 hy.1
          (by linarith [hz1.1, hyPow.1] : y < (z.1 : ℝ))
          (by linarith [hz2.1, hqPow.1] : threshold X q < (z.2 : ℝ))
          (show |y - threshold X q| ≤ U from abs_le.mpr
            ⟨by linarith [hy.1, hqY.2], by linarith [hy.2, hqY.1]⟩)
          hzZ (by linarith [hz1.2, hyPow.2, hW] : (z.1 : ℝ) - y ≤ 3 * W)
          (by linarith [hz2.2, hqPow.2, hW] : (z.2 : ℝ) - threshold X q ≤ 3 * W)
        rw [hrpow] at h
        change |(z.2 : ℝ) - lam q * (z.1 : ℝ) - (threshold X q - lam q * y)| ≤ 200 * kappa
        rw [show (z.2 : ℝ) - lam q * (z.1 : ℝ) - (threshold X q - lam q * y) =
          ((z.2 : ℝ) - threshold X q) - lam q * ((z.1 : ℝ) - y) by ring]
        exact h.trans (by linarith))
    have hlogH : Real.log H ≤ Real.log B := Real.log_le_log hHR hHhi
    have hD : B ^ 2 * kappa * (1 + Real.log H) ≤ B :=
      (mul_le_mul_of_nonneg_left (by linarith [hlogH]) (by positivity)).trans hlog
    have hmain : 800000 * W * ((H : ℝ) + B ^ 2 * kappa * (1 + Real.log H)) ≤
        1600000 * B * W := by
      calc
        _ ≤ 800000 * W * (B + B) := mul_le_mul_of_nonneg_left (add_le_add hHhi hD) (by positivity)
        _ = _ := by ring
    have hlast : 8 * B ^ 2 * W / (H : ℝ) ≤ 16 * B * W := by
      apply (div_le_iff₀ hHR).2
      calc
        _ = (16 * B * W) * (B / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hHlo (by positivity)
    exact hbnd.trans (by linarith [hmain, hlast])
  calc
    _ ≤ ∑ _p ∈ P, (1600016 * B * W) := sum_le_sum hrow
    _ = (P.card : ℝ) * (1600016 * B * W) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * B ^ 2) * (1600016 * B * W) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ _ := by
      change (2 * B ^ 2) * (1600016 * B * W) ≤ 100000000 * (B ^ 2 * B) * W
      have h := mul_nonneg (mul_nonneg hP0.le hB0.le) hW.le
      nlinarith only [h]

private theorem base_power_le : (1000 : ℝ) ^ (20 : ℕ) ≤ 10 ^ 500 := calc
  (1000 : ℝ) ^ (20 : ℕ) = ((10 : ℝ) ^ (3 : ℕ)) ^ (20 : ℕ) := by norm_num
  _ = (10 : ℝ) ^ (60 : ℕ) := (pow_mul (10 : ℝ) 3 20).symm
  _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by decide)

private theorem thousand_le {X : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X) : 1000 ≤ X := by
  have h : (1000 : ℝ) ≤ (1000 : ℝ) ^ (20 : ℕ) := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 1000) (by decide : (1 : ℕ) ≤ 20)
  exact h.trans (base_power_le.trans hX)

private theorem dc_scales {X b : ℝ} (hX : (10 : ℝ) ^ 500 ≤ X)
    (hb : b = 3 / 8 ∨ b = 8 / 15) :
    let B := X ^ (b / 2)
    let U := X ^ (2 - b)
    2 ≤ B ∧ 100 ≤ U ∧ U * B ^ 2 = X ^ 2 ∧
      (⌊B⌋₊ : ℝ) ≤ U ^ (3 / 8 : ℝ) ∧ 200 * U ^ (-1 / 4 : ℝ) < 1 / 2 ∧
      B ^ 2 * U ^ (-1 / 4 : ℝ) * (1 + Real.log B) ≤ B ∧ X ≤ U / 1000 := by
  intro B U
  let A := X ^ (1 / 20 : ℝ)
  have hX1 : 1000 ≤ X := thousand_le hX
  have hx : 0 < X := by linarith only [hX1]
  have hx1 : 1 ≤ X := by linarith only [hX1]
  have hA : 1000 ≤ A := calc
    (1000 : ℝ) = ((1000 : ℝ) ^ (20 : ℕ)) ^ (1 / 20 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1000)]
      norm_num
    _ ≤ A := Real.rpow_le_rpow (by positivity)
      (base_power_le.trans hX) (by norm_num)
  have hA0 : 0 < A := by linarith
  have hBlow : (1 / 20 : ℝ) ≤ b / 2 := by rcases hb with rfl | rfl <;> norm_num
  have hUlow : (1 / 20 : ℝ) ≤ 2 - b := by rcases hb with rfl | rfl <;> norm_num
  have hBa : A ≤ B := Real.rpow_le_rpow_of_exponent_le hx1 hBlow
  have hUa : A ≤ U := Real.rpow_le_rpow_of_exponent_le hx1 hUlow
  have hB : 2 ≤ B := by linarith
  have hU : 100 ≤ U := by linarith
  have hU0 : 0 < U := by linarith
  have hUP : U * B ^ 2 = X ^ 2 := by
    dsimp only [B, U]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_add hx, ← Real.rpow_natCast X 2]
    congr 1
    push_cast
    ring
  have hWt : b / 2 ≤ (2 - b) * (3 / 8 : ℝ) := by rcases hb with rfl | rfl <;> norm_num
  have hHW : (⌊B⌋₊ : ℝ) ≤ U ^ (3 / 8 : ℝ) := by
    refine (Nat.floor_le (by linarith : 0 ≤ B)).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le hx1 hWt).trans_eq (Real.rpow_mul hx.le _ _)
  have hkap : U ^ (-1 / 4 : ℝ) ≤ A⁻¹ := by
    dsimp only [U, A]
    rw [← Real.rpow_mul hx.le, ← Real.rpow_neg hx.le]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    rcases hb with rfl | rfl <;> norm_num
  have hinv : A⁻¹ ≤ (1 / 1000 : ℝ) := by
    rw [inv_le_iff_one_le_mul₀ hA0]
    linarith
  have hsmall : 200 * U ^ (-1 / 4 : ℝ) < 1 / 2 := by linarith [hkap.trans hinv]
  have hBkap : B * U ^ (-1 / 4 : ℝ) ≤ (A ^ 2)⁻¹ := by
    dsimp only [B, U, A]
    rw [← Real.rpow_mul hx.le, ← Real.rpow_add hx, ← Real.rpow_natCast, ← Real.rpow_mul hx.le,
      ← Real.rpow_neg hx.le]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    rcases hb with rfl | rfl <;> norm_num
  have hBexp : b / 2 ≤ 1 := by rcases hb with rfl | rfl <;> norm_num
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hx1
  have hlogBX : Real.log B ≤ Real.log X := by
    dsimp only [B]
    rw [Real.log_rpow hx]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hBexp) hlogX]
  have hlog : 1 + Real.log B ≤ 20 * A := by
    have h := Real.log_le_sub_one_of_pos hA0
    change Real.log (X ^ (1 / 20 : ℝ)) ≤ A - 1 at h
    rw [Real.log_rpow hx] at h
    linarith
  have hlogB0 : 0 ≤ 1 + Real.log B := by linarith [Real.log_nonneg (show 1 ≤ B by linarith)]
  have hconst : (A ^ 2)⁻¹ * (20 * A) ≤ 1 := by
    field_simp [hA0.ne']
    linarith only [hA]
  have hfinalLog : B ^ 2 * U ^ (-1 / 4 : ℝ) * (1 + Real.log B) ≤ B := calc
    _ = B * ((B * U ^ (-1 / 4 : ℝ)) * (1 + Real.log B)) := by ring
    _ ≤ B * ((A ^ 2)⁻¹ * (20 * A)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hBkap hlog hlogB0 (by positivity)) (by linarith)
    _ ≤ B := by simpa using mul_le_mul_of_nonneg_left hconst (show 0 ≤ B by linarith)
  have hratio : X / U ≤ A⁻¹ := by
    dsimp only [U, A]
    calc
      _ = X ^ ((1 : ℝ) - (2 - b)) := by rw [Real.rpow_sub hx 1 (2 - b), Real.rpow_one]
      _ ≤ _ := by
        rw [← Real.rpow_neg hx.le]
        apply Real.rpow_le_rpow_of_exponent_le hx1
        rcases hb with rfl | rfl <;> norm_num
  have hXU : X ≤ U / 1000 :=
    calc
      X ≤ (1 / 1000 : ℝ) * U := (div_le_iff₀ hU0).mp (hratio.trans hinv)
      _ = U / 1000 := by ring
  exact ⟨hB, hU, hUP, hHW, hsmall, hfinalLog, hXU⟩

private theorem first_threshold_range {X P U p : ℝ} (hX : 1000 ≤ X)
    (hP : 0 < P) (hU : 100 ≤ U) (hXU : X ≤ U / 1000) (hPU : U * P = X ^ 2)
    (hp : X + P ≤ p) (hp' : p ≤ X + 2 * P) :
    U / 2 ≤ threshold X p ∧ threshold X p ≤ 101 * U / 100 := by
  have hX0 : 0 < X := by linarith
  have hU0 : 0 < U := by linarith
  have hd : 0 < p - X := by linarith
  have hlo : U / 2 ≤ (X * (X + 1)) / (p - X) := by
    apply (le_div_iff₀ hd).2
    calc
      _ ≤ (U / 2) * (2 * P) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = X ^ 2 := by rw [← hPU]; ring
      _ ≤ _ := by nlinarith
  have hpost : X * (X + 1) / (p - X) ≤ U * (1 + 1 / X) := by
    calc
      _ ≤ X * (X + 1) / P := div_le_div_of_nonneg_left (by positivity) hP (by linarith)
      _ = _ := by
        apply (div_eq_iff hP.ne').2
        rw [show (U * (1 + 1 / X)) * P = (U * P) * (1 + 1 / X) by ring, hPU]
        field_simp [hX0.ne']
  have hInv : 1 / X ≤ (1 / 1000 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hX
  have hh := mul_le_mul_of_nonneg_left
    (show 1 + 1 / X ≤ (1001 / 1000 : ℝ) by linarith) hU0.le
  unfold threshold
  constructor <;> linarith

/-- (DC4) at both original outer exponents and the original cutoff.
The only geometric overlap input is the distance between the second thresholds. -/
theorem dc4 (P : Finset ℤ) (rows : ℤ → ℤ → Finset (ℤ × ℤ)) {X b : ℝ}
    (hX : (10 : ℝ) ^ 500 ≤ X) (hb : b = 3 / 8 ∨ b = 8 / 15)
    (hP : ∀ p ∈ P, X + X ^ b ≤ (p : ℝ) ∧ (p : ℝ) ≤ X + 2 * X ^ b)
    (hrows : ∀ p ∈ P, ∀ q ∈ P, ∀ z ∈ rows p q,
      (threshold X p + threshold X p ^ (3 / 8 : ℝ) ≤ (z.1 : ℝ) ∧
        (z.1 : ℝ) ≤ threshold X p + 2 * threshold X p ^ (3 / 8 : ℝ)) ∧
      (threshold X q + threshold X q ^ (3 / 8 : ℝ) ≤ (z.2 : ℝ) ∧
        (z.2 : ℝ) ≤ threshold X q + 2 * threshold X q ^ (3 / 8 : ℝ)) ∧
      |threshold (threshold X p) z.1 - threshold (threshold X q) z.2| ≤ X ^ (2 - b)) :
    (∑ p ∈ P, ∑ q ∈ P, ((rows p q).card : ℝ)) ≤
      100000000 * X ^ (3 * b / 2) * (X ^ (2 - b)) ^ (3 / 8 : ℝ) := by
  let B := X ^ (b / 2)
  let U := X ^ (2 - b)
  have hX1 : 1000 ≤ X := thousand_le hX
  have hx : 0 < X := by linarith only [hX1]
  obtain ⟨hB, hU, hUP, hH, hsmall, hlog, hXU⟩ := dc_scales hX hb
  have hPpow : B ^ 2 = X ^ b := by
    dsimp only [B]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    congr 1
    push_cast
    ring
  have hPB : ∀ p ∈ P, X + B ^ 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ X + 2 * B ^ 2 := by
    simpa only [hPpow] using hP
  have hYY (p : ℤ) (hp : p ∈ P) :
      U / 2 ≤ threshold X p ∧ threshold X p ≤ 101 * U / 100 :=
    first_threshold_range hX1 (by positivity) hU hXU hUP (hPB p hp).1 (hPB p hp).2
  have bound := collision_bound P rows (B := B) (U := U) hB hU
    (by rw [hUP]; nlinarith only [hx.le]) hH hsmall hlog hPB hYY hrows
  have hexp : B ^ 2 * B = X ^ (3 * b / 2) := by
    rw [hPpow]
    dsimp only [B]
    rw [← Real.rpow_add hx]
    congr 1
    ring
  rw [hexp] at bound
  exact bound

noncomputable def testInterval (X b start : ℝ) : Set ℝ :=
  Set.Icc start (start + (((X ^ (2 - b)) ^ (13 / 8 : ℝ)) ^ (3 / 8 : ℝ)) / 100)

noncomputable def intervalRows (X b : ℝ) (labels : ℤ → Finset ℤ)
    (start : ℤ → ℤ → ℝ) (p q : ℤ) : Finset (ℤ × ℤ) := by
  classical
  exact ((labels p).product (labels q)).filter fun z =>
    (testInterval X b (start p z.1) ∩ testInterval X b (start q z.2)).Nonempty

/-- The ordered count for the actual closed intervals of length `V^t/100`.
Distinct labels may have the same threshold or the same interval. -/
theorem dc4_intervals (P : Finset ℤ) (labels : ℤ → Finset ℤ)
    (start : ℤ → ℤ → ℝ) {X b : ℝ}
    (hX : (10 : ℝ) ^ 500 ≤ X) (hb : b = 3 / 8 ∨ b = 8 / 15)
    (hP : ∀ p ∈ P, X + X ^ b ≤ (p : ℝ) ∧ (p : ℝ) ≤ X + 2 * X ^ b)
    (hinner : ∀ p ∈ P, ∀ v ∈ labels p,
      threshold X p + threshold X p ^ (3 / 8 : ℝ) ≤ (v : ℝ) ∧
      (v : ℝ) ≤ threshold X p + 2 * threshold X p ^ (3 / 8 : ℝ))
    (hplacement : ∀ p ∈ P, ∀ q ∈ P, ∀ v ∈ labels p, ∀ w ∈ labels q,
      (testInterval X b (start p v) ∩ testInterval X b (start q w)).Nonempty →
        |threshold (threshold X p) v - threshold (threshold X q) w| ≤ X ^ (2 - b)) :
    (∑ p ∈ P, ∑ q ∈ P, ((intervalRows X b labels start p q).card : ℝ)) ≤
      100000000 * X ^ (3 * b / 2) * (X ^ (2 - b)) ^ (3 / 8 : ℝ) := by
  classical
  apply dc4 P (intervalRows X b labels start) hX hb hP
  intro p hp q hq z hz
  obtain ⟨hprod, hinter⟩ := mem_filter.mp hz
  obtain ⟨hv, hw⟩ := mem_product.mp hprod
  exact ⟨hinner p hp z.1 hv, hinner q hq z.2 hw, hplacement p hp q hq z.1 hv z.2 hw hinter⟩

#print axioms sum_rows_le
#print axioms finite_slope_lower
#print axioms collision_bound
#print axioms dc4
#print axioms dc4_intervals

end DeficientCollision
