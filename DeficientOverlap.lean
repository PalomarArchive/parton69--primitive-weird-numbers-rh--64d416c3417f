/- Adapted for standalone verification of RH470. Only the imports were changed. -/
module

public import Mathlib.Tactic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.FactorisationProperties
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

@[expose] public section

/-!
The reciprocal and finite integer-spacing steps in (DC3)–(DC4).
The first-generation threshold convention comes from
WeirdAlternatingDeficientChains.threshold in the Cloud archive.
-/

namespace DeficientOverlap

open Finset

noncomputable def threshold (x p : ℝ) : ℝ :=
  x + x * (x + 1) / (p - x)

noncomputable def slope (y y' : ℝ) : ℝ :=
  y' * (y' + 1) / (y * (y + 1))

theorem reciprocal_subtraction {y y' v v' : ℝ}
    (hy : 0 < y) (hv : y < v) (hv' : y' < v') :
    (v' - y') - slope y y' * (v - y) =
      (threshold y v - threshold y' v' - y + y') *
        (v - y) * (v' - y') / (y * (y + 1)) := by
  have hn : y + 1 ≠ 0 := by positivity
  unfold threshold slope
  field_simp [hy.ne', hn, (sub_pos.mpr hv).ne', (sub_pos.mpr hv').ne']
  ring

/-- The reciprocal collision estimate retains the real threshold. Its
constant 72 is inside the allowance 200 in (DC3). -/
theorem reciprocal_overlap_bound {u w y y' v v' : ℝ} (hu : 0 < u)
    (hyu : u / 2 ≤ y) (hv : y < v) (hv' : y' < v')
    (hy : |y - y'| ≤ u) (hz : |threshold y v - threshold y' v'| ≤ u)
    (hw : v - y ≤ 3 * w) (hw' : v' - y' ≤ 3 * w) :
    |(v' - y') - slope y y' * (v - y)| ≤ 72 * w ^ 2 / u := by
  have ypos : 0 < y := by linarith
  have vpos := sub_pos.mpr hv
  have vpos' := sub_pos.mpr hv'
  have wpos : 0 < w := by linarith
  have hd : |threshold y v - threshold y' v' - y + y'| ≤ 2 * u := by
    rcases abs_le.mp hz with ⟨hl, hh⟩
    rcases abs_le.mp hy with ⟨gl, gh⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hden : u ^ 2 / 4 ≤ y * (y + 1) := by
    have hp := mul_le_mul hyu hyu (show 0 ≤ u / 2 by positivity) ypos.le
    nlinarith only [hp, ypos.le]
  rw [reciprocal_subtraction ypos hv hv', abs_div, abs_mul, abs_mul,
    abs_of_pos vpos, abs_of_pos vpos',
    abs_of_pos (show 0 < y * (y + 1) by positivity)]
  apply (div_le_div_iff₀ (by positivity) hu).2
  have hnum :
      |threshold y v - threshold y' v' - y + y'| * (v - y) * (v' - y')
        ≤ 18 * u * w ^ 2 := by
    calc
      _ ≤ (2 * u) * (3 * w) * (3 * w) :=
        mul_le_mul (mul_le_mul hd hw vpos.le (by positivity)) hw'
          vpos'.le (by positivity)
      _ = _ := by ring
  calc
    _ ≤ (18 * u * w ^ 2) * u := mul_le_mul_of_nonneg_right hnum hu.le
    _ = (72 * w ^ 2) * (u ^ 2 / 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

theorem floor_at_least_half {x : ℝ} (hx : 2 ≤ x) :
    x / 2 ≤ (⌊x⌋ : ℝ) := by
  have h := Int.lt_floor_add_one x
  linarith

/-- A uniform real interval containing a finite set with gaps at least g
contains at most one label plus its length divided by g. -/
theorem spacing_card_le (s : Finset ℤ) {g : ℝ} (hg : 0 < g) :
    ∀ {l u : ℝ}, l ≤ u →
      (∀ a ∈ s, l ≤ (a : ℝ) ∧ (a : ℝ) ≤ u) →
      (∀ a ∈ s, ∀ b ∈ s, a < b → g ≤ (b : ℝ) - (a : ℝ)) →
      (s.card : ℝ) ≤ 1 + (u - l) / g := by
  induction s using Finset.induction_on_max with
  | empty =>
      intro l u hlu _ _
      simp only [card_empty, Nat.cast_zero]
      have hp := div_nonneg (sub_nonneg.mpr hlu) hg.le
      linarith
  | insert a s hmax ih =>
      intro l u hlu hbox hsep
      have ha := hbox a (mem_insert_self _ _)
      have hnot : a ∉ s := fun hs => (lt_irrefl a) (hmax a hs)
      rw [card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
      by_cases hempty : s = ∅
      · subst s
        simp only [card_empty, Nat.cast_zero, zero_add]
        have hp := div_nonneg (sub_nonneg.mpr hlu) hg.le
        linarith
      · have box' : ∀ x ∈ s, l ≤ (x : ℝ) ∧ (x : ℝ) ≤ (a : ℝ) - g := by
          intro x hx
          refine ⟨(hbox x (mem_insert_of_mem hx)).1, ?_⟩
          have hs := hsep x (mem_insert_of_mem hx) a (mem_insert_self _ _) (hmax x hx)
          linarith
        have hleft : l ≤ (a : ℝ) - g := by
          obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
          exact (box' x hx).1.trans (box' x hx).2
        have hb := ih hleft box' (fun x hx y hy => hsep x (mem_insert_of_mem hx)
          y (mem_insert_of_mem hy))
        have hb' : (s.card : ℝ) * g ≤ (a : ℝ) - l := by
          have hmul := (le_div_iff₀ hg).mp
            (show (s.card : ℝ) - 1 ≤ ((a : ℝ) - g - l) / g by linarith)
          nlinarith only [hmul]
        have hlast : (a : ℝ) - l ≤ u - l := by linarith [ha.2]
        have h := (le_div_iff₀ hg).mpr (hb'.trans hlast)
        linarith

/-- Two approximations on the same affine strip determine an integer relation
between their two actual integer differences. -/
theorem affine_difference {lambda beta eps : ℝ} {a a' b b' : ℤ}
    (ha : |(b : ℝ) - lambda * (a : ℝ) - beta| ≤ eps)
    (ha' : |(b' : ℝ) - lambda * (a' : ℝ) - beta| ≤ eps) :
    |((a' - a : ℤ) : ℝ) * lambda - ((b' - b : ℤ) : ℝ)| ≤ 2 * eps := by
  rcases abs_le.mp ha with ⟨haL, haU⟩
  rcases abs_le.mp ha' with ⟨ha'L, ha'U⟩
  push_cast
  apply abs_le.mpr
  constructor <;> linarith

theorem affine_fiber_unique {lambda beta eps : ℝ} {a b b' : ℤ}
    (he : eps < 1 / 2)
    (ha : |(b : ℝ) - lambda * (a : ℝ) - beta| ≤ eps)
    (ha' : |(b' : ℝ) - lambda * (a : ℝ) - beta| ≤ eps) :
    b = b' := by
  have h := abs_le.mp (affine_difference ha ha')
  simp only [sub_self, Int.cast_zero, zero_mul, zero_sub, Int.cast_sub] at h
  have hlo : (b : ℝ) - (b' : ℝ) > -1 := by linarith [h.1]
  have hhi : (b : ℝ) - (b' : ℝ) < 1 := by linarith [h.2]
  have hlo' : (-1 : ℤ) < b - b' := by exact_mod_cast hlo
  have hhi' : (b - b' : ℤ) < 1 := by exact_mod_cast hhi
  omega

theorem separation_by_least_label {lambda beta eps : ℝ} {h a a' b b' : ℤ}
    (hno : ∀ j k : ℤ, 0 < j → j < h →
      2 * eps < |(j : ℝ) * lambda - (k : ℝ)|)
    (ha : |(b : ℝ) - lambda * (a : ℝ) - beta| ≤ eps)
    (ha' : |(b' : ℝ) - lambda * (a' : ℝ) - beta| ≤ eps)
    (hlt : a < a') :
    h ≤ a' - a := by
  by_contra! hsmall
  have habs := affine_difference ha ha'
  exact (not_lt_of_ge habs) (hno (a' - a) (b' - b) (by omega) hsmall)

/-- The first coordinate counts actual pairs, because the second integer
coordinate is unique at tolerance below one half. -/
theorem affine_strip_card_le (s : Finset (ℤ × ℤ)) {lambda beta eps l u : ℝ} {h : ℤ}
    (hh : 0 < h) (he : eps < 1 / 2) (hlu : l ≤ u)
    (hno : ∀ j k : ℤ, 0 < j → j < h →
      2 * eps < |(j : ℝ) * lambda - (k : ℝ)|)
    (hbox : ∀ z ∈ s, l ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ u)
    (hstrip : ∀ z ∈ s, |(z.2 : ℝ) - lambda * (z.1 : ℝ) - beta| ≤ eps) :
    (s.card : ℝ) ≤ 1 + (u - l) / (h : ℝ) := by
  have hc : (s.image Prod.fst).card = s.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy heq
    apply Prod.ext heq
    have h1 := hstrip x hx
    have h2 := hstrip y hy
    rw [← heq] at h2
    exact affine_fiber_unique he h1 h2
  rw [← hc]
  apply spacing_card_le _ (by exact_mod_cast hh) hlu
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    exact hbox z hz
  · intro x hx y hy hxy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    have hgap := separation_by_least_label hno (hstrip z hz) (hstrip w hw) hxy
    exact_mod_cast hgap

/-- Count integer labels in one inverse cell of an increasing map with a
positive lower slope. A decreasing map reduces to this by negation. -/
theorem inverse_cell_card_le (s : Finset ℤ) (f : ℤ → ℝ)
    {m h eps target : ℝ} (hm : 0 < m) (hh : 0 < h) (he : 0 ≤ eps)
    (hslope : ∀ a ∈ s, ∀ b ∈ s, a < b →
      m * ((b : ℝ) - (a : ℝ)) ≤ f b - f a)
    (hcell : ∀ a ∈ s, |h * f a - target| ≤ eps) :
    (s.card : ℝ) ≤ 1 + 2 * eps / (h * m) := by
  by_cases hempty : s = ∅
  · subst s
    simp only [card_empty, Nat.cast_zero]
    have hn : 0 ≤ 2 * eps / (h * m) := by positivity
    linarith
  have hs : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
  let lo := s.min' hs
  let hi := s.max' hs
  have hlo : lo ∈ s := Finset.min'_mem s hs
  have hhi : hi ∈ s := Finset.max'_mem s hs
  have horder : lo ≤ hi := Finset.min'_le s hi hhi
  have hspan : (hi : ℝ) - (lo : ℝ) ≤ 2 * eps / (h * m) := by
    apply (le_div_iff₀ (mul_pos hh hm)).2
    rcases lt_or_eq_of_le horder with hlt | heq
    · have htemp := mul_le_mul_of_nonneg_left (hslope lo hlo hi hhi hlt) hh.le
      have h1 := (abs_le.mp (hcell lo hlo)).1
      have h2 := (abs_le.mp (hcell hi hhi)).2
      nlinarith only [htemp, h1, h2]
    · rw [heq, sub_self, zero_mul]
      positivity
  have hbound := spacing_card_le s (g := 1) (by norm_num)
    (show (lo : ℝ) ≤ (hi : ℝ) by exact_mod_cast horder)
    (fun x hx => ⟨by exact_mod_cast Finset.min'_le s x hx,
                    by exact_mod_cast Finset.le_max' s x hx⟩)
    (fun x _ y _ hxy => by exact_mod_cast (show (1 : ℤ) ≤ y - x by omega))
  rw [div_one] at hbound
  linarith

#print axioms reciprocal_subtraction
#print axioms reciprocal_overlap_bound
#print axioms floor_at_least_half
#print axioms spacing_card_le
#print axioms affine_fiber_unique
#print axioms separation_by_least_label
#print axioms affine_strip_card_le
#print axioms inverse_cell_card_le

end DeficientOverlap
