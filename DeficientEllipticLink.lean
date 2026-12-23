module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

/-!
Verification of an affine addition trace for a short Weierstrass curve.
Each supplied inverse is checked modulo the original modulus, so the trace
can be replayed over every prime field obtained by reduction.
-/

namespace DeficientEllipticLink

open WeierstrassCurve
open WeierstrassCurve.Affine

abbrev XY (R : Type*) := R × R

def short {R : Type*} [CommRing R] (a b : R) : WeierstrassCurve.Affine R :=
  ⟨0, 0, 0, a, b⟩

theorem short_discriminant {R : Type*} [CommRing R] (a b : R) :
    (short a b).Δ = -16 * (4 * a^3 + 27 * b^2) := by
  simp only [short, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem short_equation {R : Type*} [CommRing R] {a b x y : R} :
    (short a b).Equation x y ↔ y^2 = x^3 + a*x + b := by
  simp only [equation_iff, short, zero_mul, add_zero]

private theorem short_negY {R : Type*} [CommRing R] (a b x y : R) :
    (short a b).negY x y = -y := by
  simp [short, WeierstrassCurve.Affine.negY]

structure Step where
  double : Bool
  inverse : ℕ
  outX : ℕ
  outY : ℕ

def Step.result {R : Type*} [CommRing R] (s : Step) : XY R :=
  (s.outX, s.outY)

def stepDen {R : Type*} [CommRing R] (base p : XY R) (step : Step) : R :=
  if step.double then 2 * p.2 else p.1 - base.1

def stepNum {R : Type*} [CommRing R] (a : R) (base p : XY R) (step : Step) : R :=
  if step.double then 3 * p.1^2 + a else p.2 - base.2

def nextXY {R : Type*} [CommRing R] (a : R) (base p : XY R) (step : Step) : XY R :=
  let l := stepNum a base p step * (step.inverse : R)
  let x := l^2 - p.1 - (if step.double then p.1 else base.1)
  (x, l * (p.1 - x) - p.2)

def nextCount (k : ℕ) (step : Step) : ℕ :=
  if step.double then k+k else k+1

def replay {R : Type*} [CommRing R] [DecidableEq R] (a : R) (base : XY R)
    (k : ℕ) (p : XY R) : List Step → Option (ℕ × XY R)
  | [] => some (k,p)
  | s :: ss =>
      if stepDen base p s * (s.inverse : R) = 1 ∧ nextXY a base p s = s.result then
        replay a base (nextCount k s) s.result ss
      else none

theorem replay_append {R : Type*} [CommRing R] [DecidableEq R] (a : R) (base : XY R)
    (k : ℕ) (p : XY R) (ss tt : List Step) :
    replay a base k p (ss ++ tt) =
      (replay a base k p ss).bind (fun (j,v) => replay a base j v tt) := by
  induction ss generalizing k p with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.cons_append, replay]
    split <;> simp [*, Option.bind]

theorem replay_compose {R : Type*} [CommRing R] [DecidableEq R]
    {a : R} {base p middle finish : XY R} {k m j : ℕ} {ss tt : List Step}
    (h₁ : replay a base k p ss = some (m,middle))
    (h₂ : replay a base m middle tt = some (j,finish)) :
    replay a base k p (ss ++ tt) = some (j,finish) := by
  rw [replay_append, h₁]
  exact h₂

def coords {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} :
    W.Point → Option (XY F)
  | .zero => none
  | .some x y _ => some (x,y)

private theorem coords_sum {F : Type*} [Field F] [DecidableEq F] {a b : F}
    {x₁ x₂ y₁ y₂ l : F}
    {h₁ : (short a b).Nonsingular x₁ y₁} {h₂ : (short a b).Nonsingular x₂ y₂}
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (short a b).negY x₂ y₂))
    (hl : (short a b).slope x₁ x₂ y₁ y₂ = l) :
    coords (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) =
      some (l^2-x₁-x₂, l*(x₁-(l^2-x₁-x₂))-y₁) := by
  rw [Point.add_some hxy]
  simp only [coords]
  rw [hl]
  simp only [addX, addY, short, negAddY, WeierstrassCurve.Affine.negY,
    zero_mul, add_zero, sub_zero, Option.some.injEq, Prod.mk.injEq]
  constructor
  · trivial
  · ring

private theorem residue_step {R F : Type*} [CommRing R] [Field F] [DecidableEq F]
    (f : R →+* F) (a : R) (b : F) (base p : XY R)
    (Q P : (short (f a) b).Point) (s : Step)
    (hbase : coords Q = some (f base.1, f base.2))
    (hp : coords P = some (f p.1, f p.2))
    (hinv : stepDen base p s * (s.inverse : R) = 1) :
    coords (if s.double then P+P else P+Q) =
      some (f (nextXY a base p s).1, f (nextXY a base p s).2) := by
  cases P with
  | zero => simp [coords] at hp
  | some x y h =>
    simp only [coords, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl,rfl⟩ := hp
    cases Q with
    | zero => simp [coords] at hbase
    | some u v hq =>
      simp only [coords, Option.some.injEq, Prod.mk.injEq] at hbase
      obtain ⟨rfl,rfl⟩ := hbase
      have hh := congrArg f hinv
      by_cases hs : s.double = true
      · simp only [stepDen, hs, if_true, map_mul, map_one, map_ofNat, map_natCast] at hh
        have hn : (2 : F)*f p.2 ≠ 0 := by
          intro h0
          rw [h0, zero_mul] at hh
          exact zero_ne_one hh
        have hy : f p.2 ≠ (short (f a) b).negY (f p.1) (f p.2) := by
          rw [short_negY]
          intro hy
          apply hn
          linear_combination hy
        have hi : (s.inverse : F) = 1 / (2*f p.2) := by
          apply (eq_div_iff hn).2
          simpa only [mul_comm] using hh
        have hl : (short (f a) b).slope (f p.1) (f p.1) (f p.2) (f p.2) =
            (3*(f p.1)^2+f a)*(s.inverse : F) := by
          rw [slope_of_Y_ne rfl hy, hi, short_negY]
          simp only [short, mul_zero, add_zero, zero_mul, sub_zero, div_eq_mul_inv, one_mul]
          rw [show f p.2 - -f p.2 = 2*f p.2 by ring]
        simpa only [hs, if_true, nextXY, stepNum, map_mul, map_sub, map_pow, map_add,
          map_ofNat, map_natCast] using
          (coords_sum (h₁ := h) (h₂ := h) (fun hxy => hy hxy.2) hl)
      · have hb : s.double = false := Bool.eq_false_iff.mpr hs
        simp only [stepDen, hb, Bool.false_eq_true, if_false, map_mul, map_one, map_sub,
          map_natCast] at hh
        have hx : f p.1 ≠ f base.1 := by
          intro h0
          rw [h0, sub_self, zero_mul] at hh
          exact zero_ne_one hh
        have hi : (s.inverse : F) = 1 / (f p.1-f base.1) := by
          apply (eq_div_iff (sub_ne_zero.mpr hx)).2
          simpa only [mul_comm] using hh
        have hl : (short (f a) b).slope (f p.1) (f base.1) (f p.2) (f base.2) =
            (f p.2-f base.2)*(s.inverse : F) := by
          rw [slope_of_X_ne hx, hi, div_eq_mul_inv, one_div]
        simpa only [hb, Bool.false_eq_true, if_false, nextXY, stepNum, map_mul, map_sub,
          map_pow, map_natCast] using
          (coords_sum (h₁ := h) (h₂ := hq) (fun hxy => hx hxy.1) hl)

theorem replay_sound {R F : Type*} [CommRing R] [DecidableEq R] [Field F] [DecidableEq F]
    (f : R →+* F) (a : R) (b : F) (base p : XY R)
    (Q : (short (f a) b).Point) (k j : ℕ) (v : XY R) (ss : List Step)
    (hbase : coords Q = some (f base.1, f base.2))
    (hp : coords (k • Q) = some (f p.1, f p.2))
    (h : replay a base k p ss = some (j,v)) :
    coords (j • Q) = some (f v.1, f v.2) := by
  induction ss generalizing p k with
  | nil =>
    simp only [replay, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact hp
  | cons s ss ih =>
    simp only [replay] at h
    split at h
    next hinv =>
      apply ih s.result (nextCount k s) _ h
      have hs := residue_step f a b base p Q (k • Q) s hbase hp hinv.1
      rw [hinv.2] at hs
      cases hb : s.double <;>
        simpa only [hb, Bool.false_eq_true, if_false, if_true, nextCount, add_nsmul,
          one_nsmul] using hs
    next => contradiction

theorem coords_nonzero {F : Type*} [Field F] {W : WeierstrassCurve.Affine F}
    {P : W.Point} {v : XY F} (h : coords P = some v) : P ≠ 0 := by
  rintro rfl
  cases h

theorem coords_add_inverse {F : Type*} [Field F] [DecidableEq F] {a b : F}
    {P Q : (short a b).Point} {x y : F}
    (hP : coords P = some (x,-y)) (hQ : coords Q = some (x,y)) : P+Q = 0 := by
  cases P with
  | zero => cases hP
  | some xp yp hp =>
    cases Q with
    | zero => cases hQ
    | some xq yq hq =>
      simp only [coords, Option.some.injEq, Prod.mk.injEq] at hP hQ
      obtain ⟨rfl,rfl⟩ := hP
      obtain ⟨rfl,rfl⟩ := hQ
      exact Point.add_of_Y_eq rfl (by simp only [short_negY])

section PointCount

variable {r : ℕ} [Fact r.Prime]

def pointKey (a b : ZMod r) :
    (short a b).Point → Option (ZMod r × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (y.val ≤ (-y).val))

theorem pointKey_injective (a b : ZMod r) : Function.Injective (pointKey a b) := by
  rintro (_ | ⟨x₁,y₁,h₁⟩) (_ | ⟨x₂,y₂,h₂⟩) h
  · rfl
  · cases h
  · cases h
  simp only [pointKey, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, hb⟩ := h
  rcases Y_eq_of_X_eq h₁.1 h₂.1 rfl with he | he
  · subst y₂
    rfl
  · rw [short_negY] at he
    subst y₁
    simp only [neg_neg] at hb
    have hval : (-y₂).val = y₂.val := by
      by_cases hle : (-y₂).val ≤ y₂.val
      · exact le_antisymm hle (by simpa [hle] using hb.symm)
      · have hge : y₂.val ≤ (-y₂).val := le_of_lt (lt_of_not_ge hle)
        simp [hle, hge] at hb
    simpa only [Point.some.injEq, true_and] using ZMod.val_injective r hval

theorem point_card (a b : ZMod r) : Nat.card (short a b).Point ≤ 2*r+1 := by
  calc
    Nat.card (short a b).Point ≤ Nat.card (Option (ZMod r × Bool)) :=
      Nat.card_le_card_of_injective (pointKey a b) (pointKey_injective a b)
    _ = 2*r+1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod,
        ZMod.card, Fintype.card_bool]
      omega

theorem child_le_point_card {q : ℕ} (hq : q.Prime) {a b : ZMod r}
    {P : (short a b).Point} (h0 : P ≠ 0) (hkill : q • P = 0) : q ≤ 2*r+1 := by
  have hd : addOrderOf P ∣ q := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hkill
  have horder : addOrderOf P = q := by
    rcases hq.eq_one_or_self_of_dvd _ hd with h1 | hq'
    · exact (h0 (AddMonoid.addOrderOf_eq_one_iff.mp h1)).elim
    · exact hq'
  let _ : Finite (short a b).Point := Finite.of_injective _ (pointKey_injective a b)
  rw [← horder]
  exact (addOrderOf_le_card : addOrderOf P ≤ Nat.card (short a b).Point).trans (point_card a b)

end PointCount

#print axioms replay_sound
#print axioms child_le_point_card

end DeficientEllipticLink
