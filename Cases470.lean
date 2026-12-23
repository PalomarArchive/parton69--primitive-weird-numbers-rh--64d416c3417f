module

public import Tune470
public import DeficientCountedVariance

@[expose] public section

/-! The small lengths and two adjusted final prime choices. The products U
retain all primes above the core, V omits p1, and W omits p1 and p5. -/
namespace Finite470
open WeirdPrefixWindows DeficientPrefix DeficientLiteralEntrance
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

abbrev U0 : ℕ := 36979
abbrev F0 : ℕ := 16383
abbrev V1 : ℕ := 36979
abbrev G1 : ℕ := 16383
theorem data0 : Data M0 S0 99689 4 := core

abbrev M1 : ℕ := M0 * p1
abbrev S1 : ℕ := S0 * (p1+1)
abbrev U1 : ℕ := p1 * U0
abbrev F1 : ℕ := S0 + p1 * F0
theorem data1 : Data M1 S1 p1 5 := data0.step p1_prime (by decide)
theorem cut1 : divisorPrefix M1 U1 ≤ F1 := mul_cut data0 p1_prime cut0
theorem aux1 : divisorPrefix M1 V1 ≤ G1 :=
  (prefix_unchanged data0.pos p1_prime (by decide : 36979 ≤ p1)).le.trans cut0

theorem k6 : Result 6 :=
  data1.finish (by decide) cut1 prime1550817487524135064839857939415041
    (by decide) (by decide) (by decide) (by decide)

abbrev M2 : ℕ := M1 * p2
abbrev S2 : ℕ := S1 * (p2+1)
abbrev U2 : ℕ := p2 * U1
abbrev F2 : ℕ := S1 + p2 * F1
theorem data2 : Data M2 S2 p2 6 := data1.step p2_prime (by decide)
theorem cut2 : divisorPrefix M2 U2 ≤ F2 := mul_cut data1 p2_prime cut1
abbrev V2 : ℕ := p2 * V1
abbrev G2 : ℕ := S1 + p2 * G1
theorem aux2 : divisorPrefix M2 V2 ≤ G2 := mul_cut data1 p2_prime aux1

theorem k7 (hv : Bound) : Result 7 :=
  direct hv data2 (d:=16384) (by decide) (by decide) cut2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

abbrev M3 : ℕ := M2 * p3
abbrev S3 : ℕ := S2 * (p3+1)
abbrev U3 : ℕ := p3 * U2
abbrev F3 : ℕ := S2 + p3 * F2
theorem data3 : Data M3 S3 p3 7 := data2.step p3_prime (by decide)
theorem cut3 : divisorPrefix M3 U3 ≤ F3 := mul_cut data2 p3_prime cut2
abbrev V3 : ℕ := p3 * V2
abbrev G3 : ℕ := S2 + p3 * G2
theorem aux3 : divisorPrefix M3 V3 ≤ G3 := mul_cut data2 p3_prime aux2

theorem k8 (hv : Bound) : Result 8 :=
  direct hv data3 (d:=5685248) (by decide) (by decide) cut3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

abbrev M4 : ℕ := M3 * p4
abbrev S4 : ℕ := S3 * (p4+1)
abbrev U4 : ℕ := p4 * U3
abbrev F4 : ℕ := S3 + p4 * F3
theorem data4 : Data M4 S4 p4 8 := data3.step p4_prime (by decide)
theorem cut4 : divisorPrefix M4 U4 ≤ F4 := mul_cut data3 p4_prime cut3
abbrev V4 : ℕ := p4 * V3
abbrev G4 : ℕ := S3 + p4 * G3
theorem aux4 : divisorPrefix M4 V4 ≤ G4 := mul_cut data3 p4_prime aux3

theorem k9 (hv : Bound) : Result 9 :=
  direct hv data4 (d:=29966336) (by decide) (by decide) cut4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

abbrev M5 : ℕ := M4 * p5
abbrev S5 : ℕ := S4 * (p5+1)
abbrev U5 : ℕ := p5 * U4
abbrev F5 : ℕ := S4 + p5 * F4
theorem data5 : Data M5 S5 p5 9 := data4.step p5_prime (by decide)
theorem cut5 : divisorPrefix M5 U5 ≤ F5 := mul_cut data4 p5_prime cut4
abbrev V5 : ℕ := p5 * V4
abbrev G5 : ℕ := S4 + p5 * G4
theorem aux5 : divisorPrefix M5 V5 ≤ G5 := mul_cut data4 p5_prime aux4

theorem k10 (hv : Bound) : Result 10 :=
  direct hv data5 (d:=26703478784) (by decide) (by decide) cut5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

abbrev D5 : ℕ := 26703478784
theorem k11 (hv : Bound) : Result 11 := by
  apply tuned hv data5 (d:=D5) (b:=p1) _ _ cut5 aux5 <;> decide

theorem k12 (hv : Bound) : Result 12 := by
  let T : ℕ := 10^236
  let B : ℕ := p1*p5
  obtain ⟨q,r,hq,hqp,_,hlarge,hqd,hr,he,hl,hh⟩ :=
    next hv data5 (d:=D5) (b:=T) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hq0 := hq.pos
  have hb : q ≤ 10^504 := by
    exact Nat.le_of_mul_le_mul_right (hqd.trans (by decide)) (by decide : 0 < D5)
  have hc : divisorPrefix M5 V4 ≤ G4 :=
    (prefix_unchanged data4.pos p5_prime (by decide : V4 ≤ p5)).le.trans aux4
  have hu := mul_cut data5 hq cut5
  have hw := mul_cut data5 hq hc
  have hl' : 10^500 ≤ T*q :=
    hlarge.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < T))
  have hs : S5*(q+1) ≤ 10^800*r := by
    have H : 101*(T*q) ≤ 100*10^800 :=
      (Nat.mul_le_mul_left 101 (Nat.mul_le_mul_left T hb)).trans (by decide)
    exact Nat.le_of_mul_le_mul_left
      (hh.trans (by simpa only [mul_assoc] using Nat.mul_le_mul_right r H)) (by decide)
  apply tuned hv (data5.step hq hqp) hr he hu hw (b:=B)
  · have h1 : 7*S5 < 10^15*U5 := by decide
    have h2 : 6 ≤ q := le_trans (by decide) hlarge
    linarith only [Nat.mul_lt_mul_of_pos_right h1 hq0,Nat.mul_le_mul_left S5 h2]
  · have h1 : 10^14*U5 < 2*S5 := by decide
    linarith only [Nat.mul_lt_mul_of_pos_right h1 hq0,Nat.zero_le S5]
  · exact (Nat.mul_le_mul_right r hl').trans hl
  · exact hs
  · exact (Nat.mul_le_mul_right r (Nat.le_mul_of_pos_left q (by decide : 0 < T))).trans hl
  · decide
  · have h : 10^20 * B^2 ≤ T*q :=
      le_trans (by decide) (Nat.mul_le_mul_left T hlarge)
    exact (Nat.mul_le_mul_right _ h).trans hl
  · have h : q*V4 ≤ T*q := by
      rw [mul_comm q]
      exact Nat.mul_le_mul_right q (by decide)
    exact (Nat.mul_le_mul_right _ h).trans hl
  · rw [show U5 = B*V4 by decide]; ac_rfl
  · have h1 : 100*F5 ≤ 44*U5 + U5/2 := by decide
    have h2 : 100*S5 ≤ (U5/3)*q :=
      le_trans (by decide) (Nat.mul_le_mul_left (U5/3) hlarge)
    have h3 : U5/2 + U5/3 ≤ U5 := by decide
    linarith only [Nat.mul_le_mul_left q h1,h2,Nat.mul_le_mul_left q h3]
  · have h1 : 100*G4 ≤ 45*V4 := by decide
    have h2 : 100*S5 ≤ V4*q :=
      le_trans (by decide) (Nat.mul_le_mul_left V4 hlarge)
    linarith only [Nat.mul_le_mul_left q h1,h2]

theorem finite_lengths (hv : Bound) (k : ℕ) (hl : 3 ≤ k) (hu : k < 13) : Result k := by
  interval_cases k
  · exact k3
  · exact k4
  · exact k5
  · exact k6
  · exact k7 hv
  · exact k8 hv
  · exact k9 hv
  · exact k10 hv
  · exact k11 hv
  · exact k12 hv
end Finite470
#print axioms Finite470.k6
#print axioms Finite470.finite_lengths
