module

public import DeficientSeedAssembly
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
For each n >= 8, construct the actual tuned list from one certified
five-prime entrance and the prime-only variance estimate.
-/

namespace DeficientTunedLists

open Finset DeficientPrefix DeficientCutBudgets DeficientOverlap DeficientContinuation
open DeficientEntrance DeficientExceptional DeficientTagged DeficientTagRatios
open DeficientChainGrowth DeficientSeedAssembly

structure FivePrimeEntrance (base : List ℕ) (X₀ : ℕ → ℝ) : Prop where
  length : base.length = 5
  ordinary : Prefix (oneBased base) X₀ 5
  logs : DeficientTagRatios.Entrance (oneBased base) X₀
  cost : DeficientCutBudgets.Entrance base
  seed : EntranceSeed base X₀

private theorem entrant_append {ps extra : List ℕ} {j : ℕ} (hj : j < ps.length) :
    entrant (ps ++ extra) j = entrant ps j :=
  List.getD_append ps extra 0 j hj

private theorem oneBased_append {ps extra : List ℕ} (hpos : 0 < ps.length)
    {i : ℕ} (hi : i ≤ ps.length) :
    oneBased (ps ++ extra) i = oneBased ps i :=
  entrant_append (by omega)

private theorem oneBased_append_last (ps : List ℕ) (p : ℕ) :
    oneBased (ps ++ [p]) (ps.length+1) = p := by
  simp [oneBased, entrant]

private theorem oneBased_append_eq_put (ps : List ℕ) (p : ℕ) (hpos : 0 < ps.length) :
    oneBased (ps ++ [p]) = put (oneBased ps) (ps.length+1) p := by
  funext i
  by_cases h : i=ps.length+1
  · subst i
    simpa [put] using oneBased_append_last ps p
  rw [put, if_neg h]
  by_cases hi : i ≤ ps.length
  · exact oneBased_append hpos hi
  unfold oneBased entrant
  have h₁ : ps.length ≤ i-1 := by omega
  have h₂ : (ps ++ [p]).length ≤ i-1 := by simp; omega
  rw [List.getD_eq_default _ 0 h₂, List.getD_eq_default _ 0 h₁]

private theorem threshold_before (X : ℕ → ℝ) {N p i : ℕ} (hi : i ≤ N) :
    putThreshold X N p i = X i := by
  simp only [putThreshold, put, if_neg (by omega : i ≠ N+1)]

private theorem threshold_at (X : ℕ → ℝ) (N p : ℕ) :
    putThreshold X N p (N+1) = threshold (X N) p := by
  simp [putThreshold, put]

private theorem prefix_append_ordinary {ps : List ℕ} {X : ℕ → ℝ} {N p : ℕ}
    (hN : 5 ≤ N) (hlen : ps.length=N) (hE : DeficientTagRatios.Entrance (oneBased ps) X)
    (hP : Prefix (oneBased ps) X N) (hp : p.Prime) (hw : InBand (X N) p (exponent (N+1))) :
    DeficientTagRatios.Entrance (oneBased (ps ++ [p])) (putThreshold X N p) ∧
      Prefix (oneBased (ps ++ [p])) (putThreshold X N p) (N+1) := by
  rw [oneBased_append_eq_put ps p (by omega), hlen]
  exact ⟨entrance_put (N := N) hE hN, prefix_put hP hp hw⟩

private theorem prefix_append_final {ps : List ℕ} {X : ℕ → ℝ} {N q : ℕ}
    (hN : 5 ≤ N) (hlen : ps.length=N) (hP : Prefix (oneBased ps) X N) :
    Prefix (oneBased (ps ++ [q])) (putThreshold X N q) N := by
  have hp (i : ℕ) (hi : i ≤ N) : oneBased (ps++[q]) i = oneBased ps i :=
    oneBased_append (by omega) (by omega)
  constructor
  · intro i hi h'
    rw [hp i h']
    exact hP.prime i hi h'
  · intro i hi h'
    rw [hp i h', threshold_before X (by omega : i-1 ≤ N), threshold_before X h']
    exact hP.step i hi h'

private theorem threshold_large {p : ℕ → ℕ} {X : ℕ → ℝ} {N : ℕ} (hN : 5 ≤ N)
    (hE : DeficientTagRatios.Entrance p X) (hP : Prefix p X N) : (10 : ℝ)^500 ≤ X N :=
  (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by decide : 500 ≤ (502 : ℕ))).trans
    (hE.1.le.trans (entrance_threshold_le hE hP hN (le_refl N)))

private theorem rich_successor {p : ℕ → ℕ} {X : ℕ → ℝ} {N : ℕ} (hN : 5 ≤ N)
    (hE : DeficientTagRatios.Entrance p X) (hP : Prefix p X N) (hChoice : N=5 ∨ Rich (X N))
    (hVar : RestrictedVariance202) :
    ∃ q : ℕ, q.Prime ∧ InBand (X N) q (exponent (N+1)) ∧ Rich (threshold (X N) q) := by
  have hX := threshold_large hN hE hP
  by_cases h : N=5
  · obtain ⟨q, hq, hw, _, hr⟩ := long_has_rich_child_of_restricted_variance hX hVar
    have hex : exponent (N+1) = DeficientEntrance.b := by simp [h, exponent]
    exact ⟨q, hq, by rw [hex]; exact hw, hr⟩
  · obtain ⟨q, hq, hw, _, hr⟩ := rich_has_rich_child_restricted hX hVar (hChoice.resolve_left h)
    have hex : exponent (N+1) = t := by simp [exponent, show N+1 ≠ 6 by omega]
    exact ⟨q, hq, by rw [hex]; exact hw, hr⟩

/-- At length five the entrance is retained verbatim. Each subsequent
prefix appends a genuine prime and has a rich last threshold. -/
theorem ordinary_lists_of_restricted_variance {base : List ℕ} {X₀ : ℕ → ℝ} (hBase : FivePrimeEntrance base X₀)
    (hVar : RestrictedVariance202) {N : ℕ} (hN : 5 ≤ N) :
    ∃ ps : List ℕ, ∃ X : ℕ → ℝ,
      ps.length=N ∧ (∃ extra, ps=base++extra) ∧ X 5=X₀ 5 ∧
      DeficientTagRatios.Entrance (oneBased ps) X ∧ Prefix (oneBased ps) X N ∧
      (N=5 ∨ Rich (X N)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    exact ⟨base, X₀, hBase.length, ⟨[], by simp⟩, rfl, hBase.logs, hBase.ordinary, Or.inl rfl⟩
  | succ N hN ih =>
    obtain ⟨ps, X, hlen, ⟨extra, hlist⟩, h5, hE, hP, hR⟩ := ih
    obtain ⟨q, hq, hw, hRich⟩ := rich_successor hN hE hP hR hVar
    obtain ⟨hE', hP'⟩ := prefix_append_ordinary hN hlen hE hP hq hw
    refine ⟨ps++[q], putThreshold X N q, by simp [hlen], ⟨extra++[q], ?_⟩, ?_, hE', hP', Or.inr ?_⟩
    · rw [hlist, List.append_assoc]
    · rw [threshold_before X hN, h5]
    · rw [threshold_at]
      exact hRich

private theorem first_count {p : ℕ → ℕ} {X : ℕ → ℝ} {N : ℕ} (hN : 5 ≤ N)
    (hE : DeficientTagRatios.Entrance p X) (hP : Prefix p X N) (hChoice : N=5 ∨ Rich (X N))
    (hVar : RestrictedVariance202) :
    (X N)^(exponent (N+1))/(20000*Real.log (X N)) ≤
      ((goodChildren (X N) (exponent (N+1))).card : ℝ) := by
  have hX := threshold_large hN hE hP
  have hSmall := size_on_prefix hE hP hN (le_rfl : N ≤ N)
  have hL : 0 < Real.log (X N) :=
    Real.log_pos ((by norm_num : (1 : ℝ) < 10^12).trans_le hSmall)
  have hpos : 0 < X N := (by positivity : 0 < (10 : ℝ)^12).trans_le hSmall
  by_cases h : N=5
  · have hb : exponent (N+1) = DeficientEntrance.b := by simp [h, exponent]
    rw [hb]
    exact (div_le_div_of_nonneg_left (Real.rpow_nonneg hpos.le _)
      (by positivity : 0 < 8 * Real.log (X N)) (by linarith only [hL])).trans
      (good_first_count_of_restricted_variance hX hVar)
  · rw [show exponent (N+1) = t by simp [exponent, show N+1 ≠ 6 by omega]]
    exact hChoice.resolve_left h

private theorem label_tag_append {ps extra : List ℕ} {N : ℕ} (hN : 5 ≤ N)
    (hlen : ps.length=N) (p v : ℤ) :
    labelTag (oneBased (ps++extra)) N p v = labelTag (oneBased ps) N p v := by
  rw [label_tag_product, label_tag_product]
  congr 1
  apply prod_congr rfl
  intro i hi
  rw [oneBased_append (by omega : 0 < ps.length) (by have := mem_range.mp hi; omega)]

theorem complete_prefix_of_restricted_variance {ps : List ℕ} {X : ℕ → ℝ} {N : ℕ} (hN : 5 ≤ N) (hlen : ps.length=N)
    (hE : DeficientTagRatios.Entrance (oneBased ps) X) (hP : Prefix (oneBased ps) X N)
    (hChoice : N=5 ∨ Rich (X N)) (hVar : RestrictedVariance202) :
    ∃ qs : List ℕ, ∃ Y : ℕ → ℝ,
      qs.length=N+3 ∧ (∃ extra, qs=ps++extra) ∧ Y 5=X 5 ∧
      DeficientTagRatios.Entrance (oneBased qs) Y ∧
      Prefix (oneBased qs) Y (qs.length-1) ∧ InFinalTarget qs Y ∧
      (oneBased qs qs.length).Prime ∧
      Y qs.length=threshold (Y (qs.length-1)) (oneBased qs qs.length) := by
  classical
  have hFirstCount := first_count hN hE hP hChoice hVar
  obtain ⟨p₁, hp₁, p₂, hp₂, q, hq, hT, _, _, _⟩ :=
    tagged_supply_of_prefix_restricted hE hP hN hVar hFirstCount
  have hsz := size_on_prefix hE hP hN (le_rfl : N ≤ N)
  have hX0 : 0 < X N := (by positivity : 0 < (10 : ℝ)^12).trans_le hsz
  obtain ⟨p, rfl, hp, hpl, hph⟩ := (mem_primeBand hX0).mp (Finset.mem_filter.mp hp₁).1
  have hY0 : 0 < threshold (X N) p :=
    (by unfold scaleU; positivity : 0 < scaleU (X N) (exponent (N+1))/2).trans_le
      (threshold_range hsz (exponent_cases (N+1)) hpl hph).1
  have hp₂' : p₂ ∈ primeBand (threshold (X N) p) t := by
    simpa only [secondPrimes, Int.cast_natCast] using hp₂
  obtain ⟨v, rfl, hv, hvl, hvh⟩ := (mem_primeBand hY0).mp hp₂'
  let ps₁ := ps++[p]
  let X₁ := putThreshold X N p
  let ps₂ := ps₁++[v]
  let X₂ := putThreshold X₁ (N+1) v
  let ps₃ := ps₂++[q]
  let X₃ := putThreshold X₂ (N+2) q
  have hlen₁ : ps₁.length=N+1 := by simp [ps₁, hlen]
  have hlen₂ : ps₂.length=N+2 := by simp [ps₂, hlen₁, Nat.add_assoc]
  have hlen₃ : ps₃.length=N+3 := by simp [ps₃, hlen₂, Nat.add_assoc]
  obtain ⟨hE₁, hP₁⟩ := prefix_append_ordinary hN hlen hE hP hp ⟨hpl, hph⟩
  have hw₂ : InBand (X₁ (N+1)) v (exponent (N+1+1)) := by
    rw [show X₁ (N+1)=threshold (X N) p from threshold_at X N p,
      show exponent (N+1+1)=t by simp [exponent, show N+1+1 ≠ 6 by omega]]
    exact ⟨hvl, hvh⟩
  obtain ⟨hE₂, hP₂⟩ := prefix_append_ordinary (by omega : 5 ≤ N+1) hlen₁ hE₁ hP₁ hv hw₂
  have hE₃ : DeficientTagRatios.Entrance (oneBased ps₃) X₃ := by
    rw [show ps₃ = ps₂++[q] from rfl, oneBased_append_eq_put ps₂ q (by omega), hlen₂]
    exact entrance_put (N := N+2) hE₂ (by omega)
  have hP₃ : Prefix (oneBased ps₃) X₃ (ps₃.length-1) := by
    rw [hlen₃, show N+3-1=N+2 by omega]
    exact prefix_append_final (by omega : 5 ≤ N+2) hlen₂ hP₂
  have hEntry₁ : oneBased ps₃ (N+1)=p := calc
    _ = oneBased ps₂ (N+1) := oneBased_append (by omega) (by omega)
    _ = oneBased ps₁ (N+1) := oneBased_append (by omega) (by omega)
    _ = _ := by
      have hh := oneBased_append_last ps p
      rwa [hlen] at hh
  have hEntry₂ : oneBased ps₃ (N+2)=v := calc
    _ = oneBased ps₂ (N+2) := oneBased_append (by omega) (by omega)
    _ = _ := by
      have hh := oneBased_append_last ps₁ v
      rwa [hlen₁] at hh
  have hEntry₃ : oneBased ps₃ ps₃.length=q := by
    have hh := oneBased_append_last ps₂ q
    rwa [hlen₂, ← hlen₃] at hh
  have hKeep (i : ℕ) (hi : i ≤ N) : X₃ i=X i := calc
    _ = X₂ i := threshold_before X₂ (by omega : i ≤ N+2)
    _ = X₁ i := threshold_before X₁ (by omega : i ≤ N+1)
    _ = _ := threshold_before X hi
  have hXn := hKeep N le_rfl
  have hTag : labelTag (oneBased ps₃) N (p : ℤ) (v : ℤ) =
      labelTag (oneBased ps) N (p : ℤ) (v : ℤ) := by
    simpa only [ps₃, ps₂, ps₁, List.append_assoc, List.singleton_append] using
      label_tag_append (extra := [p,v,q]) hN hlen (p : ℤ) (v : ℤ)
  have hT₃ : InFinalTarget ps₃ X₃ := by
    refine (final_target_of_labels hN hlen₃.symm hE₃ hP₃ ?_ ?_ ?_).1
    · rw [hEntry₁, hXn]
      exact hp₁
    · rw [hEntry₁, hEntry₂, hXn]
      exact hp₂
    · rw [hEntry₁, hEntry₂, hEntry₃, hXn, hTag]
      exact hT
  refine ⟨ps₃, X₃, hlen₃, ⟨[p,v,q], ?_⟩, hKeep 5 hN, hE₃, hP₃, hT₃, ?_, ?_⟩
  · simp only [ps₃, ps₂, ps₁, List.append_assoc, List.singleton_append]
  · rwa [hEntry₃]
  · rw [hlen₃, show N+3-1=N+2 by omega]
    have hq' : oneBased ps₃ (N+3)=q := hlen₃ ▸ hEntry₃
    rw [hq', show X₃ (N+3) = threshold (X₂ (N+2)) q from threshold_at X₂ (N+2) q,
      show X₃ (N+2)=X₂ (N+2) from threshold_before X₂ le_rfl]

theorem tuned_lists_of_restricted_variance {base : List ℕ} {X₀ : ℕ → ℝ} (hBase : FivePrimeEntrance base X₀)
    (hVar : RestrictedVariance202) {n : ℕ} (hn : 8 ≤ n) :
    ∃ ps : List ℕ, ∃ X : ℕ → ℝ,
      ps.length=n ∧ (∃ extra, ps=base++extra) ∧ X 5=X₀ 5 ∧
      DeficientTagRatios.Entrance (oneBased ps) X ∧
      Prefix (oneBased ps) X (ps.length-1) ∧ InFinalTarget ps X ∧
      (oneBased ps ps.length).Prime ∧
      X ps.length=threshold (X (ps.length-1)) (oneBased ps ps.length) := by
  let N := n-3
  have hN : 5 ≤ N := by dsimp [N]; omega
  obtain ⟨ps, X, hlen, ⟨extra, hlist⟩, h5, hE, hP, hR⟩ := ordinary_lists_of_restricted_variance hBase hVar hN
  obtain ⟨qs, Y, hlen', ⟨tail, htail⟩, h5', hE', hP', hT, hq, hReq⟩ :=
    complete_prefix_of_restricted_variance hN hlen hE hP hR hVar
  refine ⟨qs, Y, by rw [hlen']; dsimp [N]; omega, ⟨extra++tail, ?_⟩,
    h5'.trans h5, hE', hP', hT, hq, hReq⟩
  rw [htail, hlist, List.append_assoc]

private theorem cut_entrance_append {base extra : List ℕ} (hlen : base.length=5)
    (he : DeficientCutBudgets.Entrance base) : DeficientCutBudgets.Entrance (base++extra) := by
  have hins (j : ℕ) (hj : j<5) : entrant (base++extra) j=entrant base j :=
    entrant_append (by omega)
  have hc (j : ℕ) (hj : j<5) : C (base++extra) j=C base j := by
    have hop : oppositeParityProduct (base++extra) j=oppositeParityProduct base j := by
      unfold oppositeParityProduct chosenProduct
      apply prod_congr rfl
      intro k hk
      rw [hins k ((mem_range.mp hk).trans hj)]
    unfold C
    rw [hins j hj, hop]
  constructor
  · intro j hj
    rw [hc j hj]
    exact he.gate j hj
  · have hs : ∑ j ∈ range 5, dc6Error core cut (base++extra) j =
        ∑ j ∈ range 5, dc6Error core cut base j := by
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      unfold dc6Error
      rw [hc j hj']
      congr 1
      apply prod_congr rfl
      intro k hk
      rw [hins k ((mem_range.mp hk).trans hj')]
    rw [hs]
    exact he.cost

private theorem seed_entrance_append {base extra : List ℕ} {X₀ X : ℕ → ℝ}
    (hlen : base.length=5) (hX : X 5=X₀ 5) (he : EntranceSeed base X₀) :
    EntranceSeed (base++extra) X := by
  have h : seedAt core (base++extra) 5=seedAt core base 5 := by
    unfold seedAt fullProduct
    congr 1
    apply prod_congr rfl
    intro k hk
    exact entrant_append (by rw [hlen]; exact mem_range.mp hk)
  exact ⟨by rw [h]; exact he.positive, by rw [hX, h]; exact he.ratio_eq⟩

/-- At every length the same certified entrance yields the actual fresh
prime list and its final primitive weird output. -/
theorem primitiveWeird_with_fresh_list_of_restricted_variance {base : List ℕ} {X₀ : ℕ → ℝ}
    (hBase : FivePrimeEntrance base X₀)
    (hVar : RestrictedVariance202) {n : ℕ} (hn : 8 ≤ n) :
    ∃ ps : List ℕ, ∃ q : ℕ,
      ps.length=n ∧ (∃ extra, ps=base++extra) ∧ FreshPrimes core ps ∧ q.Prime ∧
      ¬q ∣ seedAt core ps ps.length ∧
      Erdos470.PrimitiveWeird (seedAt core ps ps.length*q) := by
  obtain ⟨ps, X, hlen, ⟨extra, rfl⟩, h5, hE, hP, hT, hLast, _⟩ :=
    tuned_lists_of_restricted_variance hBase hVar hn
  have hlen₈ : 8 ≤ (base++extra).length := by omega
  have hf := fresh_from_growth (growth hlen₈ hE hP hT hLast) (list_primes hP hLast)
  have hc := cut_entrance_append (extra := extra) hBase.length hBase.cost
  have hs := seed_entrance_append (extra := extra) hBase.length h5 hBase.seed
  obtain ⟨q, hq, hfresh, hw⟩ := primitiveWeird_of_tuned_list_of_restricted_variance
    hlen₈ hE hP hs hT hLast hc hVar
  exact ⟨base++extra, q, hlen, ⟨extra, rfl⟩, hf, hq.prime, hfresh, hw⟩

/-- At every length the same certified entrance reaches the fixed-list
primitive-weird conclusion with its genuine final prime. -/
theorem primitiveWeird_at_list_length_of_restricted_variance {base : List ℕ} {X₀ : ℕ → ℝ}
    (hBase : FivePrimeEntrance base X₀)
    (hVar : RestrictedVariance202) {n : ℕ} (hn : 8 ≤ n) :
    ∃ ps : List ℕ, ∃ q : ℕ,
      ps.length=n ∧ (∃ extra, ps=base++extra) ∧ q.Prime ∧
      ¬q ∣ seedAt core ps ps.length ∧
      Erdos470.PrimitiveWeird (seedAt core ps ps.length*q) := by
  obtain ⟨ps, q, hlen, he, _, hq, hfresh, hw⟩ :=
    primitiveWeird_with_fresh_list_of_restricted_variance hBase hVar hn
  exact ⟨ps, q, hlen, he, hq, hfresh, hw⟩

theorem ordinary_lists_of_variance {base : List ℕ} {X₀ : ℕ → ℝ} (hBase : FivePrimeEntrance base X₀)
    (hVar : PrimeOnlyVariance202) {N : ℕ} (hN : 5 ≤ N) :
    ∃ ps : List ℕ, ∃ X : ℕ → ℝ,
      ps.length=N ∧ (∃ extra, ps=base++extra) ∧ X 5=X₀ 5 ∧
      DeficientTagRatios.Entrance (oneBased ps) X ∧ Prefix (oneBased ps) X N ∧
      (N=5 ∨ Rich (X N)) :=
  ordinary_lists_of_restricted_variance hBase hVar.restrict hN

theorem complete_prefix_of_variance {ps : List ℕ} {X : ℕ → ℝ} {N : ℕ} (hN : 5 ≤ N) (hlen : ps.length=N)
    (hE : DeficientTagRatios.Entrance (oneBased ps) X) (hP : Prefix (oneBased ps) X N)
    (hChoice : N=5 ∨ Rich (X N)) (hVar : PrimeOnlyVariance202) :
    ∃ qs : List ℕ, ∃ Y : ℕ → ℝ,
      qs.length=N+3 ∧ (∃ extra, qs=ps++extra) ∧ Y 5=X 5 ∧
      DeficientTagRatios.Entrance (oneBased qs) Y ∧
      Prefix (oneBased qs) Y (qs.length-1) ∧ InFinalTarget qs Y ∧
      (oneBased qs qs.length).Prime ∧
      Y qs.length=threshold (Y (qs.length-1)) (oneBased qs qs.length) :=
  complete_prefix_of_restricted_variance hN hlen hE hP hChoice hVar.restrict

theorem tuned_lists_of_variance {base : List ℕ} {X₀ : ℕ → ℝ} (hBase : FivePrimeEntrance base X₀)
    (hVar : PrimeOnlyVariance202) {n : ℕ} (hn : 8 ≤ n) :
    ∃ ps : List ℕ, ∃ X : ℕ → ℝ,
      ps.length=n ∧ (∃ extra, ps=base++extra) ∧ X 5=X₀ 5 ∧
      DeficientTagRatios.Entrance (oneBased ps) X ∧
      Prefix (oneBased ps) X (ps.length-1) ∧ InFinalTarget ps X ∧
      (oneBased ps ps.length).Prime ∧
      X ps.length=threshold (X (ps.length-1)) (oneBased ps ps.length) :=
  tuned_lists_of_restricted_variance hBase hVar.restrict hn

theorem primitiveWeird_with_fresh_list_of_variance {base : List ℕ} {X₀ : ℕ → ℝ}
    (hBase : FivePrimeEntrance base X₀)
    (hVar : PrimeOnlyVariance202) {n : ℕ} (hn : 8 ≤ n) :
    ∃ ps : List ℕ, ∃ q : ℕ,
      ps.length=n ∧ (∃ extra, ps=base++extra) ∧ FreshPrimes core ps ∧ q.Prime ∧
      ¬q ∣ seedAt core ps ps.length ∧
      Erdos470.PrimitiveWeird (seedAt core ps ps.length*q) :=
  primitiveWeird_with_fresh_list_of_restricted_variance hBase hVar.restrict hn

theorem primitiveWeird_at_list_length_of_variance {base : List ℕ} {X₀ : ℕ → ℝ}
    (hBase : FivePrimeEntrance base X₀)
    (hVar : PrimeOnlyVariance202) {n : ℕ} (hn : 8 ≤ n) :
    ∃ ps : List ℕ, ∃ q : ℕ,
      ps.length=n ∧ (∃ extra, ps=base++extra) ∧ q.Prime ∧
      ¬q ∣ seedAt core ps ps.length ∧
      Erdos470.PrimitiveWeird (seedAt core ps ps.length*q) :=
  primitiveWeird_at_list_length_of_restricted_variance hBase hVar.restrict hn

/- Keep the original two-estimate signatures for existing callers. -/
set_option linter.unusedVariables false in
theorem ordinary_lists {base : List ℕ} {X₀ : ℕ → ℝ} (hBase : FivePrimeEntrance base X₀)
    (hTheta : SchoenfeldTheta) (hVar : PrimeOnlyVariance202) {N : ℕ} (hN : 5 ≤ N) :
    ∃ ps : List ℕ, ∃ X : ℕ → ℝ,
      ps.length=N ∧ (∃ extra, ps=base++extra) ∧ X 5=X₀ 5 ∧
      DeficientTagRatios.Entrance (oneBased ps) X ∧ Prefix (oneBased ps) X N ∧
      (N=5 ∨ Rich (X N)) :=
  ordinary_lists_of_variance hBase hVar hN

set_option linter.unusedVariables false in
theorem complete_prefix {ps : List ℕ} {X : ℕ → ℝ} {N : ℕ} (hN : 5 ≤ N) (hlen : ps.length=N)
    (hE : DeficientTagRatios.Entrance (oneBased ps) X) (hP : Prefix (oneBased ps) X N)
    (hChoice : N=5 ∨ Rich (X N)) (hTheta : SchoenfeldTheta) (hVar : PrimeOnlyVariance202) :
    ∃ qs : List ℕ, ∃ Y : ℕ → ℝ,
      qs.length=N+3 ∧ (∃ extra, qs=ps++extra) ∧ Y 5=X 5 ∧
      DeficientTagRatios.Entrance (oneBased qs) Y ∧
      Prefix (oneBased qs) Y (qs.length-1) ∧ InFinalTarget qs Y ∧
      (oneBased qs qs.length).Prime ∧
      Y qs.length=threshold (Y (qs.length-1)) (oneBased qs qs.length) :=
  complete_prefix_of_variance hN hlen hE hP hChoice hVar

set_option linter.unusedVariables false in
theorem tuned_lists {base : List ℕ} {X₀ : ℕ → ℝ} (hBase : FivePrimeEntrance base X₀)
    (hTheta : SchoenfeldTheta) (hVar : PrimeOnlyVariance202) {n : ℕ} (hn : 8 ≤ n) :
    ∃ ps : List ℕ, ∃ X : ℕ → ℝ,
      ps.length=n ∧ (∃ extra, ps=base++extra) ∧ X 5=X₀ 5 ∧
      DeficientTagRatios.Entrance (oneBased ps) X ∧
      Prefix (oneBased ps) X (ps.length-1) ∧ InFinalTarget ps X ∧
      (oneBased ps ps.length).Prime ∧
      X ps.length=threshold (X (ps.length-1)) (oneBased ps ps.length) :=
  tuned_lists_of_variance hBase hVar hn

set_option linter.unusedVariables false in
theorem primitiveWeird_with_fresh_list {base : List ℕ} {X₀ : ℕ → ℝ}
    (hBase : FivePrimeEntrance base X₀) (hTheta : SchoenfeldTheta)
    (hVar : PrimeOnlyVariance202) {n : ℕ} (hn : 8 ≤ n) :
    ∃ ps : List ℕ, ∃ q : ℕ,
      ps.length=n ∧ (∃ extra, ps=base++extra) ∧ FreshPrimes core ps ∧ q.Prime ∧
      ¬q ∣ seedAt core ps ps.length ∧
      Erdos470.PrimitiveWeird (seedAt core ps ps.length*q) :=
  primitiveWeird_with_fresh_list_of_variance hBase hVar hn

set_option linter.unusedVariables false in
theorem primitiveWeird_at_list_length {base : List ℕ} {X₀ : ℕ → ℝ}
    (hBase : FivePrimeEntrance base X₀) (hTheta : SchoenfeldTheta)
    (hVar : PrimeOnlyVariance202) {n : ℕ} (hn : 8 ≤ n) :
    ∃ ps : List ℕ, ∃ q : ℕ,
      ps.length=n ∧ (∃ extra, ps=base++extra) ∧ q.Prime ∧
      ¬q ∣ seedAt core ps ps.length ∧
      Erdos470.PrimitiveWeird (seedAt core ps ps.length*q) :=
  primitiveWeird_at_list_length_of_variance hBase hVar hn

#print axioms ordinary_lists
#print axioms complete_prefix
#print axioms tuned_lists
#print axioms primitiveWeird_with_fresh_list
#print axioms primitiveWeird_at_list_length

#print axioms ordinary_lists_of_variance
#print axioms complete_prefix_of_variance
#print axioms tuned_lists_of_variance
#print axioms primitiveWeird_with_fresh_list_of_variance
#print axioms primitiveWeird_at_list_length_of_variance

end DeficientTunedLists
