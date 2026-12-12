import BoseEinstein.LongProbeShortThermalLimit
import Mathlib.Tactic.Positivity

/-! The sum of Gaussian densities over warm equal-phase leg separations. -/

namespace BoseEinstein

open Finset

noncomputable section

/-- The within-bridge difference heat time, measured in whole periods, for
an arm of duration `(k + 1/2)` periods and two legs `a` periods apart. -/
def sparseWholePeriodDifferenceHeat (k a : ℕ) : ℝ :=
  (a : ℝ) * (1 - (a : ℝ) / ((k : ℝ) + 1 / 2))

theorem sparseWholePeriodDifferenceHeat_ge (k a : ℕ) (ha : 1 ≤ a) (hak : a ≤ k) :
    ((min a (k + 1 - a) : ℕ) : ℝ) / 4 ≤ sparseWholePeriodDifferenceHeat k a := by
  let t := (k : ℝ) + 1 / 2
  let x := (a : ℝ)
  let y := ((k + 1 - a : ℕ) : ℝ)
  have ht : 0 < t := by dsimp [t]; positivity
  have hx : 0 < x := Nat.cast_pos.mpr (by omega : 0 < a)
  have hy₁ : 1 ≤ y := by
    dsimp only [y]
    exact_mod_cast (show 1 ≤ k + 1 - a by omega)
  have hyEq : y = (k : ℝ) + 1 - x := by simp only [y, x, Nat.cast_sub (by omega : a ≤ k + 1), Nat.cast_add, Nat.cast_one]
  have hMinX : ((min a (k + 1 - a) : ℕ) : ℝ) ≤ x := by
    dsimp only [x]
    exact_mod_cast min_le_left a (k + 1 - a)
  have hMinY : ((min a (k + 1 - a) : ℕ) : ℝ) ≤ y := by
    dsimp only [y]
    exact_mod_cast min_le_right a (k + 1 - a)
  change _ ≤ x * (1 - x / t)
  by_cases h : 2 * x ≤ t
  · have hHalf : x / t ≤ 1 / 2 := (div_le_iff₀ ht).mpr (by linarith only [h])
    have hMul := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - x / t by linarith only [hHalf]) hx.le
    linarith only [hMul, hMinX, hx]
  · have hHalf : 1 / 2 ≤ x / t := (le_div_iff₀ ht).mpr (by linarith only [not_le.mp h])
    have hGap : y / 2 ≤ t - x := by dsimp only [t]; linarith only [hy₁, hyEq]
    have hProd := mul_le_mul hHalf hGap (by linarith only [hy₁]) (div_nonneg hx.le ht.le)
    have hEq : x / t * (t - x) = x * (1 - x / t) := by field_simp
    rw [hEq] at hProd
    linarith only [hProd, hMinY]

private def sparseWarmGapWeight (a : ℕ) : ℝ := (a : ℝ) ^ (-(3 / 2 : ℝ))

private theorem sparseWarmGapWeight_nonneg (a : ℕ) : 0 ≤ sparseWarmGapWeight a :=
  Real.rpow_nonneg (Nat.cast_nonneg a) _

private theorem sum_sparseWarmGapWeight_reflect (k : ℕ) :
    ∑ a ∈ Finset.Icc 1 k, sparseWarmGapWeight (k + 1 - a) =
      ∑ a ∈ Finset.Icc 1 k, sparseWarmGapWeight a := by
  refine Finset.sum_bij (fun a _ ↦ k + 1 - a) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro a ha
    simp only [Finset.mem_Icc] at ha ⊢
    omega
  · intro a ha b hb hEq
    simp only [Finset.mem_Icc] at ha hb
    omega
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    refine ⟨k + 1 - a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

private theorem sparseWarmGapWeight_sum_le (k : ℕ) :
    ∑ a ∈ Finset.Icc 1 k, sparseWarmGapWeight a ≤ ∑' a, sparseWarmGapWeight a := by
  have hS : Summable sparseWarmGapWeight := Real.summable_nat_rpow.2 (by norm_num)
  exact hS.sum_le_tsum _ (fun a _ ↦ sparseWarmGapWeight_nonneg a)

/-- Gaussian inverse-variance weights for the same-arm equal-phase pairs
sum to the length of the arm, uniformly down to the shortest gaps. -/
theorem exists_sparseWholePeriod_sameArmDensitySum_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      (∑ a ∈ Finset.Icc 1 k, ((k + 1 - a : ℕ) : ℝ) *
        sparseWholePeriodDifferenceHeat k a ^ (-(3 / 2 : ℝ))) ≤ C * ((k : ℝ) + 1) := by
  let F := (1 / 4 : ℝ) ^ (-(3 / 2 : ℝ))
  let Z := ∑' a, sparseWarmGapWeight a
  have hF : 0 ≤ F := Real.rpow_nonneg (by norm_num) _
  have hZ : 0 ≤ Z := tsum_nonneg sparseWarmGapWeight_nonneg
  refine ⟨2 * F * Z, by positivity, fun k ↦ ?_⟩
  have hTerm (a : ℕ) (ha : a ∈ Finset.Icc 1 k) :
      ((k + 1 - a : ℕ) : ℝ) * sparseWholePeriodDifferenceHeat k a ^ (-(3 / 2 : ℝ)) ≤
        (((k : ℝ) + 1) * F) * (sparseWarmGapWeight a + sparseWarmGapWeight (k + 1 - a)) := by
    let b := k + 1 - a
    let m := min a b
    have ha' := Finset.mem_Icc.mp ha
    have hm : 0 < m := Nat.lt_min.mpr ⟨by omega, by dsimp only [b]; omega⟩
    have hmv : 0 < (m : ℝ) / 4 := div_pos (Nat.cast_pos.mpr hm) (by norm_num)
    have hHeat := sparseWholePeriodDifferenceHeat_ge k a ha'.1 ha'.2
    have hInv : sparseWholePeriodDifferenceHeat k a ^ (-(3 / 2 : ℝ)) ≤ F * sparseWarmGapWeight m := by
      refine (Real.rpow_le_rpow_of_nonpos hmv hHeat (by norm_num)).trans_eq ?_
      rw [div_eq_inv_mul, Real.mul_rpow (by norm_num : 0 ≤ (4 : ℝ)⁻¹) (Nat.cast_nonneg m)]
      rw [← one_div]
      rfl
    have hGap : sparseWarmGapWeight m ≤ sparseWarmGapWeight a + sparseWarmGapWeight b := by
      obtain hab | hba := le_total a b
      · dsimp only [m]
        rw [min_eq_left hab]
        exact le_add_of_nonneg_right (sparseWarmGapWeight_nonneg b)
      · dsimp only [m]
        rw [min_eq_right hba]
        exact le_add_of_nonneg_left (sparseWarmGapWeight_nonneg a)
    have hb : (b : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.sub_le (k + 1) a
    calc
      _ ≤ ((k : ℝ) + 1) * (F * sparseWarmGapWeight m) :=
        mul_le_mul hb hInv (Real.rpow_nonneg (hmv.trans_le hHeat).le _) (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hGap (by positivity)
  refine (Finset.sum_le_sum hTerm).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_sparseWarmGapWeight_reflect]
  calc
    _ ≤ (((k : ℝ) + 1) * F) * (Z + Z) := mul_le_mul_of_nonneg_left
      (add_le_add (sparseWarmGapWeight_sum_le k) (sparseWarmGapWeight_sum_le k)) (by positivity)
    _ = _ := by ring

/-- Distance of a leg index to the nearer boundary of its arm. -/
def sparseWholePeriodPinDepth {k : ℕ} (i : Fin k) : ℕ := min i.val (k - 1 - i.val)

private def sparseWholePeriodPinSide {k : ℕ} (i : Fin k) : Bool :=
  decide (i.val ≤ k - 1 - i.val)

private theorem eq_of_sparseWholePeriodPinDepth_pinSide {k : ℕ} {i j : Fin k}
    (hDepth : sparseWholePeriodPinDepth i = sparseWholePeriodPinDepth j)
    (hSide : sparseWholePeriodPinSide i = sparseWholePeriodPinSide j) : i = j := by
  apply Fin.ext
  by_cases hi : i.val ≤ k - 1 - i.val
  · have hj : j.val ≤ k - 1 - j.val := of_decide_eq_true (hSide.symm.trans (decide_eq_true hi))
    simpa only [sparseWholePeriodPinDepth, min_eq_left hi, min_eq_left hj] using hDepth
  · have hj : ¬j.val ≤ k - 1 - j.val := of_decide_eq_false (hSide.symm.trans (decide_eq_false hi))
    have he : k - 1 - i.val = k - 1 - j.val := by
      simpa only [sparseWholePeriodPinDepth, min_eq_right (le_of_not_ge hi), min_eq_right (le_of_not_ge hj)] using hDepth
    omega

private def sparseWholePeriodPairDepth {k : ℕ} (q : Fin k × Fin k) : ℕ :=
  sparseWholePeriodPinDepth q.1 + sparseWholePeriodPinDepth q.2

theorem sparseWholePeriod_pairDepth_fiber_card_le (k m : ℕ) :
    ((Finset.univ : Finset (Fin k × Fin k)).filter (fun q ↦ sparseWholePeriodPairDepth q = m)).card ≤ 4 * (m + 1) := by
  let S := (Finset.univ : Finset (Fin k × Fin k)).filter (fun q ↦ sparseWholePeriodPairDepth q = m)
  have hMem (q : S) : sparseWholePeriodPairDepth q.val = m := (Finset.mem_filter.mp q.property).2
  let f (q : S) : Fin (m + 1) × Bool × Bool :=
    (⟨sparseWholePeriodPinDepth q.val.1, by have h := hMem q; dsimp only [sparseWholePeriodPairDepth] at h; omega⟩,
      sparseWholePeriodPinSide q.val.1, sparseWholePeriodPinSide q.val.2)
  have hf : Function.Injective f := by
    intro p q hpq
    have hDepth : sparseWholePeriodPinDepth p.val.1 = sparseWholePeriodPinDepth q.val.1 :=
      congrArg (fun x : Fin (m + 1) × Bool × Bool ↦ x.1.val) hpq
    have h₁ := eq_of_sparseWholePeriodPinDepth_pinSide hDepth
      (congrArg (fun x : Fin (m + 1) × Bool × Bool ↦ x.2.1) hpq)
    have h₂Depth : sparseWholePeriodPinDepth p.val.2 = sparseWholePeriodPinDepth q.val.2 := by
      have hp := hMem p
      have hq := hMem q
      dsimp only [sparseWholePeriodPairDepth] at hp hq
      omega
    have h₂ := eq_of_sparseWholePeriodPinDepth_pinSide h₂Depth
      (congrArg (fun x : Fin (m + 1) × Bool × Bool ↦ x.2.2) hpq)
    exact Subtype.ext (Prod.ext h₁ h₂)
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    show (2 : ℕ) * 2 = 4 by decide, mul_comm 4 (m + 1)] using h

private theorem sparseWholePeriodPairDepth_lt {k : ℕ} (q : Fin k × Fin k) :
    sparseWholePeriodPairDepth q < k := by
  have hOne (i : Fin k) : 2 * sparseWholePeriodPinDepth i ≤ k - 1 := by
    have h₁ := min_le_left i.val (k - 1 - i.val)
    have h₂ := min_le_right i.val (k - 1 - i.val)
    dsimp only [sparseWholePeriodPinDepth]
    omega
  have h₁ := hOne q.1
  have h₂ := hOne q.2
  dsimp only [sparseWholePeriodPairDepth]
  have hk := q.1.isLt
  omega

/-- All two-arm interior pair weights have a linear bound. The omitted
zero-depth pairs are the finite number of boundary contacts. -/
theorem sparseWholePeriod_crossArmDensitySum_le (k : ℕ) :
    (∑ q ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun q ↦ 0 < sparseWholePeriodPairDepth q),
      (sparseWholePeriodPairDepth q : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 8 * (k : ℝ) := by
  classical
  let s := (Finset.univ : Finset (Fin k × Fin k)).filter (fun q ↦ 0 < sparseWholePeriodPairDepth q)
  let t := Finset.Ico 1 k
  let g (q : Fin k × Fin k) := sparseWholePeriodPairDepth q
  have hMap (q : Fin k × Fin k) (hq : q ∈ s) : g q ∈ t := by
    rw [Finset.mem_Ico]
    exact ⟨(Finset.mem_filter.mp hq).2, sparseWholePeriodPairDepth_lt q⟩
  change (∑ q ∈ s, sparseWarmGapWeight (g q)) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hMap]
  refine (Finset.sum_le_sum (g := fun _ ↦ (8 : ℝ)) fun m hm ↦ ?_).trans ?_
  · have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm).1
    have hm₀ : 0 < (m : ℝ) := lt_of_lt_of_le zero_lt_one hm₁
    have hEval (q : Fin k × Fin k) (hq : q ∈ s.filter (fun q ↦ g q = m)) :
        sparseWarmGapWeight (g q) = sparseWarmGapWeight m := congrArg sparseWarmGapWeight (Finset.mem_filter.mp hq).2
    rw [Finset.sum_congr rfl hEval, Finset.sum_const, nsmul_eq_mul]
    have hSub : s.filter (fun q ↦ g q = m) ⊆ (Finset.univ : Finset (Fin k × Fin k)).filter (fun q ↦ g q = m) := by
      intro q hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
    have hCard : ((s.filter (fun q ↦ g q = m)).card : ℝ) ≤ 4 * ((m : ℝ) + 1) := by
      exact_mod_cast (Finset.card_le_card hSub).trans (sparseWholePeriod_pairDepth_fiber_card_le k m)
    have hWeight : sparseWarmGapWeight m ≤ (m : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hm₁ (by norm_num)
    calc
      _ ≤ (4 * ((m : ℝ) + 1)) * (m : ℝ)⁻¹ :=
        mul_le_mul hCard hWeight (sparseWarmGapWeight_nonneg m) (by positivity)
      _ ≤ _ := by
        rw [← div_eq_mul_inv, div_le_iff₀ hm₀]
        linarith only [hm₁]
  · rw [Finset.sum_const, nsmul_eq_mul]
    have ht : t.card ≤ k := by simp [t]
    nlinarith only [show (t.card : ℝ) ≤ k by exact_mod_cast ht]

end
end BoseEinstein
