import BoseEinstein.SparseProbeWarmDirectRejectionDecomposition

/-! Summation over the true half-period pair labels of the warm proposal. -/

namespace BoseEinstein

open Finset MarkedSegment

noncomputable section

/-- The separation in whole periods of two half-period pieces. -/
def sparseWarmSameArmPairGap {k : ℕ} (p : Fin (halfPieces k) × Fin (halfPieces k)) : ℕ :=
  (max p.1.val p.2.val - min p.1.val p.2.val) / 2

/-- The same-arm pair subset which can meet at equal physical phase. -/
def sparseWarmSameArmPairs (k : ℕ) : Finset (Fin (halfPieces k) × Fin (halfPieces k)) :=
  univ.filter (fun p ↦ p.1.val % 2 = p.2.val % 2 ∧ p.1 ≠ p.2)

private theorem sparseWarmSameArmPairGap_mem {k : ℕ} {p : Fin (halfPieces k) × Fin (halfPieces k)}
    (hp : p ∈ sparseWarmSameArmPairs k) :
    sparseWarmSameArmPairGap p ∈ Icc 1 k := by
  have hp' := (mem_filter.mp hp).2
  have hneq : p.1.val ≠ p.2.val := fun h ↦ hp'.2 (Fin.ext h)
  have hi := p.1.isLt
  have hj := p.2.isLt
  unfold halfPieces at hi hj
  rw [mem_Icc]
  unfold sparseWarmSameArmPairGap
  omega

private theorem sparseWarmSameArmPairGap_fiber_le (k g : ℕ) (hg : g ∈ Icc 1 k) :
    ((sparseWarmSameArmPairs k).filter (fun p ↦ sparseWarmSameArmPairGap p = g)).card ≤ 4 * (k + 1 - g) := by
  let A := (sparseWarmSameArmPairs k).filter (fun p ↦ sparseWarmSameArmPairGap p = g)
  have hSep (p : A) : max p.val.1.val p.val.2.val - min p.val.1.val p.val.2.val = 2 * g := by
    have h := (mem_filter.mp p.property).2
    have hPhase := (mem_filter.mp (mem_filter.mp p.property).1).2.1
    unfold sparseWarmSameArmPairGap at h
    omega
  let f (p : A) : Fin (halfPieces k - 2 * g) × Bool :=
    (⟨min p.val.1.val p.val.2.val, by
      have hi := p.val.1.isLt
      have hj := p.val.2.isLt
      have h := hSep p
      omega⟩, decide (p.val.1.val ≤ p.val.2.val))
  have hf : Function.Injective f := by
    intro p q hpq
    have hMin : min p.val.1.val p.val.2.val = min q.val.1.val q.val.2.val :=
      congrArg (fun x : Fin (halfPieces k - 2 * g) × Bool ↦ x.1.val) hpq
    have hSide : p.val.1.val ≤ p.val.2.val ↔ q.val.1.val ≤ q.val.2.val := by
      have h := Bool.eq_iff_iff.mp (congrArg Prod.snd hpq)
      simpa only [f, decide_eq_true_eq] using h
    have hMax : max p.val.1.val p.val.2.val = max q.val.1.val q.val.2.val := by
      have hp := hSep p
      have hq := hSep q
      omega
    have hEq : p.val.1.val = q.val.1.val ∧ p.val.2.val = q.val.2.val := by
      by_cases hp : p.val.1.val ≤ p.val.2.val
      · have hq := hSide.mp hp
        exact ⟨by simpa only [min_eq_left hp, min_eq_left hq] using hMin,
          by simpa only [max_eq_right hp, max_eq_right hq] using hMax⟩
      · have hq : ¬ q.val.1.val ≤ q.val.2.val := fun h ↦ hp (hSide.mpr h)
        have hp' := le_of_not_ge hp
        have hq' := le_of_not_ge hq
        exact ⟨by simpa only [max_eq_left hp', max_eq_left hq'] using hMax,
          by simpa only [min_eq_right hp', min_eq_right hq'] using hMin⟩
    exact Subtype.ext (Prod.ext (Fin.ext hEq.1) (Fin.ext hEq.2))
  have hCard := Fintype.card_le_of_injective f hf
  have h : A.card ≤ (halfPieces k - 2 * g) * 2 := by
    simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] using hCard
  have hg' := (mem_Icc.mp hg).2
  unfold halfPieces at h
  exact h.trans (by omega)

/-- The inverse-variance weights for same-arm half-period pairs have a
linear total. The sum counts both orders and both phases. -/
theorem exists_sparseWarmSameArmPairSum_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      (∑ p ∈ sparseWarmSameArmPairs k,
        sparseWholePeriodDifferenceHeat k (sparseWarmSameArmPairGap p) ^ (-(3 / 2 : ℝ))) ≤ C * ((k : ℝ) + 1) := by
  obtain ⟨C, hC, hSum⟩ := exists_sparseWholePeriod_sameArmDensitySum_le
  refine ⟨4 * C, by positivity, fun k ↦ ?_⟩
  let w (g : ℕ) := sparseWholePeriodDifferenceHeat k g ^ (-(3 / 2 : ℝ))
  let f := @sparseWarmSameArmPairGap k
  have hMap (p) (hp : p ∈ sparseWarmSameArmPairs k) : f p ∈ Icc 1 k := sparseWarmSameArmPairGap_mem hp
  change (∑ p ∈ sparseWarmSameArmPairs k, w (f p)) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hMap]
  have hFiber (a : ℕ) (ha : a ∈ Icc 1 k) :
      (∑ p ∈ (sparseWarmSameArmPairs k).filter (fun p ↦ f p = a), w (f p)) ≤
        4 * (((k + 1 - a : ℕ) : ℝ) * w a) := by
    rw [Finset.sum_congr rfl (fun p hp ↦ congrArg w (mem_filter.mp hp).2), Finset.sum_const, nsmul_eq_mul]
    have hCard : (((sparseWarmSameArmPairs k).filter (fun p ↦ f p = a)).card : ℝ) ≤
        4 * ((k + 1 - a : ℕ) : ℝ) := by
      exact_mod_cast sparseWarmSameArmPairGap_fiber_le k a ha
    calc
      _ ≤ (4 * ((k + 1 - a : ℕ) : ℝ)) * w a :=
        mul_le_mul_of_nonneg_right hCard (Real.rpow_nonneg (by
          have hp := sparseWholePeriodDifferenceHeat_ge k a (mem_Icc.mp ha).1 (mem_Icc.mp ha).2
          exact (div_nonneg (Nat.cast_nonneg _) (by norm_num)).trans hp) _)
      _ = _ := by ring
  refine (Finset.sum_le_sum hFiber).trans ?_
  rw [← Finset.mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hSum k) (by norm_num)

end
end BoseEinstein
