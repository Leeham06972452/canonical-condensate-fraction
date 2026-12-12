import BoseEinstein.CanonicalMarkedVisitorCover

/-! # All fixed exponential moments of the free unit path-cover count -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

def freeUnitCoverWeight (η : ℝ) (w : HalfIncrementPath) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (η * (pathCoverCount 1 (by norm_num) w : ℝ)))

theorem measurable_freeUnitCoverWeight (η : ℝ) : Measurable (freeUnitCoverWeight η) :=
  (measurable_of_countable (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (η * (n : ℝ))))).comp
    (measurable_pathCoverCount (by norm_num : (0 : ℝ) < 1))

private theorem lintegral_freeUnitCoverWeight_add {s t η : ℝ} (hs : 0 < s) (ht : 0 < t) (hη : 0 ≤ η) :
    (∫⁻ w, freeUnitCoverWeight η w ∂freeHalfIncrementLaw (s + t)) ≤
      (∫⁻ w, freeUnitCoverWeight η w ∂freeHalfIncrementLaw s) *
      (∫⁻ w, freeUnitCoverWeight η w ∂freeHalfIncrementLaw t) := by
  let u := splitTime s t hs ht
  let W := freeUnitCoverWeight η
  let A := fun p : HalfIncrementPath × HalfIncrementPath ↦ W p.1 * W p.2
  have hW := measurable_freeUnitCoverWeight η
  have hA : Measurable A := (hW.comp measurable_fst).mul (hW.comp measurable_snd)
  have hPoint (w : HalfIncrementPath) : W w ≤ A (splitIncrementPath u w) := by
    have hCount := pathCoverCount_split_le (by norm_num : (0 : ℝ) < 1) w u
      (splitTime_pos s t hs ht) (splitTime_lt_one s t hs ht)
    dsimp only [W, A, freeUnitCoverWeight]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← mul_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hCount) hη))
  calc
    _ ≤ ∫⁻ w, A (splitIncrementPath u w) ∂freeHalfIncrementLaw (s + t) := lintegral_mono hPoint
    _ = ∫⁻ p, A p ∂(freeHalfIncrementLaw s).prod (freeHalfIncrementLaw t) :=
      (measurePreserving_splitIncrementPath hs ht).lintegral_comp hA
    _ = _ := lintegral_prod_mul hW.aemeasurable hW.aemeasurable

theorem lintegral_freeUnitCoverWeight_ne_top {t η : ℝ} (ht : 0 < t) (hη : 0 ≤ η) :
    (∫⁻ w, freeUnitCoverWeight η w ∂freeHalfIncrementLaw t) ≠ ∞ := by
  obtain ⟨c, M, hc, hM, hTail⟩ := wiener_norm_gaussian_tail
  let a := c / (8 * (η + 2))
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨n : ℕ, hn⟩ := exists_nat_gt (t / a)
  have hnR : 0 < (n : ℝ) := (div_pos ht ha).trans hn
  have hnN : 0 < n := Nat.cast_pos.mp hnR
  let s := t / (n : ℝ)
  have hs : 0 < s := div_pos ht hnR
  have hs' : s ≤ a := (div_le_iff₀ hnR).mpr (by
    simpa only [mul_comm a] using ((div_lt_iff₀ ha).mp hn).le)
  have hRate : η + 2 ≤ c / (8 * s) := by
    have hPos : 0 < 8 * (η + 2) := by positivity
    have hBound := (le_div_iff₀ hPos).mp hs'
    apply (le_div_iff₀ (by positivity : 0 < 8 * s)).mpr
    linarith only [hBound]
  let K := pathCoverCount 1 (by norm_num : (0 : ℝ) < 1)
  have hGeo (k : ℕ) (hk : 0 < k) : freeHalfIncrementLaw s {w | 1 * k < K w} ≤
      (k : ℝ≥0∞) * (3 * M) * ENNReal.ofReal (Real.exp (-(η * ((1 : ℕ) : ℝ) + 2) * k)) := by
    simpa only [K, one_mul, Nat.cast_one, mul_one] using
      (freeHalfIncrementLaw_pathCoverCount_tail hs (by norm_num : (0 : ℝ) < 1) k hk hTail).trans
        (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
          calc
            _ = -(c / (8 * s)) * (k : ℝ) := by field_simp
            _ ≤ -(η + 2) * (k : ℝ) := mul_le_mul_of_nonneg_right (neg_le_neg hRate) (Nat.cast_nonneg _)))))
  let B := FreeVisits.expTailBound 1 η (3 * M)
  have hB : B ≠ ∞ := FreeVisits.expTailBound_ne_top _ _ (ENNReal.mul_ne_top (by norm_num) hM.ne)
  have hShort : (∫⁻ w, freeUnitCoverWeight η w ∂freeHalfIncrementLaw s) ≤ B :=
    FreeVisits.lintegral_exp_nat_le (freeHalfIncrementLaw s) K (measurable_pathCoverCount (by norm_num : (0 : ℝ) < 1))
      1 Nat.one_pos hη _ hGeo
  have hMultiple (k : ℕ) (hk : 0 < k) :
      (∫⁻ w, freeUnitCoverWeight η w ∂freeHalfIncrementLaw ((k : ℝ) * s)) ≤ B ^ k := by
    induction k, hk using Nat.le_induction with
    | base => simpa only [Nat.cast_one, one_mul, pow_one] using hShort
    | succ k hk ih =>
      have hp : 0 < (k : ℝ) * s := mul_pos (Nat.cast_pos.mpr hk) hs
      rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
      exact (lintegral_freeUnitCoverWeight_add hp hs hη).trans (mul_le_mul' ih hShort)
  have hTotal := hMultiple n hnN
  change (∫⁻ w, freeUnitCoverWeight η w ∂freeHalfIncrementLaw ((n : ℝ) * (t / (n : ℝ)))) ≤ _ at hTotal
  rw [mul_div_cancel₀ t hnR.ne'] at hTotal
  exact ne_top_of_le_ne_top (ENNReal.pow_ne_top hB) hTotal

end
end BoseEinstein
