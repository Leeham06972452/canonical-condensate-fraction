import BoseEinstein.WarmInclusiveDiameterCutBound
import BoseEinstein.MarkedLastAnnihilation

/-! # Row and column masses of the actual marked warm bridge -/

namespace BoseEinstein.MarkedSegment

open MeasureTheory Set
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1500000 in
/-- The rounded whole-period Gaussian majorant yields row and column
masses of order `α exp(-c/t₀)` at the actual diameter threshold. -/
theorem exists_wholePeriodCenteredPinMass_row_col_le :
    ∃ c c' C : ℝ, 0 < c ∧ 0 < c' ∧ 0 ≤ C ∧
      ∀ (T : Temperature) {t₀ r : ℝ}, 0 < t₀ → 0 < r → T.val⁻¹ ≤ t₀ * r ^ 2 →
        ∀ (L : SideLength) {A : Set (Torus L)}, MeasurableSet A →
          ∀ (d : Torus L → ℝ), (∀ x, 0 ≤ d x) → (∀ x y, y ∈ A → d x ≤ torusDistance L x y) →
            ∀ α : Icc (0 : ℝ) 1,
              let k := ⌊t₀ * r ^ 2 / T.val⁻¹⌋₊
              let s := wholePeriodSegmentDuration T k
              let g (x : Torus L) := (α : ℝ) * C * Real.exp (-c / t₀) * Real.exp (-c' * d x ^ 2 / s)
              (∀ x, (∫⁻ y, wholePeriodCenteredPinMass L T k A (r / 8) α x y) ≤ ENNReal.ofReal (g x)) ∧
              (∀ y, (∫⁻ x, wholePeriodCenteredPinMass L T k A (r / 8) α x y) ≤ ENNReal.ofReal (g y)) := by
  obtain ⟨c, c', C, hc, hc', hC, hKernel⟩ := exists_wholePeriodMarkPinnedChainMass_le
  refine ⟨c, c', C.toReal, hc, hc', ENNReal.toReal_nonneg, ?_⟩
  intro T t₀ r ht₀ hr hClock L A hA d hd₀ hd α k s g
  let e (x : Torus L) := ENNReal.ofReal (Real.exp (-c' * d x ^ 2 / s))
  let c₀ := (unitInterval.toNNReal α : ℝ≥0∞) * C * ENNReal.ofReal (Real.exp (-c / t₀))
  have hs₀ : 0 < s := wholePeriodSegmentDuration_pos T k
  have hs : 0 < 2 * s := mul_pos (by norm_num) hs₀
  have hEasy (x : Torus L) : e x ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc'.le) (sq_nonneg _)) hs₀.le)
  have hBound (x y : Torus L) :
      wholePeriodCenteredPinMass L T k A (r / 8) α x y ≤ c₀ *
        (e x * freeTorusHeatKernel L (2 * s) x y * e y) := by
    exact hKernel T ht₀ hr hClock L hA d hd₀ hd α ((fun _ ↦ x), (fun _ ↦ y))
  have hg (x : Torus L) : c₀ * e x = ENNReal.ofReal (g x) := by
    have hAlpha : (unitInterval.toNNReal α : ℝ≥0∞) = ENNReal.ofReal (α : ℝ) := by
      rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal α]
    have hCReal : ENNReal.ofReal C.toReal = C := ENNReal.ofReal_toReal hC.ne
    calc
      _ = ENNReal.ofReal (α : ℝ) * ENNReal.ofReal C.toReal * ENNReal.ofReal (Real.exp (-c / t₀)) *
          ENNReal.ofReal (Real.exp (-c' * d x ^ 2 / s)) := by rw [hCReal, ← hAlpha]
      _ = _ := by
        rw [← ENNReal.ofReal_mul α.property.1,
          ← ENNReal.ofReal_mul (mul_nonneg α.property.1 ENNReal.toReal_nonneg),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg α.property.1 ENNReal.toReal_nonneg) (Real.exp_nonneg _))]
  constructor
  · intro x
    calc
      _ ≤ ∫⁻ y, (c₀ * e x) * freeTorusHeatKernel L (2 * s) x y := by
        apply lintegral_mono
        intro y
        refine (hBound x y).trans ?_
        rw [show c₀ * (e x * freeTorusHeatKernel L (2 * s) x y * e y) =
          ((c₀ * e x) * freeTorusHeatKernel L (2 * s) x y) * e y by ac_rfl]
        exact (mul_le_mul' le_rfl (hEasy y)).trans_eq (mul_one _)
      _ = _ := by
        have hm := measurable_freeTorusHeatKernel_right L (2 * s) x
        rw [lintegral_const_mul (c₀ * e x) hm,
          lintegral_freeTorusHeatKernel_right L hs, mul_one, hg]
  · intro y
    calc
      _ ≤ ∫⁻ x, (c₀ * e y) * freeTorusHeatKernel L (2 * s) x y := by
        apply lintegral_mono
        intro x
        refine (hBound x y).trans ?_
        rw [show c₀ * (e x * freeTorusHeatKernel L (2 * s) x y * e y) =
          e x * ((c₀ * e y) * freeTorusHeatKernel L (2 * s) x y) by ac_rfl]
        simpa only [one_mul] using mul_le_mul' (hEasy x)
          (le_refl ((c₀ * e y) * freeTorusHeatKernel L (2 * s) x y))
      _ = _ := by
        have hm : Measurable (fun x : Torus L ↦ freeTorusHeatKernel L (2 * s) x y) := by
          simp_rw [fun x : Torus L ↦ freeTorusHeatKernel_symm L (2 * s) x y]
          exact measurable_freeTorusHeatKernel_right L (2 * s) y
        rw [lintegral_const_mul (c₀ * e y) hm,
          lintegral_freeTorusHeatKernel_left L hs, mul_one, hg]

end
end BoseEinstein.MarkedSegment
