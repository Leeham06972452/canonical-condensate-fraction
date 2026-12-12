import BoseEinstein.CanonicalMarkedColdHeatTraceClass
import BoseEinstein.MarkedLastAnnihilation

/-! # Row, column and trace masses of the physical localized heat kernel -/

namespace BoseEinstein

open MeasureTheory
open OAI.HardSphere
open scoped ENNReal

noncomputable section

theorem ofReal_coldLocalizedHeatKernel (L : SideLength) {h : ℝ} (hh : 0 < h)
    (ψ : Torus L → ℝ) (x y : Torus L) :
    ENNReal.ofReal (coldLocalizedHeatKernel L h ψ x y) =
      ENNReal.ofReal (Real.sqrt (ψ x)) * freeTorusHeatKernel L (h + h) x y *
        ENNReal.ofReal (Real.sqrt (ψ y)) := by
  unfold coldLocalizedHeatKernel
  rw [ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ENNReal.ofReal_toReal (freeTorusHeatKernel_ne_top L (add_pos hh hh) x y)]

theorem lintegral_coldLocalizedHeatKernel_row_le (L : SideLength) {h : ℝ} (hh : 0 < h)
    (ψ : Torus L → ℝ) (hB : ∀ y, ψ y ≤ 1) (x : Torus L) :
    (∫⁻ y, ENNReal.ofReal (coldLocalizedHeatKernel L h ψ x y)) ≤ ENNReal.ofReal (Real.sqrt (ψ x)) := by
  have hK : Measurable (fun y ↦ freeTorusHeatKernel L (h + h) x y) :=
    measurable_freeTorusHeatKernel_right L (h + h) x
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (Real.sqrt (ψ x)) * freeTorusHeatKernel L (h + h) x y := by
      apply lintegral_mono
      intro y
      have hy : ENNReal.ofReal (Real.sqrt (ψ y)) ≤ 1 := by
        simpa only [ENNReal.ofReal_one, Real.sqrt_one] using
          (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hB y)))
      change ENNReal.ofReal (coldLocalizedHeatKernel L h ψ x y) ≤
        ENNReal.ofReal (Real.sqrt (ψ x)) * freeTorusHeatKernel L (h + h) x y
      rw [ofReal_coldLocalizedHeatKernel L hh]
      exact mul_le_of_le_one_right' hy
    _ = _ := by rw [lintegral_const_mul _ hK, lintegral_freeTorusHeatKernel_right L (add_pos hh hh), mul_one]

theorem lintegral_coldLocalizedHeatKernel_col_le (L : SideLength) {h : ℝ} (hh : 0 < h)
    (ψ : Torus L → ℝ) (hB : ∀ x, ψ x ≤ 1) (y : Torus L) :
    (∫⁻ x, ENNReal.ofReal (coldLocalizedHeatKernel L h ψ x y)) ≤ ENNReal.ofReal (Real.sqrt (ψ y)) := by
  calc
    _ = ∫⁻ x, ENNReal.ofReal (coldLocalizedHeatKernel L h ψ y x) := by
      apply lintegral_congr
      intro x
      rw [ofReal_coldLocalizedHeatKernel L hh, ofReal_coldLocalizedHeatKernel L hh,
        freeTorusHeatKernel_symm L (h + h) x y]
      ac_rfl
    _ ≤ _ := lintegral_coldLocalizedHeatKernel_row_le L hh ψ hB y

theorem tsum_coldHeatGramOperator_trace_eq_integral_diagonal (L : SideLength) {h : ℝ} (hh : 0 < h)
    {ψ : Torus L → ℝ} (hψ : Measurable ψ) (hψ₀ : ∀ x, 0 ≤ ψ x) (hInt : Integrable ψ)
    {I J : Type*} [Countable I] (A : HilbertBasis I ℂ (ColdTorusL2 L)) (B : HilbertBasis J ℂ (ColdTorusL2 L)) :
    let F := coldHeatFeatureWave L hh hψ hψ₀ hInt
    (∑' i, (inner ℂ (A i) (coldHeatGramOperator L B F (A i))).re) =
      ∫ x, coldLocalizedHeatKernel L h ψ x x := by
  intro F
  rw [(hasSum_coldHeatGramOperator_trace L A B F).tsum_eq,
    integral_coldLocalizedHeatKernel_diagonal L h ψ hψ₀]
  exact coldHeatFeatureWave_norm_sq L hh hψ hψ₀ hInt

end
end BoseEinstein
