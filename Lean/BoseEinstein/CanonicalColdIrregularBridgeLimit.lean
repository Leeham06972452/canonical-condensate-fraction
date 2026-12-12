import BoseEinstein.CanonicalColdWeightedIrregularMajorant
import BoseEinstein.CanonicalMarkedIrregularityLimit

/-! # Decay of the exceptional factor in the weighted cold bridge majorant -/

namespace BoseEinstein

open Filter
open scoped ENNReal Topology

noncomputable section

theorem coldBridgeIrregularNoiseBound_add_eq_wiener (t c : ℝ) {u : ℝ} (hu : 0 < u)
    (M : ℝ≥0∞) :
    coldBridgeIrregularNoiseBound t u c M false + coldBridgeIrregularNoiseBound t u c M true =
      goodSiteIrregularWienerBound (t / 2) u (c / 32) M := by
  rw [coldBridgeIrregularNoiseBound_exponent t hu c M false,
    coldBridgeIrregularNoiseBound_exponent t hu c M true]
  simp only [Bool.false_eq_true, ite_false, ite_true, goodSiteIrregularWienerBound, div_div]

/-- The fourth-root exceptional factor in the physical weighted Gaussian
majorant tends to zero with the two actual regularity scales. -/
theorem tendsto_coldBridgeIrregularFactor_toReal_zero {t c : ℝ} (ht : 0 < t) (hc : 0 < c)
    {M K : ℝ≥0∞} (hM : M ≠ ∞) :
    Tendsto (fun u : ℝ ↦ ((2 * (K * (coldBridgeIrregularNoiseBound t u c M false +
      coldBridgeIrregularNoiseBound t u c M true))) ^ (1 / 4 : ℝ)).toReal) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_goodSiteIrregularWienerBound_toReal_zero
    (div_pos ht (by norm_num : (0 : ℝ) < 2)) (div_pos hc (by norm_num : (0 : ℝ) < 32)) hM
  have hMul : Tendsto (fun u : ℝ ↦ 2 * (K.toReal * (goodSiteIrregularWienerBound (t / 2) u (c / 32) M).toReal))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using ((h.const_mul K.toReal).const_mul (2 : ℝ))
  have hp := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).continuousAt.tendsto.comp hMul
  rw [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] at hp
  apply hp.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with u hu
  have hu' : 0 < u := hu
  rw [coldBridgeIrregularNoiseBound_add_eq_wiener t c hu' M]
  simp only [Function.comp_def, ← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_ofNat]

end
end BoseEinstein
