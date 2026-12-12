import BoseEinstein.SparseFieldWholePeriodSmoothing
import BoseEinstein.LongProbeAnchorGaussian
import BoseEinstein.SparseProbeWarmTiltedAnchorReadout

/-! The normalized interacting residual bath controls the two-anchor tail. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

open private measurable_wholePeriodOpenBathWeight from BoseEinstein.SparseFieldWholePeriodSmoothing

noncomputable section

set_option maxHeartbeats 2000000 in
/-- After deleting the marked arc, the far-anchor pair is bounded by one
free heat convolution of the exact residual tilted density. The constant
is independent of the arm length, side length, and sector size. -/
theorem lintegral_sparseProbeWarm_normalizedFarBath_le (b : Box) (v : Interaction) (T : Temperature)
    {w : Torus b.side → ℝ} (hw : Measurable w) {l D : ℝ} (hl : 0 < l) (hD : 0 ≤ D)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) :
    let t := T.val⁻¹ / 2
    let Z := canonicalStaticFieldLoopMeasure b v T w (-1) univ
    let n := canonicalStaticFieldCutOneBodyDensity b v T w (-1)
    let F := sparseProbeWarmFarAnchorWeight b.side A (D * Real.sqrt l)
    Z⁻¹ * ((b.particles.factorial : ℝ≥0∞)⁻¹ *
      ∑ p : Fin b.particles × Equiv.Perm (Fin b.particles),
        ∫⁻ yz : Torus b.side × Torus b.side,
          wholePeriodOpenBathWeight b v t w p.1 p.2 yz.1 yz.2 *
            (∫⁻ x, freeTorusHeatKernel b.side l yz.2 x *
              (freeTorusHeatKernel b.side l x yz.1 * F x yz.2 yz.1)) ∂(volume.prod volume)) ≤
      ENNReal.ofReal (8 * Real.exp (-D ^ 2 / 8)) *
        ∫⁻ x in A, ∫⁻ y, freeTorusHeatKernel b.side (2 * l) x y * n y := by
  intro t Z n F
  let X := Torus b.side
  let μ : Measure X := volume
  let P := Fin b.particles × Equiv.Perm (Fin b.particles)
  let N : ℝ≥0∞ := b.particles.factorial
  let g := freeTorusHeatKernel b.side l
  let W (q : X × X) := Z⁻¹ * ∑ root : Fin b.particles, wholePeriodAveragedOpenBathWeight b v t w root q.1 q.2
  let H (p : (X × X) × X) := g p.1.2 p.2 * (g p.2 p.1.1 * F p.2 p.1.2 p.1.1)
  let J (q : X × X) := ∫⁻ x, H (q, x) ∂μ
  let B (p : P) (q : X × X) := wholePeriodOpenBathWeight b v t w p.1 p.2 q.1 q.2
  let rate := ENNReal.ofReal (8 * Real.exp (-D ^ 2 / 8))
  let conv (x : X) := ∫⁻ y, freeTorusHeatKernel b.side (2 * l) x y * n y
  have hg : Measurable (fun p : X × X ↦ g p.1 p.2) := measurable_freeTorusHeatKernel b.side l
  have hF := measurable_sparseProbeWarmFarAnchorWeight b.side hA (D * Real.sqrt l)
  have hRead : Measurable (fun p : (X × X) × X ↦ (p.2, p.1.2, p.1.1)) :=
    measurable_snd.prodMk (measurable_fst.snd.prodMk measurable_fst.fst)
  have hH : Measurable H := (hg.comp (measurable_fst.snd.prodMk measurable_snd)).mul
    ((hg.comp (measurable_snd.prodMk measurable_fst.fst)).mul (hF.comp hRead))
  have hJ : Measurable J := hH.lintegral_prod_right'
  have hB (p : P) : Measurable (B p) := measurable_wholePeriodOpenBathWeight b v t hw p.1 p.2
  have hW : Measurable W := by
    unfold W wholePeriodAveragedOpenBathWeight
    exact (Finset.measurable_fun_sum _ (fun root _ ↦
      (Finset.measurable_fun_sum _ (fun σ _ ↦ hB (root, σ))).const_mul _)).const_mul _
  have hn : Measurable n := Finset.measurable_sum _ fun root _ ↦
    ((measurable_canonicalStaticFieldCutConfigurationDensity b v T hw (-1)).comp
      (splitRootConfiguration b root).symm.measurable).lintegral_prod_right'
  have hConv : Measurable conv := ((measurable_freeTorusHeatKernel b.side (2 * l)).mul
    (hn.comp measurable_snd)).lintegral_prod_right'
  have hPoint (x : X) :
      (∫⁻ q : X × X, W q * H (q, x) ∂μ.prod μ) ≤ A.indicator (fun x ↦ rate * conv x) x := by
    let P (y z : X) := W (z, y) * H ((z, y), x)
    have hU : Measurable (fun q : X × X ↦ W q * H (q, x)) := hW.mul (hH.comp measurable_prodMk_right)
    rw [lintegral_prod_symm' _ hU]
    change (∫⁻ y : X, ∫⁻ z : X, P y z) ≤ _
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      have hPair (y z : X) : P y z ≤ (2 : ℝ≥0∞)⁻¹ * g y x * (n y + n z) * g x z := by
        have hBnd := normalize_sum_wholePeriodAveragedOpenBathWeight_le_cutOneBody b v T hw z y
        change W (z, y) ≤ (2 : ℝ≥0∞)⁻¹ * (n z + n y) at hBnd
        have hF₁ : F x y z ≤ 1 := by unfold F sparseProbeWarmFarAnchorWeight; split_ifs <;> simp
        calc
          P y z ≤ W (z, y) * (g y x * (g x z * 1)) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hF₁))
          _ ≤ _ := by
            rw [mul_one, add_comm (n y), show (2 : ℝ≥0∞)⁻¹ * g y x * (n z + n y) * g x z =
              ((2 : ℝ≥0∞)⁻¹ * (n z + n y)) * (g y x * g x z) by ac_rfl]
            exact mul_le_mul' hBnd le_rfl
      have hSupport (y z : X) (hy : torusDistance b.side x y ≤ D * Real.sqrt l)
          (hz : torusDistance b.side x z ≤ D * Real.sqrt l) : P y z = 0 := by
        simp [P, H, F, sparseProbeWarmFarAnchorWeight, not_lt_of_ge hy, not_lt_of_ge hz]
      have hTail := longProbe_lintegral_farAnchorPair_le b.side hl hD x n hn P (2 : ℝ≥0∞)⁻¹ hPair hSupport
      rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul] at hTail
      exact hTail
    · rw [indicator_of_notMem hx]
      simp [P, H, F, sparseProbeWarmFarAnchorWeight, hx]
  calc
    _ = ∫⁻ q : X × X, W q * J q ∂μ.prod μ := by
      change Z⁻¹ * (N⁻¹ * (∑ p : P, ∫⁻ q : X × X, B p q * J q ∂μ.prod μ)) = _
      have hBsum : Measurable (fun q ↦ ∑ p : P, B p q * J q) :=
        Finset.measurable_fun_sum _ (fun p _ ↦ (hB p).mul hJ)
      have hSum : (∑ p : P, ∫⁻ q : X × X, B p q * J q ∂μ.prod μ) =
          ∫⁻ q : X × X, ∑ p : P, B p q * J q ∂μ.prod μ :=
        (lintegral_finsetSum _ (fun p _ ↦ (hB p).mul hJ)).symm
      rw [hSum, ← lintegral_const_mul _ hBsum,
        ← lintegral_const_mul _ (hBsum.const_mul _)]
      apply lintegral_congr
      intro q
      simp only [B, W, N, P, wholePeriodAveragedOpenBathWeight, Fintype.sum_prod_type,
        ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
    _ = ∫⁻ q : X × X, ∫⁻ x : X, W q * H (q, x) ∂μ ∂μ.prod μ := by
      apply lintegral_congr
      intro q
      exact (lintegral_const_mul _ (hH.comp measurable_prodMk_left)).symm
    _ = ∫⁻ x : X, ∫⁻ q : X × X, W q * H (q, x) ∂μ.prod μ ∂μ :=
      lintegral_lintegral_swap ((hW.comp measurable_fst).mul hH).aemeasurable
    _ ≤ ∫⁻ x : X, A.indicator (fun x ↦ rate * conv x) x ∂μ := lintegral_mono hPoint
    _ = _ := by rw [lintegral_indicator hA, lintegral_const_mul _ hConv]

end
end BoseEinstein
