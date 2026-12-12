import BoseEinstein.PeriodicWeylLowFieldLimit
import BoseEinstein.PeriodicWeylGaussianCorrection
import BoseEinstein.PhysicalPeriodicWeylVacuumTail

/-!
# Physical periodic Weyl limit from the canonical entropy and low field
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology

noncomputable section

/-- The full periodic Weyl characteristic factors into its low-field limit
and the limiting thermal covariance under vanishing entropy replacement cost. -/
theorem tendsto_periodicWeylExpectation_physicalProbe_of_lowField_of_covariance
    {ι : Type*} {l : Filter ι} {b : ι → Box} {v : ι → Interaction}
    (s : ∀ i, SectorSpectralTrial (b i) (v i))
    (hStat : ∀ᶠ i in l, (s i).selectedHusimiWaveStationary)
    {β m r P : ι → ℝ} {β₀ heatLimit ρ C : ℝ} (h₀ : 0 < β₀)
    (hL : Tendsto (fun i ↦ (b i).side.val) l atTop)
    (hβ₀ : ∀ᶠ i in l, β₀ ≤ β i)
    (hm : ∀ i, 0 < m i)
    (hr : ∀ i, 0 < r i) (hr₀ : Tendsto r l (𝓝 0))
    (hP : Tendsto P l atTop) (hrP : ∀ᶠ i in l, r i ≤ P i)
    (hρ : Tendsto (fun i ↦ (b i).density) l (𝓝 ρ))
    (hEnergy : ∀ᶠ i in l, (s i).energy / (b i).side.val ^ 3 ≤ C)
    {f : Position → ℂ} (hf : ContDiff ℝ ∞ f) (hSupp : HasCompactSupport f)
    (hf₂ : Integrable (fun x ↦ ‖f x‖ ^ 2))
    (hThermal : Tendsto (fun i ↦ thermalWeylCovariance (b i).side (β i) (m i) (r i) (P i)
      (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2)) l (𝓝 heatLimit))
    (hEntropy : Tendsto (fun i ↦
      let L := (b i).side
      physicalWeylReplacementCoefficient L β₀ (r i) f *
        (ENNReal.ofReal ((∑' k : Occupation (b i).particles, (s i).modeProbability k *
          occupationGapEnergy (idealModeGap L (β i) (m i)) k.counts) -
          (s i).entropy + idealDispersionLogPartition (idealModeGap L (β i) (m i)))).toReal) l (𝓝 0))
    {κ : ℂ}
    (hLow : Tendsto (fun i ↦
      let L := (b i).side
      let S := weylLowModes L (r i)
      let T := thermalAnnulusModes L (r i) (P i)
      ∫ z, husimiLowFieldCharacteristic L S (thermalFourierAmplitude f 0) z
        ∂((s i).selectedHusimiSplitMeasure S T).fst) l (𝓝 κ)) :
    Tendsto (fun i ↦ (s i).periodicWeylExpectation (physicalCartesianWeylProbe (b i).side
      hf.continuous.measurable hf₂)) l
      (𝓝 (κ * (Real.exp (-(∫ x, ‖f x‖ ^ 2) / 2 - heatLimit) : ℂ))) := by
  let L (i : ι) := (b i).side
  let S (i : ι) := weylLowModes (L i) (r i)
  let T (i : ι) := thermalAnnulusModes (L i) (r i) (P i)
  let A (i : ι) := S i ∪ T i
  let V := ∫ x, ‖f x‖ ^ 2
  let D (i : ι) := physicalWeylFourierTail (L i) (P i) f
  let E (i : ι) := (∫ x, ‖f x‖) ^ 2 * C / P i ^ 2
  let M (i : ι) := ∫ z, husimiLowFieldCharacteristic (L i) (S i) (thermalFourierAmplitude f 0) z
    ∂((s i).selectedHusimiSplitMeasure (S i) (T i)).fst
  let H (i : ι) := thermalWeylCovariance (L i) (β i) (m i) (r i) (P i) (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2)
  let Hlim := heatLimit
  let G (i : ι) := Real.exp (-V / 2 + D i / 2 + weylLowProbeNormSq (L i) (r i) f - H i)
  let W (i : ι) := (s i).periodicWeylExpectation (physicalCartesianWeylProbe (L i) hf.continuous.measurable hf₂)
  let U (i : ι) := physicalWeylReplacementCoefficient (L i) β₀ (r i) f *
    (ENNReal.ofReal ((∑' k : Occupation (b i).particles, (s i).modeProbability k *
      occupationGapEnergy (idealModeGap (L i) (β i) (m i)) k.counts) -
      (s i).entropy + idealDispersionLogPartition (idealModeGap (L i) (β i) (m i)))).toReal
  let J := ∫ x, ‖x‖ * ‖f x‖
  let B (i : ι) := 2 * ((r i * J) * Real.sqrt ((b i).density +
    (5 * max (r i) (thermalMomentumMesh (L i)) / (2 * Real.pi)) ^ 3))
  have hfI : Integrable f := hf.continuous.integrable_of_hasCompactSupport hSupp
  have hfM : Integrable (fun x ↦ ‖x‖ * ‖f x‖) := by
    exact (continuous_norm.mul hf.continuous.norm).integrable_of_hasCompactSupport (hSupp.norm.mul_left)
  have hD : Tendsto D l (𝓝 0) := tendsto_physicalWeylFourierTail (L := L) hL hP hf hSupp
  have hE : Tendsto E l (𝓝 0) := by
    have hInv := (tendsto_inv_atTop_zero.comp hP).pow 2
    simpa only [E, Function.comp_def, inv_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, div_eq_mul_inv]
      using hInv.const_mul ((∫ x, ‖f x‖) ^ 2 * C)
  have hLNoise := tendsto_weylLowProbeNormSq (L := L) hL hr₀ f
  have hHeat : Tendsto H l (𝓝 Hlim) := hThermal
  have hGauss : Tendsto G l (𝓝 (Real.exp (-V / 2 - Hlim))) := by
    have hV : Tendsto (fun _ : ι ↦ -V / 2) l (𝓝 (-V / 2)) := tendsto_const_nhds
    have hQ := ((hV.add (hD.div_const 2)).add hLNoise).sub hHeat
    simpa only [G, Function.comp_def, zero_div, add_zero] using Real.continuous_exp.continuousAt.tendsto.comp hQ
  have hMesh : Tendsto (fun i ↦ thermalMomentumMesh (L i)) l (𝓝 0) := by
    simpa only [thermalMomentumMesh, div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hL).const_mul (2 * Real.pi)
  have hB : Tendsto B l (𝓝 0) := by
    have hJ := hr₀.mul_const J
    have hR := (hρ.add ((((hr₀.max hMesh).const_mul 5).div_const (2 * Real.pi)).pow 3)).sqrt
    simpa only [B, zero_mul, max_self, mul_zero, zero_div, zero_pow (by decide : (3 : ℕ) ≠ 0), add_zero]
      using (hJ.mul hR).const_mul 2
  have hNoise := ((hD.add hE).sqrt.const_mul 2).add (hD.div_const 2)
  have hEnt := (show Tendsto U l (𝓝 0) from hEntropy).sqrt.const_mul 4
  have hTotal : Tendsto (fun i ↦ Real.exp (V / 2) *
      ((2 * Real.sqrt (D i + E i) + D i / 2) + (4 * Real.sqrt (U i) + B i))) l (𝓝 0) := by
    simpa only [add_zero, Real.sqrt_zero, mul_zero, zero_div] using
      (hNoise.add (hEnt.add hB)).const_mul (Real.exp (V / 2))
  obtain ⟨Rf, hRf⟩ := hSupp.isCompact.isBounded.subset_closedBall (0 : Position)
  have hSf (x : Position) (hx : Rf < ‖x‖) : f x = 0 := by
    by_contra hn
    exact (not_le_of_gt hx) (by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        hRf (subset_tsupport f (show x ∈ Function.support f from hn)))
  have hBound : ∀ᶠ i in l, ‖W i - M i * (G i : ℂ)‖ ≤ Real.exp (V / 2) *
      ((2 * Real.sqrt (D i + E i) + D i / 2) + (4 * Real.sqrt (U i) + B i)) := by
    filter_upwards [hStat, hβ₀, hrP, hEnergy, hL.eventually_gt_atTop (2 * Rf)] with i hiStat hiβ hiP hiE hiL
    have hiRf : Rf < (L i).val / 2 := by
      change 2 * Rf < (L i).val at hiL
      linarith only [hiL]
    have h := (s i).norm_periodicWeylExpectation_physicalProbe_sub_lowField_ideal hiStat h₀ hiβ (hm i)
      (hr i) hiP hf.continuous.measurable hf₂ hfI hfM hiRf hSf
    dsimp only at h
    have hA : A i = weylLowModes (L i) (P i) := weylLowModes_union_thermalAnnulusModes (L i) hiP
    let α := WithLp.toLp 2 (fun j : A i ↦ weylProbeCoefficient (L i) f j)
    let Z := weylAnnulusProbeNormSq (L i) (r i) (P i) f
    have hG : Complex.exp (⟪α, α⟫_ℂ / 2) * (Real.exp (-Z - H i) : ℂ) = (G i : ℂ) := by
      have hc := periodicWeyl_gaussian_correction (L i) (β i) (m i) (r i) (P i) f
      dsimp only at hc
      have hCoef : -(∑ j : A i, ‖weylProbeCoefficient (L i) f j‖ ^ 2) / 2 =
          -V / 2 + D i / 2 := by
        rw [show D i = V - ∑ j : A i, ‖weylProbeCoefficient (L i) f j‖ ^ 2 by
          rw [hA]
          rfl]
        ring
      rw [hCoef] at hc
      exact hc
    have hMain : Complex.exp (⟪α, α⟫_ℂ / 2) * (M i * (Real.exp (-Z - H i) : ℂ)) = M i * (G i : ℂ) := by
      rw [mul_left_comm, hG]
    have hU : V - (∑ j : A i, ‖weylProbeCoefficient (L i) f j‖ ^ 2) = D i := by
      rw [hA]
      rfl
    rw [hMain, hU] at h
    refine h.trans (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left ?_ _) _) (Real.exp_nonneg _))
    apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) (by norm_num)
    apply add_le_add_right
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hiE (sq_nonneg _)) (sq_nonneg _)
  have hDiff := (tendsto_zero_iff_norm_tendsto_zero (f := fun i ↦ W i - M i * (G i : ℂ))).2
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTotal
      (Eventually.of_forall (fun _ ↦ norm_nonneg _)) hBound)
  have hSum := hDiff.add ((show Tendsto M l (𝓝 κ) from hLow).mul hGauss.ofReal)
  exact (by simpa only [zero_add, sub_add_cancel] using hSum :
    Tendsto W l (𝓝 (κ * (Real.exp (-V / 2 - Hlim) : ℂ))))

/-- With vanishing canonical entropy replacement cost, the thermodynamic
characteristic of the full physical probe factors into its low-field limit
and the continuum finite-temperature Gaussian. -/
theorem tendsto_periodicWeylExpectation_physicalProbe_of_lowField
    {ι : Type*} {l : Filter ι} {b : ι → Box} {v : ι → Interaction}
    (s : ∀ i, SectorSpectralTrial (b i) (v i))
    (hStat : ∀ᶠ i in l, (s i).selectedHusimiWaveStationary)
    {β m r P : ι → ℝ} {β₀ βlim ρ C : ℝ} (h₀ : 0 < β₀) (hβlim : 0 < βlim)
    (hL : Tendsto (fun i ↦ (b i).side.val) l atTop)
    (hβ : Tendsto β l (𝓝 βlim)) (hβ₀ : ∀ᶠ i in l, β₀ ≤ β i)
    (hm : ∀ i, 0 < m i) (hm₀ : Tendsto m l (𝓝 0))
    (hr : ∀ i, 0 < r i) (hr₀ : Tendsto r l (𝓝 0))
    (hP : Tendsto P l atTop) (hrP : ∀ᶠ i in l, r i ≤ P i)
    (hρ : Tendsto (fun i ↦ (b i).density) l (𝓝 ρ))
    (hEnergy : ∀ᶠ i in l, (s i).energy / (b i).side.val ^ 3 ≤ C)
    {f : Position → ℂ} (hf : ContDiff ℝ ∞ f) (hSupp : HasCompactSupport f)
    (hf₂ : Integrable (fun x ↦ ‖f x‖ ^ 2))
    (hEntropy : Tendsto (fun i ↦
      let L := (b i).side
      physicalWeylReplacementCoefficient L β₀ (r i) f *
        (ENNReal.ofReal ((∑' k : Occupation (b i).particles, (s i).modeProbability k *
          occupationGapEnergy (idealModeGap L (β i) (m i)) k.counts) -
          (s i).entropy + idealDispersionLogPartition (idealModeGap L (β i) (m i)))).toReal) l (𝓝 0))
    {κ : ℂ}
    (hLow : Tendsto (fun i ↦
      let L := (b i).side
      let S := weylLowModes L (r i)
      let T := thermalAnnulusModes L (r i) (P i)
      ∫ z, husimiLowFieldCharacteristic L S (thermalFourierAmplitude f 0) z
        ∂((s i).selectedHusimiSplitMeasure S T).fst) l (𝓝 κ)) :
    Tendsto (fun i ↦ (s i).periodicWeylExpectation (physicalCartesianWeylProbe (b i).side
      hf.continuous.measurable hf₂)) l
      (𝓝 (κ * (Real.exp (-(∫ x, ‖f x‖ ^ 2) / 2 -
        continuumThermalWeylCovariance βlim (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2)) : ℂ))) :=
  tendsto_periodicWeylExpectation_physicalProbe_of_lowField_of_covariance s hStat h₀ hL hβ₀ hm hr hr₀
    hP hrP hρ hEnergy hf hSupp hf₂
    (tendsto_thermalWeylCovariance_smoothCompactSupport hL hβlim hβ (fun i ↦ (hm i).le) hm₀ hr hr₀ hP hf hSupp)
    hEntropy hLow

end
end BoseEinstein





