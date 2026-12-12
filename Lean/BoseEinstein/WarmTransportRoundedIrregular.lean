import BoseEinstein.WarmTransportRoundedIrregularVisitor
import BoseEinstein.WarmTransportVisitorCanonicalDomination
import BoseEinstein.CanonicalRemovedSectorPartition
import BoseEinstein.UniformRootContact

/-! The actual ordered warm bound for visiting irregular half paths. -/

namespace BoseEinstein

open Filter MeasureTheory Set OAI.HardSphere
open scoped Classical ENNReal Topology

open private volume_torus_univ from BoseEinstein.UniformRootContact

noncomputable section

set_option maxHeartbeats 900000 in
/-- A compact interval of warm half-periods gives a common domination
constant for the actual first factorial path measure. -/
theorem exists_canonicalHalfFactorialPathMeasure_one_le_compactWarm {tMin : ℝ} (hMin : 0 < tMin) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Box) (v : Interaction) (T : Temperature),
      1 ≤ b.particles → b.density ≤ 2 → tMin ≤ T.val⁻¹ / 2 → T.val⁻¹ / 2 ≤ b.side.val ^ 2 →
      0 < interactionPartitionFunction b v T →
      0 < interactionPartitionFunction (b.withParticles (b.particles - 1)) v T →
      interactionPartitionFunction (b.withParticles (b.particles - 1)) v T /
        interactionPartitionFunction b v T ≤ 2 →
      canonicalHalfFactorialPathMeasure b v T 1 ≤
        ENNReal.ofReal C • freePathLaw 1 b.side (T.val⁻¹ / 2) := by
  obtain ⟨H, hH, hHeat⟩ := exists_sparseField_freeTorusHeatKernel_gaussian_bound
  let R := H / (Real.sqrt tMin) ^ 3
  have hR : 0 ≤ R := div_nonneg hH (by positivity)
  refine ⟨2 * (2 + R), by positivity, ?_⟩
  intro b v T hN hD hT hL hZ hBath hRatio
  let a := b.withParticles (b.particles - 1)
  let t := T.val⁻¹ / 2
  have ht : 0 < t := hMin.trans_le hT
  have hHeat' (y z : Torus b.side) : freeTorusHeatKernel b.side t y z ≤ ENNReal.ofReal R := by
    refine (hHeat b.side ht hL y z).trans (ENNReal.ofReal_le_ofReal ?_)
    have hBase : H / (Real.sqrt t) ^ 3 ≤ R :=
      div_le_div_of_nonneg_left hH (by positivity)
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hT) 3)
    exact (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans hBase
  have hD' : (a.particles : ℝ≥0∞) / (volume : Measure (Torus b.side)) univ ≤ 2 := by
    rw [volume_torus_univ]
    have hLe : ((a.particles : ℝ) / b.volume) ≤ 2 :=
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le b.particles 1)) b.volume_pos.le).trans hD
    change _ / ENNReal.ofReal b.volume ≤ _
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos b.volume_pos, ← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal hLe
  have hRatio' : ENNReal.ofReal (interactionPartitionFunction a v T) /
      ENNReal.ofReal (interactionPartitionFunction b v T) ≤ 2 := by
    rw [← ENNReal.ofReal_div_of_pos hZ, ← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal hRatio
  apply Measure.le_iff.mpr
  intro E hE
  let g := E.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator hE
  have h := lintegral_canonicalHalfFactorialPathMeasure_one_le_removedLeg b v T hN hBath hg hHeat'
  dsimp only [g] at h
  rw [lintegral_indicator_const hE, one_mul, lintegral_indicator_const hE, one_mul] at h
  refine h.trans ?_
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 2) hR, ENNReal.ofReal_ofNat]
  exact mul_le_mul' (mul_le_mul' hRatio' (add_le_add hD' le_rfl)) le_rfl

set_option maxHeartbeats 1400000 in
/-- Uniform first-factorial domination in the physical volume-then-dilute
warm regime, for either interaction. -/
theorem exists_eventually_warmHalfFactorialPathMeasure_le_free
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
      let b := scaledBox (hρ i) box
      let w := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      canonicalHalfFactorialPathMeasure b w τ 1 ≤
        ENNReal.ofReal C • freePathLaw 1 b.side (τ.val⁻¹ / 2) := by
  let τ (i : ℕ) := densityDilationTemperature (hρ i) (T i)
  let W (i : ℕ) := v.densityDilation (hρ i)
  let t₀ := (idealTemperature 1 * θ)⁻¹ / 2
  let tMin := t₀ / 2
  let tMax := 2 * t₀
  let slope (i : ℕ) := 108 / rescaledKineticCoefficient * (W i).scatteringLength
  have ht₀ : 0 < t₀ := div_pos (inv_pos.mpr (mul_pos (idealTemperature_pos one_pos) hθ)) (by norm_num)
  have hMin : 0 < tMin := div_pos ht₀ (by norm_num)
  have hMax : 0 ≤ tMax := mul_nonneg (by norm_num) ht₀.le
  have htMin : tMin < t₀ := by dsimp only [tMin]; linarith only [ht₀]
  have htMax : t₀ < tMax := by dsimp only [tMax]; linarith only [ht₀]
  have hTemp := (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).1
  have hT : Tendsto (fun i ↦ (τ i).val⁻¹ / 2) atTop (𝓝 t₀) := hTemp.div_const 2
  have hSlope : Tendsto slope atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [slope, W, Interaction.scatteringLength_densityDilation, zero_mul, mul_zero, Function.comp_apply]
      using (h.mul_const v.scatteringLength).const_mul (108 / rescaledKineticCoefficient)
  have hExp : Tendsto (fun i ↦ Real.exp ((τ i).val⁻¹ * slope i)) atTop (𝓝 1) := by
    have h := Real.continuous_exp.continuousAt.tendsto.comp (hTemp.mul hSlope)
    simpa only [τ, mul_zero, Real.exp_zero, Function.comp_def] using h
  obtain ⟨C, hC, hBound⟩ := exists_canonicalHalfFactorialPathMeasure_one_le_compactWarm hMin
  refine ⟨C, hC, ?_⟩
  have hRatio := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  filter_upwards [hRatio, hT.eventually_const_lt htMin, hT.eventually_lt_const htMax,
    hExp.eventually_lt_const (by norm_num : (1 : ℝ) < 2)] with i hi hiMin hiMax hiExp
  have hD := (tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ i))
  have hSides := (tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))
  filter_upwards [hi, hD.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1),
    hD.eventually_lt_const (by norm_num : (1 : ℝ) < 2),
    (tendsto_atTop.1 hSides) (Real.sqrt tMax)] with box hRatio hD₀ hD₁ hSide
  intro b w temp
  have hN : 1 ≤ b.particles := by
    by_contra! h
    have hZero : b.particles = 0 := by omega
    have hPos : (1 / 2 : ℝ) < b.density := hD₀
    norm_num [Box.density, hZero] at hPos
  obtain ⟨hBath, hZ, hRat⟩ := hRatio 1 hN
  have hβ : 0 < temp.val⁻¹ := inv_pos.mpr temp.property
  have hR := hRat temp.val⁻¹ hβ.le
  rw [div_self hβ.ne', Real.rpow_one, Nat.cast_one, mul_one] at hR
  have hS : tMax ≤ b.side.val ^ 2 := by
    rw [← Real.sq_sqrt hMax]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hSide 2
  exact hBound b w temp hN hD₁.le hiMin.le (hiMax.le.trans hS) hZ hBath (hR.trans hiExp.le)

/-- The actual visiting-irregular one-site error vanishes uniformly over
the rounded mesh in the nominal-then-dilute-then-volume ordering. -/
theorem eventually_roundedWarmIrregularVisitor
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hbase : 1 < base) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
      RoundedWarmIrregularVisitorAt (scaledBox (hρ i) b) (v.densityDilation (hρ i))
        (densityDilationTemperature (hρ i) (T i)) base nominal ε := by
  obtain ⟨C, hC, hDom⟩ := exists_eventually_warmHalfFactorialPathMeasure_le_free v ρ T hρ hρ₀ hθ hθ₁ hWarm
  exact eventually_roundedWarmIrregularVisitor_of_factorial v ρ T hρ hρ₀ hθ hWarm hbase hε
    ⟨C, 0, hC, by simpa only [neg_zero, Real.rpow_zero, mul_one] using hDom⟩

end
end BoseEinstein
