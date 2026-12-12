import BoseEinstein.WarmTransportVisitorUniformCap
import BoseEinstein.WarmTransportRoundedPhaseAnchorCap
import BoseEinstein.CanonicalRemovedSectorPartition

/-! The total physical visitor exception on every rounded warm mesh. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical Topology

noncomputable section

set_option maxHeartbeats 1800000 in
/-- The true total visitor exception is uniformly small on each rounded
warm site, in the volume-then-dilute limits for either interaction. -/
theorem eventually_roundedWarmVisitorCap
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hbase : 1 < base) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
      let B := scaledBox (hρ i) b
      let W := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      ∀ (L : ℝ) (mesh : RoundedCondensateMesh (base : ℝ) L nominal B.side.val)
        (site : Fin 3 → Fin mesh.siteCount),
        let r := torusMeshWidth B.side mesh.siteCount
        (canonicalLoopMeasure B W τ).real {p | WarmTransportHalfVisitorFail B τ r ⌊r ^ 10⌋₊
          (torusMeshCenter B.side site) p} ≤ ε := by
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
  obtain ⟨K, hK, hBound⟩ := exists_canonicalLoopMeasure_real_warmTransportHalfVisitorFail_le
    (tMax := tMax) hMin
  have hRatio := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  have hBase := zero_lt_one.trans hbase
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (K / ε)] with nominal hN hN'
  filter_upwards [hRatio, hT.eventually_const_lt htMin, hT.eventually_lt_const htMax,
    hExp.eventually_lt_const (by norm_num : (1 : ℝ) < 2)] with i hi hiMin hiMax hiExp
  have hD := (tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ i))
  have hSides := (tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))
  filter_upwards [hi, hD.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1),
    hD.eventually_lt_const (by norm_num : (1 : ℝ) < 2),
    (tendsto_atTop.1 hSides) (Real.sqrt tMax)] with box hRatio hD₀ hD₁ hSide
  intro B w temp L mesh site r
  have hPart : 1 ≤ B.particles := by
    by_contra! hn
    have hZero : B.particles = 0 := by omega
    have hPos : (1 / 2 : ℝ) < B.density := hD₀
    norm_num [Box.density, hZero] at hPos
  obtain ⟨hBath, hZ, hRat⟩ := hRatio 1 hPart
  have hβ : 0 < temp.val⁻¹ := inv_pos.mpr temp.property
  have hR := hRat temp.val⁻¹ hβ.le
  rw [div_self hβ.ne', Real.rpow_one, Nat.cast_one, mul_one] at hR
  have hR₂ : interactionPartitionFunction (B.withParticles (B.particles - 1)) w temp /
      interactionPartitionFunction B w temp ≤ 2 := hR.trans hiExp.le
  have hS : tMax ≤ B.side.val ^ 2 := by
    rw [← Real.sq_sqrt hMax]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hSide 2
  have hr : nominal ≤ r := by
    change nominal ≤ torusMeshWidth B.side mesh.siteCount
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem.1
  have hrOne := hN.trans hr
  have hr₀ := zero_lt_one.trans_le hrOne
  have h := hBound B w temp hPart hD₁.le hS hiMin.le hiMax.le hZ hBath hR₂ hrOne
    (torusMeshCenter B.side site)
  refine h.trans ?_
  calc
    K / r ^ 7 ≤ K / r := by
      refine div_le_div_of_nonneg_left hK hr₀ ?_
      have hPow : 1 ≤ r ^ 6 := one_le_pow₀ hrOne
      rw [show (7 : ℕ) = 6 + 1 by decide, pow_succ]
      exact le_mul_of_one_le_left hr₀.le hPow
    _ ≤ ε := by
      apply (div_le_iff₀ hr₀).mpr
      exact ((div_le_iff₀ hε).mp (hN'.trans hr)).trans_eq (mul_comm _ _)

end
end BoseEinstein
