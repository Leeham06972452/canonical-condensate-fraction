import BoseEinstein.WarmQuarterFineCountsFromNativeExchange

/-! Exact warm fine counts in the nominal, dilute, and thermodynamic limits. -/
namespace BoseEinstein

open Filter Set MeasureTheory GoodSiteWitness GoodSiteRouting OAI.HardSphere
open scoped Topology

noncomputable section

/-- A fixed comparison profile for each original interaction, valid at every
density after the canonical dilation. -/
theorem exists_nativeCoarseExchangeComparisonProfile_of_densityDilation (v : Interaction) :
    ∃ (f : ℝ → ℝ) (M R₀ : ℝ), Measurable f ∧ (∀ r, 0 ≤ f r) ∧
      (∀ r, ‖f r‖ ≤ M) ∧ (∀ r, R₀ < r → f r = 0) ∧
      (0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x)) ∧
      ∀ {ρ : ℝ} (hρ : 0 < ρ),
        let w := v.densityDilation hρ
        LocalTorusComparisonProfile (nativeCoarseAuxiliaryInteraction w) f w.scatteringLength R₀ := by
  cases v with
  | hardSphere a =>
    obtain ⟨hMeas, hNonneg, ⟨M, hBound⟩, hSupp, hPos⟩ := hardSphereLocalComparisonProfile_data
    refine ⟨hardSphereLocalComparisonProfile, M, 1 / 2, hMeas, hNonneg, hBound, hSupp, hPos, ?_⟩
    intro ρ hρ w
    let a' : SideLength := ⟨w.scatteringLength, w.scatteringLength_pos⟩
    have hw : w = .hardSphere a' := rfl
    rw [hw]
    exact hardSphereAuxiliaryComparison_compatible a'.property
  | bounded a =>
    obtain ⟨f, M, R₀, hMeas, hNonneg, hBound, hSupp, hPos, hProfile⟩ :=
      exists_boundedDensityDilation_scatteringLengthProfile a
    exact ⟨f, M, R₀, hMeas, hNonneg, hBound, hSupp, hPos, fun hρ ↦ hProfile hρ⟩

/-- The common exchange input at each fixed microscopic width, in the
dilute and thermodynamic limits. -/
def EventuallyNativeCoarseExchange (D : ℝ) (v : Interaction) (ρ : ℕ → ℝ)
    (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i) : Prop :=
  ∀ {width : ℝ}, 0 < width → width ≤ 1 →
    ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
      let b := scaledBox (hρ i) box
      let w := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      let K := densityDilationHealingLength v (hρ i)
      let μ := 108 / rescaledKineticCoefficient * w.scatteringLength
      CanonicalCoarseExchangeAuxiliary D width b w τ K μ

set_option maxHeartbeats 2300000 in
/-- Choose the exact warm fine test parameters before the gain and the
three ordered limits. The only field-specific input is the original active
coarse count floor. -/
theorem exists_eventually_warmQuarterFineCountsAndFilling_of_canonicalExchange
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ δ D : ℝ} (hζ : ζ ≤ 1) (hδ : 0 < δ) (hD : 0 ≤ D)
    (hExchange : EventuallyNativeCoarseExchange D v ρ T hρ) :
    ∃ r₀ > (0 : ℝ), ∃ clearance > (0 : ℝ), ∀ {gain : ℝ}, gain ∈ Icc (0 : ℝ) 1 →
      EventuallyColdRoundedWitnesses v ρ T hρ base ζ
        (WarmRoundedQuarterActiveCoarseFilling (4 * (base : ℝ)) gain δ (θ ^ (3 / 2 : ℝ))) →
      EventuallyColdRoundedWitnesses v ρ T hρ base ζ
        (WarmRoundedQuarterFineCountsAndFilling r₀ (4 * (base : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)) clearance) := by
  let β := (idealTemperature 1 * θ)⁻¹
  let β₀ := β / 2 / rescaledKineticCoefficient
  have hβ : 0 < β := inv_pos.mpr (mul_pos (idealTemperature_pos one_pos) hθ)
  have hβ₀ : 0 < β₀ := div_pos (half_pos hβ) rescaledKineticCoefficient_pos
  have hThermal : 0 ≤ θ ^ (3 / 2 : ℝ) := Real.rpow_nonneg hθ.le _
  obtain ⟨f, M, R₀, hMeas, hNonneg, hBound, hSupp, hPos, hProfile⟩ :=
    exists_nativeCoarseExchangeComparisonProfile_of_densityDilation v
  obtain ⟨coarseWidth, fineWidth, r₀, clearance, εu, hCoarse, hCoarse₁, hFine, hFine₁,
      hr₀, hClearance, hεu, hCounts⟩ :=
    exists_warmQuarterFineCountsAndFilling_of_canonicalExchange (base := base)
      f hMeas hNonneg hBound hSupp hPos hδ hβ₀ hD hThermal
  refine ⟨r₀, hr₀, clearance, hClearance, ?_⟩
  intro gain hGain hFill
  have hNative := (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).1
  have hHealing := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  have hFree := eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  have hu : Tendsto (fun i ↦ (v.densityDilation (hρ i)).scatteringLength) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [Interaction.scatteringLength_densityDilation, Function.comp_apply, zero_mul] using
      h.mul_const v.scatteringLength
  unfold EventuallyColdRoundedWitnesses at hFill ⊢
  filter_upwards [hFill] with nominal hNominal
  filter_upwards [hNominal, hNative.eventually_const_lt (half_lt_self hβ),
    hHealing.eventually_ge_atTop (1 : ℝ), hHealing.eventually_ge_atTop ((base : ℝ) * nominal),
    hu.eventually_le_const hεu, hPart, hFree, hExchange hCoarse hCoarse₁.le, hExchange hFine hFine₁]
    with i hiFill hiβ hiHealing hiScale hiSmall hiPart hiFree hiCoarse hiFine
  have hDensity := ((tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_lt_const
    (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hiFill, hiPart, hiFree, hiCoarse, hiFine, hDensity]
    with box hbFill hbPart hbFree hbCoarse hbFine hbDensity
  intro b w τ K μ mesh m r n N V hV hValid
  have hZ : 0 < interactionPartitionFunction b w τ := (hbPart 0 (Nat.zero_le _)).2.1
  have hSupport (j : Fin (b.particles + 1)) :
      canonicalFreeEnergy b w τ - μ * ((b.particles : ℝ) - j.val) ≤
        canonicalFreeEnergy (b.withParticles j) w τ := by
    have hj : j.val ≤ b.particles := Nat.le_of_lt_succ j.isLt
    have h := hbFree (b.particles - j.val) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hj, Nat.cast_sub hj] at h
  have huK : w.scatteringLength * K ^ 2 = 1 := by
    have hu' := w.scatteringLength_pos
    change w.scatteringLength * (Real.sqrt w.scatteringLength)⁻¹ ^ 2 = 1
    rw [inv_pow, Real.sq_sqrt hu'.le, mul_inv_cancel₀ hu'.ne']
  have hScale : w.scatteringLength * K ^ 3 = K := by rw [pow_succ, ← mul_assoc, huK, one_mul]
  have hMesh : m = n * N := by
    change base ^ (mesh.fineLevel + mesh.coarseLevel) = base ^ mesh.coarseLevel * base ^ mesh.fineLevel
    rw [Nat.add_comm, pow_add]
  have hWidth : r ≤ K := by
    change torusMeshWidth b.side mesh.siteCount ≤ K
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem.2.le.trans hiScale
  exact hCounts b w τ hiSmall (div_le_div_of_nonneg_right hiβ.le rescaledKineticCoefficient_pos.le)
    hiHealing hScale (hProfile (hρ i)) hZ hbDensity.le hGain.1 hGain.2 hζ hSupport hbCoarse hbFine
    hMesh (mesh.siteCount_pos hBase) V hV hValid hWidth (hbFill mesh V hV hValid)

end
end BoseEinstein
