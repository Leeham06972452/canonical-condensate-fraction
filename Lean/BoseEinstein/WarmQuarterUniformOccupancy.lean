import BoseEinstein.WarmQuarterOccupancyFromNativeAuxiliary

/-! The local comparison scale and coarse occupancy constant precede the probe gain. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness OAI.HardSphere
open scoped Topology

noncomputable section

set_option maxHeartbeats 2700000 in
private theorem exists_warmQuarterUniformCoarseOccupancy_densityDilation_of_nativeAuxiliary
    (v : Interaction) {D β₀ : ℝ} (hD : 0 ≤ D) (hβ₀ : 0 < β₀) :
    ∃ l₀ u₀ mass : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 < u₀ ∧ 0 ≤ mass ∧
      ∀ gain : ℝ, 0 ≤ gain → ∀ {ρ : ℝ} (hρ : 0 < ρ) (b : Box) (τ : Temperature) {K μ : ℝ},
        let w := v.densityDilation hρ
        let u := w.scatteringLength
        u ≤ u₀ → 1 ≤ K → β₀ ≤ τ.val⁻¹ / rescaledKineticCoefficient → u * K ^ 2 = 1 →
        0 < interactionPartitionFunction b w τ →
        (∀ j : Fin (b.particles + 1),
          canonicalFreeEnergy b w τ - μ * ((b.particles : ℝ) - j.val) ≤
            canonicalFreeEnergy (b.withParticles j) w τ) →
        ∀ {m : ℕ} (S : Finset (Child m)), WarmRoundedQuarterNativeAuxiliary D l₀ gain b w τ K μ S →
          WarmRoundedQuarterCoarseOccupancy gain mass b w τ K μ S := by
  cases v with
  | hardSphere a =>
    obtain ⟨l₀, mass, u₀, hl₀, hl₁, hMass, hu₀, hCount⟩ :=
      exists_sparseProbeQuarterCoarseMass_of_comparisonAuxiliary hβ₀ hD
    let uSmall := min u₀ (min ((l₀ / 2) ^ 2) (l₀ / 2))
    have huSmall : 0 < uSmall := lt_min hu₀ (lt_min (by positivity) (half_pos hl₀))
    refine ⟨l₀, uSmall, mass, hl₀, hl₁, huSmall, hMass, ?_⟩
    intro gain hGain ρ hρ b τ K μ w u hu hK hβ huK hZ hSupport m S hAux
    let a' : SideLength := ⟨u, w.scatteringLength_pos⟩
    have hw : w = .hardSphere a' := rfl
    have hTiny := hu.trans (min_le_right u₀ _)
    have hu₀' := hu.trans (min_le_left u₀ _)
    have huMesh := hTiny.trans (min_le_left _ (l₀ / 2))
    have huRange : u / 2 ≤ l₀ / 4 := by
      have h := hTiny.trans (min_le_right ((l₀ / 2) ^ 2) _)
      linarith only [h]
    let H := coldExchangeAuxiliarySide K (zero_lt_one.trans_le hK)
    have huScale : u * K ^ 3 = K := by rw [pow_succ, ← mul_assoc, huK, one_mul]
    rw [hw] at hZ hSupport hAux ⊢
    obtain ⟨grid, hGrid, hWidth, hWidth', hAux⟩ := hAux
    refine ⟨grid, hGrid, hWidth, hWidth', ?_⟩
    let : NeZero grid := ⟨hGrid.ne'⟩
    refine hCount b a' H τ hZ S hGain rfl a'.property hu₀' huMesh huRange le_rfl
      hβ hK hWidth hWidth' huScale hSupport ?_
    simpa only [max_eq_right hK] using hAux
  | bounded a =>
    obtain ⟨profile, C, R₀, hMeas, hNonneg, hBound, hSupp, hPos, hProfile⟩ :=
      exists_boundedDensityDilation_scatteringLengthProfile a
    obtain ⟨l₀, mass, u₀, hl₀, hl₁, hMass, hu₀, hCount⟩ :=
      exists_staticFieldCutOneBodyDensity_bounded_coarse_le_of_auxiliaryDefect
        profile hMeas hNonneg hBound hSupp hPos hβ₀ hD
    let uSmall := min u₀ (min ((l₀ / 2) ^ 2) (l₀ / (4 * (|R₀| + 1))))
    have huSmall : 0 < uSmall := lt_min hu₀ (lt_min (by positivity) (by positivity))
    refine ⟨l₀, uSmall, mass, hl₀, hl₁, huSmall, hMass, ?_⟩
    intro gain hGain ρ hρ b τ K μ w u hu hK hβ huK _ hSupport m S hAux
    let a' := a.canonicalDilation (densityDilationScale hρ) (canonicalKineticDilationAmplitude (densityDilationScale hρ))
    have hw : w = .bounded a' := rfl
    have huPos := w.scatteringLength_pos
    have hu₀' := hu.trans (min_le_left u₀ _)
    have hTiny := hu.trans (min_le_right u₀ _)
    have huMesh := hTiny.trans (min_le_left _ (l₀ / (4 * (|R₀| + 1))))
    have hTiny' := (le_div_iff₀ (by positivity : 0 < 4 * (|R₀| + 1))).1
      (hTiny.trans (min_le_right ((l₀ / 2) ^ 2) _))
    have huRange : u * R₀ ≤ l₀ / 4 := calc
      _ ≤ u * (|R₀| + 1) := mul_le_mul_of_nonneg_left
        ((le_abs_self R₀).trans (by linarith only)) huPos.le
      _ ≤ _ := by linarith only [hTiny', show u * (4 * (|R₀| + 1)) = 4 * (u * (|R₀| + 1)) by ring]
    let H := coldExchangeAuxiliarySide K (zero_lt_one.trans_le hK)
    have huScale : u * K ^ 3 = K := by rw [pow_succ, ← mul_assoc, huK, one_mul]
    have hp' : LocalTorusComparisonProfile w profile u R₀ := hProfile hρ
    rw [hw] at hp' hSupport hAux ⊢
    obtain ⟨grid, hGrid, hWidth, hWidth', hAux⟩ := hAux
    refine ⟨grid, hGrid, hWidth, hWidth', ?_⟩
    let : NeZero grid := ⟨hGrid.ne'⟩
    refine hCount b a' H τ (sparseProbeQuarterField_measurable b.side S gain)
      (sparseProbeQuarterField_ae_continuousAt b.side S gain)
      (sparseProbeQuarterField_nonneg b.side S hGain) (sparseProbeQuarterField_le b.side S hGain)
      (-1) (Or.inr rfl) μ hSupport rfl huPos hu₀' huMesh huRange hβ hK hWidth hWidth' huScale hp' ?_
    intro j U hj hE
    let E := staticFieldSectorExcess b (.bounded a') τ (sparseProbeQuarterField b.side S gain) (-1) μ j
    have hAux' : BoundedQuarterCoarseAuxiliary U H (τ.val⁻¹ / rescaledKineticCoefficient)
        K l₀ D E grid a'.scatteringLength := by
      simpa only [H, E, max_eq_right hK, Interaction.scatteringLength] using hAux j U hj hE
    exact hAux'

set_option maxHeartbeats 1800000 in
/-- The microscopic cutoff and coarse mass can be fixed before the quarter
gain, uniformly for all nonnegative gains in the native warm limits. -/
theorem exists_eventually_roundedWarmQuarterUniformCoarseOccupancy_of_nativeAuxiliary
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    (base : ℕ) (ζ : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    ∃ l₀ mass : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 ≤ mass ∧
      ∀ gain : ℝ, 0 ≤ gain →
        EventuallyColdRoundedWitnesses v ρ T hρ base ζ (WarmRoundedQuarterNativeAuxiliary D l₀ gain) →
          EventuallyColdRoundedWitnesses v ρ T hρ base ζ (WarmRoundedQuarterCoarseOccupancy gain mass) := by
  let β := (idealTemperature 1 * θ)⁻¹
  let β₀ := β / 2 / rescaledKineticCoefficient
  have hβ : 0 < β := inv_pos.mpr (mul_pos (idealTemperature_pos one_pos) hθ)
  have hβ₀ : 0 < β₀ := div_pos (half_pos hβ) rescaledKineticCoefficient_pos
  obtain ⟨l₀, u₀, mass, hl₀, hl₁, hu₀, hMass, hCount⟩ :=
    exists_warmQuarterUniformCoarseOccupancy_densityDilation_of_nativeAuxiliary v hD hβ₀
  refine ⟨l₀, mass, hl₀, hl₁, hMass, ?_⟩
  intro gain hGain hAux
  have hNative := (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).1
  have hHealing := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  have hFree := eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  have hu : Tendsto (fun i ↦ (v.densityDilation (hρ i)).scatteringLength) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [Interaction.scatteringLength_densityDilation, Function.comp_apply, zero_mul] using
      h.mul_const v.scatteringLength
  unfold EventuallyColdRoundedWitnesses at hAux ⊢
  filter_upwards [hAux] with nominal hNominal
  filter_upwards [hNominal, hNative.eventually_const_lt (half_lt_self hβ),
    hHealing.eventually_ge_atTop (1 : ℝ), hu.eventually_lt_const hu₀, hPart, hFree]
    with i hiAux hiβ hiHealing hiSmall hiPart hiFree
  filter_upwards [hiAux, hiPart, hiFree] with box hbAux hbPart hbFree
  intro b w τ K μ mesh m r n L V hV hValid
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
  exact hCount gain hGain (hρ i) b τ hiSmall.le hiHealing
    (div_le_div_of_nonneg_right hiβ.le rescaledKineticCoefficient_pos.le) huK hZ hSupport
    (subperiodWitnessSites V hValid) (hbAux mesh V hV hValid)

end
end BoseEinstein

