import BoseEinstein.CanonicalPhysicalHusimiSaturation
import BoseEinstein.BelowCriticalColdNumberReadout
import BoseEinstein.BelowCriticalTemperatureScales

/-! # Cold local convergence in the ordered physical box filter -/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped ENNReal Topology
open private tendsto_volumeThenDilute_fst from BoseEinstein.CanonicalTerminalShortCycleThermodynamic
open private measurable_scalePhase from BoseEinstein.LocalEquilibriumRadiusSaturation

noncomputable section

private theorem tendsto_coldIdealDensity {ι : Type*} {filt : Filter ι} {β : ι → ℝ}
    (hβ : Tendsto β filt atTop) :
    Tendsto (fun i ↦ zetaThreeHalves * (β i) ^ (-(3 / 2 : ℝ))) filt (𝓝 0) := by
  simpa only [Function.comp_apply, mul_zero] using
    (((tendsto_rpow_neg_atTop (by norm_num : 0 < (3 / 2 : ℝ))).comp hβ).const_mul zetaThreeHalves)

set_option maxHeartbeats 1400000 in
/-- The actual cold fixed-cube state converges in norm on any filter of
physical boxes with the ordered thermodynamic-then-dilute limit. -/
theorem canonicalPhysicalColdLocalLimit_on_charts
    {ι I : Type*} {dilute : Filter ι} {filt : Filter I} [NeBot filt]
    (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (T : ι → Temperature)
    (hρ₀ : Tendsto ρ dilute (𝓝 0))
    (hCold : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) dilute atTop)
    (γ : I → ι × Box) (hγ : Tendsto γ filt (volumeThenDilute dilute ρ)) (A : SideLength) :
    let i (n : I) := (γ n).1
    let B (n : I) := scaledBox (hρ (i n)) (γ n).2
    let w (n : I) := v.densityDilation (hρ (i n))
    let τ (n : I) := densityDilationTemperature (hρ (i n)) (T (i n))
    let Q := localHalfOpenCube 0 A.val
    ∀ (_hZ : ∀ n, 0 < interactionPartitionFunction (B n) (w n) (τ n))
      (hSub : ∀ n, Q ⊆ localHalfOpenCube 0 (B n).side.val)
      {J : (n : I) → Finset (Fin (B n).particles) → Type*}
      (basis : ∀ n S, HilbertBasis (J n S) ℂ (Lp ℂ 2 (cutOutsideMeasure (B n) S Q))),
    Tendsto (fun n ↦ canonicalCartesianCutExpectation (B n) (measurableSet_localHalfOpenCube 0 A.val)
      (hSub n) (basis n) (w n) (τ n)) filt
      (𝓝 (halfOpenCoherentMixture A (coldCoherentAmplitudeLaw (condensatePhaseLaw 1))
        (halfOpenFieldOrbital A measurable_localContinuousFieldCartesian (integrable_sq_localContinuousFieldCartesian A)))) := by
  intro i B w τ Q hZ hSub J basis
  let s (n : I) := canonicalPhysicalSectorTrial (B n) (w n) (τ n) (hZ n)
  let P (n : I) := (B n).side.val
  have hL := (tendsto_scaledBox_side_volumeThenDilute dilute ρ hρ).comp hγ
  have hDensity := (tendsto_scaledBox_density_volumeThenDilute dilute ρ hρ).comp hγ
  have hβ := hCold.eventually_ge_atTop 1
  have hb := tendsto_coldIdealDensity hCold
  have hPhys := canonicalPhysicalWeyl_inputs_from_original_upper v ρ hρ T hρ₀ one_pos hβ hb zero_lt_one γ hγ hZ
  obtain ⟨C, hC, hBulk⟩ := hPhys.1
  have hSelectedCold := hCold.comp ((tendsto_volumeThenDilute_fst dilute ρ).comp hγ)
  have hK := hPhys.2.2.2 hSelectedCold
  have hDensityBound : ∀ᶠ n in filt, (B n).density ≤ 2 :=
    (hDensity.eventually_lt_const one_lt_two).mono fun _ hn ↦ hn.le
  have hN : ∀ᶠ n in filt, (s n).asFockTrial.meanParticles / (B n).side.val ^ 3 ≤ 2 :=
    hDensityBound.mono fun n hn ↦ by
      simpa only [SectorSpectralTrial.asFockTrial_meanParticles, Box.density, Box.volume] using hn
  obtain ⟨β, m, r, _, hβRef, hm, hm₀, hr, hr₀, hD, _⟩ :=
    exists_coldReferenceEntropy_scales (fun n ↦ (B n).side) w (fun n ↦ (s n).asFockTrial) hL hK
      (Eventually.of_forall fun n ↦ (s n).asFockTrial_weightedSectorEnergy_summable) (D := 2) (by norm_num) hN
  let S (n : I) := weylLowModes (B n).side (r n)
  let M (n : I) := thermalAnnulusModes (B n).side (r n) (P n)
  let μ : ProbabilityMeasure ℂ := ⟨condensatePhaseLaw 1, inferInstance⟩
  have hMoment := eventually_husimiLowField_norm_sq_le_of_density_and_cutoff s
    (Eventually.of_forall fun n ↦ canonicalPhysicalSectorTrial_selectedHusimiWaveStationary (B n) (w n) (τ n) (hZ n))
    hDensityBound hL hr₀ M
  have hWeak : Tendsto (fun n ↦ (s n).husimiLowFieldProbability (S n) (M n)) filt (𝓝 μ) := by
    refine tendsto_of_unique_weak_ultrafilterLimit_of_secondMoment_bound _ μ (2 + 1) (by norm_num)
      (fun n ↦ (s n).integrable_husimiLowField_norm_sq (S n) (M n)) hMoment ?_
    intro U hU ν hWeakν hν
    apply Subtype.ext
    exact canonicalPhysicalHusimiSaturation_cold v ρ hρ T hρ₀ one_pos hβ hb zero_lt_one γ (hγ.mono_left hU)
      rfl (hβRef.mono_left hU) hm (hm₀.mono_left hU) hr (hr₀.mono_left hU) (hL.mono_left hU)
      ν hν hZ (hD.mono_left hU) hWeakν
  have hμ : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (μ : Measure ℂ) := by
    change Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (condensatePhaseLaw 1)
    unfold condensatePhaseLaw
    refine (integrable_map_measure (g := fun z : ℂ ↦ ‖z‖ ^ 2)
      (continuous_norm.pow 2).measurable.aestronglyMeasurable (measurable_scalePhase 1).aemeasurable).2 ?_
    exact (integrable_const (1 : ℝ)).congr (Eventually.of_forall fun u ↦ by
      simp only [mul_one, Circle.norm_coe, one_pow, Function.comp_apply, Complex.ofReal_one])
  have hRP : ∀ᶠ n in filt, r n ≤ P n := by
    filter_upwards [hr₀.eventually_lt_const one_pos, hL.eventually_ge_atTop 1] with n hn hPn
    exact hn.le.trans hPn
  exact (canonicalLocalEquilibrium_cold_of_weakLowField A B w τ hSub basis hZ hC.le hL hβRef hm hm₀ hr hr₀
    hL hRP hDensity hBulk μ hμ hD hWeak
    (canonicalPhysicalCountTail_from_original_upper v ρ hρ T hρ₀ one_pos hβ hb zero_lt_one γ hγ A hZ)).1

/-- The original cold gas has the physical fixed-cube local limit in the
successive thermodynamic and dilute limits. -/
theorem belowCriticalColdLocalLimit_from_physical
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0)) :
    BelowCriticalColdLocalLimit v ρ T hρ := by
  intro A Q
  let F := volumeThenDilute atTop ρ
  let B (p : ℕ × Box) := scaledBox (hρ p.1) p.2
  let w (p : ℕ × Box) := v.densityDilation (hρ p.1)
  let τ (p : ℕ × Box) := densityDilationTemperature (hρ p.1) (T p.1)
  have hFit := (tendsto_scaledBox_side_volumeThenDilute atTop ρ hρ).eventually_ge_atTop A.val
  have hZ := eventually_scaledBox_partition_pos_volumeThenDilute v ρ hρ T hρ₀
  let C := {p : ℕ × Box | A.val ≤ (B p).side.val ∧ 0 < interactionPartitionFunction (B p) (w p) (τ p)}
  let k : C → ℕ × Box := Subtype.val
  have hC : range k ∈ F := by
    rw [show range k = C from Subtype.range_coe]
    exact hFit.and hZ
  have hBeta : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) atTop atTop := by
    have hNative := tendsto_nativeInverseTemperature_atTop_of_reducedTemperature_zero ρ T hρ hCold
    have h := Filter.Tendsto.const_mul_atTop (inv_pos.mpr rescaledKineticCoefficient_pos) hNative
    refine h.congr fun i ↦ ?_
    change rescaledKineticCoefficient⁻¹ * ((scaledInverseTemperature (ρ i) (T i) * rescaledKineticCoefficient)⁻¹)⁻¹ = _
    rw [inv_inv, mul_left_comm, inv_mul_cancel₀ rescaledKineticCoefficient_pos.ne', mul_one]
  have hBasis (p : ℕ × Box) (S : Finset (Fin (B p).particles)) :
      ∃ W : Set (Lp ℂ 2 (cutOutsideMeasure (B p) S Q)),
        ∃ _ : HilbertBasis W ℂ (Lp ℂ 2 (cutOutsideMeasure (B p) S Q)), True := by
    obtain ⟨W, basis, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := Lp ℂ 2 (cutOutsideMeasure (B p) S Q))
    exact ⟨W, basis, trivial⟩
  choose J basis _ using hBasis
  refine ⟨fun p S ↦ J p S, basis, ?_⟩
  change Tendsto _ F _
  by_cases hF : NeBot F
  · have : NeBot (comap k F) := hF.comap_of_range_mem hC
    have hState := canonicalPhysicalColdLocalLimit_on_charts v ρ hρ T hρ₀ hBeta k
      (tendsto_comap : Tendsto k (comap k F) F) A (fun p ↦ p.property.2)
      (fun p ↦ localHalfOpenCube_subset_of_le p.property.1) (fun p ↦ basis (k p))
    have hk : map k (comap k F) = F := map_comap_of_mem hC
    rw [← hk, tendsto_map'_iff]
    exact hState.congr fun p ↦ by
      have hp : A.val ≤ (scaledBox (hρ (k p).1) (k p).2).side.val := p.property.1
      simp only [Function.comp_apply, dite_eq_left hp]
  · rw [not_neBot] at hF
    exact hF.symm ▸ tendsto_bot

end
end BoseEinstein
