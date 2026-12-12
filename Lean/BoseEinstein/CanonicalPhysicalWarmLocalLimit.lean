import BoseEinstein.CanonicalPhysicalHusimiSaturation
import BoseEinstein.BelowCriticalTemperatureScales

/-! # Warm local convergence in the ordered physical box filter -/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped ENNReal Topology
open private tendsto_volumeThenDilute_fst from BoseEinstein.CanonicalTerminalShortCycleThermodynamic
open private measurable_scalePhase from BoseEinstein.LocalEquilibriumRadiusSaturation

noncomputable section

set_option maxHeartbeats 1600000 in
/-- The true warm fixed-cube state converges to the thermal field with the
independent uniform condensate phase. The input filter may encode the
successive thermodynamic and dilute limits directly. -/
theorem canonicalPhysicalWarmLocalLimit_on_charts
    {ι I : Type*} {dilute : Filter ι} {filt : Filter I} [NeBot filt]
    (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (T : ι → Temperature)
    (hρ₀ : Tendsto ρ dilute (𝓝 0)) {βlim : ℝ} (hβlim : 0 < βlim)
    (hWarm : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) dilute (𝓝 βlim))
    (hBelow : zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ)) < 1)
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
      (𝓝 (halfOpenCoherentMixture A (thermalCoherentAmplitudeLaw hβlim
        (condensatePhaseLaw (Real.sqrt (1 - zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ))))))
        (halfOpenFieldOrbital A measurable_localContinuousFieldCartesian (integrable_sq_localContinuousFieldCartesian A)))) := by
  intro i B w τ Q hZ hSub J basis
  let s (n : I) := canonicalPhysicalSectorTrial (B n) (w n) (τ n) (hZ n)
  let β (n : I) := scaledInverseTemperature (ρ (i n)) (T (i n))
  let u (n : I) := (ρ (i n)) ^ (1 / 3 : ℝ) * v.scatteringLength
  let m (n : I) := (u n) ^ (5 / 4 : ℝ)
  let r (n : I) := (u n) ^ (1 / 4 : ℝ)
  let P (n : I) := (B n).side.val
  have hL := (tendsto_scaledBox_side_volumeThenDilute dilute ρ hρ).comp hγ
  have hDensity := (tendsto_scaledBox_density_volumeThenDilute dilute ρ hρ).comp hγ
  have hMap := (tendsto_volumeThenDilute_fst dilute ρ).comp hγ
  have hβ := ((tendsto_order.1 hWarm).1 (βlim / 2) (half_lt_self hβlim)).mono fun _ hn ↦ hn.le
  have hβSelected : Tendsto β filt (𝓝 βlim) := hWarm.comp hMap
  have hβLower : ∀ᶠ n in filt, βlim / 2 ≤ β n := hMap.eventually hβ
  have hβUpper : ∃ β₁, ∀ᶠ n in filt, β n ≤ β₁ :=
    ⟨βlim + 1, (hβSelected.eventually_lt_const (by linarith)).mono fun _ hn ↦ hn.le⟩
  have hb : Tendsto (fun i ↦ zetaThreeHalves * scaledInverseTemperature (ρ i) (T i) ^ (-(3 / 2 : ℝ))) dilute
      (𝓝 (zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ)))) := by
    exact (((Real.continuousAt_rpow_const βlim (-(3 / 2 : ℝ)) (Or.inl hβlim.ne')).tendsto.comp hWarm).const_mul _)
  have hU (n : I) : 0 < u n := mul_pos (Real.rpow_pos_of_pos (hρ (i n)) _) v.scatteringLength_pos
  have hU₀ : Tendsto u filt (𝓝 0) := by
    have hPow := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp (hρ₀.comp hMap)
    simpa only [Function.comp_apply, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), zero_mul] using
      hPow.mul_const v.scatteringLength
  have hPow {a : ℝ} (ha : 0 < a) : Tendsto (fun n ↦ (u n) ^ a) filt (𝓝 0) := by
    rw [← Real.zero_rpow ha.ne']
    exact (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.comp hU₀
  have hm (n : I) : 0 < m n := Real.rpow_pos_of_pos (hU n) _
  have hm₀ : Tendsto m filt (𝓝 0) := hPow (by norm_num)
  have hr (n : I) : 0 < r n := Real.rpow_pos_of_pos (hU n) _
  have hr₀ : Tendsto r filt (𝓝 0) := hPow (by norm_num)
  have hRate : Tendsto (fun n ↦ u n / (r n) ^ 2) filt (𝓝 0) := by
    refine (hPow (show 0 < (1 / 2 : ℝ) by norm_num)).congr fun n ↦ ?_
    have hSquare : (r n) ^ 2 = (u n) ^ (1 / 2 : ℝ) := by
      unfold r
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hU n).le]
      norm_num
    rw [hSquare, show u n / (u n) ^ (1 / 2 : ℝ) =
      (u n) ^ (1 : ℝ) / (u n) ^ (1 / 2 : ℝ) by rw [Real.rpow_one], ← Real.rpow_sub (hU n)]
    norm_num
  have hPhys := canonicalPhysicalWeyl_inputs_from_original_upper v ρ hρ T hρ₀ (half_pos hβlim)
    hβ hb hBelow γ hγ hZ
  obtain ⟨C, hC, hBulk⟩ := hPhys.1
  have hD := hPhys.2.2.1 hβUpper r hr hRate
  have hDensityBound : ∀ᶠ n in filt, (B n).density ≤ 2 :=
    (hDensity.eventually_lt_const one_lt_two).mono fun _ hn ↦ hn.le
  let S (n : I) := weylLowModes (B n).side (r n)
  let M (n : I) := thermalAnnulusModes (B n).side (r n) (P n)
  let R := Real.sqrt (1 - zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ)))
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  let μ : ProbabilityMeasure ℂ := ⟨condensatePhaseLaw R, inferInstance⟩
  have hMoment := eventually_husimiLowField_norm_sq_le_of_density_and_cutoff s
    (Eventually.of_forall fun n ↦ canonicalPhysicalSectorTrial_selectedHusimiWaveStationary (B n) (w n) (τ n) (hZ n))
    hDensityBound hL hr₀ M
  have hWeak : Tendsto (fun n ↦ (s n).husimiLowFieldProbability (S n) (M n)) filt (𝓝 μ) := by
    refine tendsto_of_unique_weak_ultrafilterLimit_of_secondMoment_bound _ μ (2 + 1) (by norm_num)
      (fun n ↦ (s n).integrable_husimiLowField_norm_sq (S n) (M n)) hMoment ?_
    intro U hU' ν hWeakν hν
    apply Subtype.ext
    exact canonicalPhysicalHusimiSaturation_warm v ρ hρ T hρ₀ (half_pos hβlim) hβ hb hBelow γ (hγ.mono_left hU')
      hβlim rfl (hβSelected.mono_left hU') hr (hr₀.mono_left hU') (hL.mono_left hU')
      ν hν hZ (hRate.mono_left hU') hWeakν
  have hμ : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (μ : Measure ℂ) := by
    change Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (condensatePhaseLaw R)
    unfold condensatePhaseLaw
    refine (integrable_map_measure (g := fun z : ℂ ↦ ‖z‖ ^ 2)
      (continuous_norm.pow 2).measurable.aestronglyMeasurable (measurable_scalePhase R).aemeasurable).2 ?_
    exact (integrable_const (R ^ 2)).congr (Eventually.of_forall fun q ↦ by
      simp only [Function.comp_apply, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hR])
  have hRP : ∀ᶠ n in filt, r n ≤ P n := by
    filter_upwards [hr₀.eventually_lt_const one_pos, hL.eventually_ge_atTop 1] with n hn hPn
    exact hn.le.trans hPn
  exact (canonicalLocalEquilibrium_warm_of_weakLowField A B w τ hSub basis hZ (half_pos hβlim) hβlim hC.le
    hL hβSelected hβLower hm hm₀ hr hr₀ hL hRP hDensity hBulk μ hμ hD hWeak
    (canonicalPhysicalCountTail_from_original_upper v ρ hρ T hρ₀ (half_pos hβlim) hβ hb hBelow γ hγ A hZ)).1

/-- At positive subcritical reduced temperature, the physical state on
each fixed cube converges in the successive thermodynamic and dilute limits. -/
theorem belowCriticalWarmLocalLimit_from_physical
    {ι : Type*} {dilute : Filter ι} [NeBot dilute] (v : Interaction) (ρ : ι → ℝ)
    (T : ι → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ dilute (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) dilute (𝓝 θ)) (A : SideLength) :
    let βlim := (4 * Real.pi) / (idealTemperature 1 * θ)
    let hβlim : 0 < βlim := div_pos (mul_pos (by norm_num) Real.pi_pos) (mul_pos (idealTemperature_pos one_pos) hθ)
    let B (p : ι × Box) := scaledBox (hρ p.1) p.2
    let Q := localHalfOpenCube 0 A.val
    ∃ (J : (p : ι × Box) → Finset (Fin (B p).particles) → Type)
      (basis : ∀ p S, HilbertBasis (J p S) ℂ (Lp ℂ 2 (cutOutsideMeasure (B p) S Q))),
      Tendsto (fun p ↦ if h : A.val ≤ (B p).side.val then
        canonicalCartesianCutExpectation (B p) (measurableSet_localHalfOpenCube 0 A.val)
          (localHalfOpenCube_subset_of_le h) (basis p) (v.densityDilation (hρ p.1))
          (densityDilationTemperature (hρ p.1) (T p.1)) else 0) (volumeThenDilute dilute ρ)
        (𝓝 (halfOpenCoherentMixture A (thermalCoherentAmplitudeLaw hβlim
          (condensatePhaseLaw (Real.sqrt (1 - θ ^ (3 / 2 : ℝ)))))
          (halfOpenFieldOrbital A measurable_localContinuousFieldCartesian (integrable_sq_localContinuousFieldCartesian A)))) := by
  intro βlim hβlim B Q
  let F := volumeThenDilute dilute ρ
  let w (p : ι × Box) := v.densityDilation (hρ p.1)
  let τ (p : ι × Box) := densityDilationTemperature (hρ p.1) (T p.1)
  have hFit := (tendsto_scaledBox_side_volumeThenDilute dilute ρ hρ).eventually_ge_atTop A.val
  have hZ := eventually_scaledBox_partition_pos_volumeThenDilute v ρ hρ T hρ₀
  let C := {p : ι × Box | A.val ≤ (B p).side.val ∧ 0 < interactionPartitionFunction (B p) (w p) (τ p)}
  let k : C → ι × Box := Subtype.val
  have hC : range k ∈ F := by
    rw [show range k = C from Subtype.range_coe]
    exact hFit.and hZ
  have hBeta : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) dilute (𝓝 βlim) :=
    (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).2
  have hb : Tendsto (fun i ↦ zetaThreeHalves * scaledInverseTemperature (ρ i) (T i) ^ (-(3 / 2 : ℝ))) dilute
      (𝓝 (zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ)))) :=
    (((Real.continuousAt_rpow_const βlim (-(3 / 2 : ℝ)) (Or.inl hβlim.ne')).tendsto.comp hBeta).const_mul _)
  have hbEq : zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ)) = θ ^ (3 / 2 : ℝ) :=
    tendsto_nhds_unique hb (tendsto_idealDensities_of_reducedTemperature ρ T hρ hWarm).1
  have hBelow : zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ)) < 1 := by
    rw [hbEq]
    exact Real.rpow_lt_one hθ.le hθ₁ (by norm_num)
  have hBasis (p : ι × Box) (S : Finset (Fin (B p).particles)) :
      ∃ W : Set (Lp ℂ 2 (cutOutsideMeasure (B p) S Q)),
        ∃ _ : HilbertBasis W ℂ (Lp ℂ 2 (cutOutsideMeasure (B p) S Q)), True := by
    obtain ⟨W, basis, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := Lp ℂ 2 (cutOutsideMeasure (B p) S Q))
    exact ⟨W, basis, trivial⟩
  choose J basis _ using hBasis
  refine ⟨fun p S ↦ J p S, basis, ?_⟩
  change Tendsto _ F _
  by_cases hF : NeBot F
  · have : NeBot (comap k F) := hF.comap_of_range_mem hC
    have hState := canonicalPhysicalWarmLocalLimit_on_charts v ρ hρ T hρ₀ hβlim hBeta hBelow k
      (tendsto_comap : Tendsto k (comap k F) F) A (fun p ↦ p.property.2)
      (fun p ↦ localHalfOpenCube_subset_of_le p.property.1) (fun p ↦ basis (k p))
    rw [hbEq] at hState
    have hk : map k (comap k F) = F := map_comap_of_mem hC
    rw [← hk, tendsto_map'_iff]
    exact hState.congr fun p ↦ by
      have hp : A.val ≤ (B (k p)).side.val := p.property.1
      simp only [Function.comp_apply, dite_eq_left hp]
      rfl
  · rw [not_neBot] at hF
    exact hF.symm ▸ tendsto_bot

end
end BoseEinstein
