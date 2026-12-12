import BoseEinstein.ExchangeFillingAuxiliarySharpLower
import BoseEinstein.ExchangeFillingAuxiliaryLocalBudget
import BoseEinstein.CanonicalPhysicalColdLocalLimit

/-! # The cold canonical lower bound at the joint auxiliary scale -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal Topology
open private measurable_constantContinuousAmplitude from BoseEinstein.CanonicalLocalEquilibriumColdLimit

noncomputable section

private theorem canonicalSector_waveCovariance (b : Box) (v : Interaction) (τ : Temperature)
    (hZ : 0 < interactionPartitionFunction b v τ) :
    (canonicalPhysicalSectorTrial b v τ hZ).translationInvariantWaveCovariance := by
  cases v with
  | bounded g => exact canonicalBoundedSectorTrial_waveCovariance b g τ
  | hardSphere a => exact canonicalHardSphereSectorTrial_waveCovariance b a τ hZ

set_option maxHeartbeats 4200000 in
/-- A finite cold canonical sector on a healing-size auxiliary torus obeys
the sharp lower bound at its limiting density. This is a joint limit in the
side length, scattering length, density and inverse temperature. -/
theorem eventually_densityDilation_coldCanonicalFreeEnergy_ge_auxiliary
    {ι : Type*} {l : Filter ι} (v : Interaction)
    (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ l (𝓝 0))
    (B : ι → Box) (β : ι → ℝ) (hβ : ∀ i, 0 < β i)
    (hCold : Tendsto β l atTop) (hL : Tendsto (fun i ↦ (B i).side.val) l atTop)
    {d D M : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hDensity : Tendsto (fun i ↦ (B i).density) l (𝓝 d)) :
    let w (i : ι) := v.densityDilation (hρ i)
    let τ (i : ι) : Temperature := ⟨(β i * rescaledKineticCoefficient)⁻¹,
      inv_pos.mpr (mul_pos (hβ i) rescaledKineticCoefficient_pos)⟩
    let u (i : ι) := ρ i ^ (1 / 3 : ℝ) * v.scatteringLength
    let e (i : ι) := rescaledKineticCoefficient * canonicalSpecificFreeEnergy (B i) (w i) (τ i) +
      idealContinuumLogPressure (β i) / β i
    (∀ i, 0 < interactionPartitionFunction (B i) (w i) (τ i)) →
    (∀ᶠ i in l, u i ^ (-(1 / 2 : ℝ)) ≤ (B i).side.val ∧ (B i).density ≤ D ∧ e i ≤ M * u i) →
    ∀ ε > (0 : ℝ), ∀ᶠ i in l, d ^ 2 - ε ≤ e i / u i := by
  intro w τ u e hZ hData ε hε
  let t (i : ι) := canonicalPhysicalSectorTrial (B i) (w i) (τ i) (hZ i)
  let L (i : ι) := (B i).side
  let s (i : ι) := (t i).asFockTrial
  let P (i : ι) := (L i).val
  let E (i : ι) := e i / u i
  have hu (i : ι) : 0 < u i := mul_pos (Real.rpow_pos_of_pos (hρ i) _) v.scatteringLength_pos
  have hu₀ : Tendsto u l (𝓝 0) := by
    have hPow := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), zero_mul] using
      hPow.mul_const v.scatteringLength
  have hFree (i : ι) : (s i).rescaledFreeEnergy (hβ i) / (L i).val ^ 3 +
        idealContinuumLogPressure (β i) / β i = e i := by
    rw [show (s i).rescaledFreeEnergy (hβ i) = _ from
      canonicalPhysicalSectorTrial_rescaledFreeEnergy_eq (B i) (w i) (hβ i) (hZ i)]
    simp only [e, τ, canonicalSpecificFreeEnergy, L, Box.volume, mul_div_assoc]
  have hN (i : ι) : (s i).meanParticles / (L i).val ^ 3 = (B i).density := by
    exact congrArg (fun x : ℝ ↦ x / (L i).val ^ 3) (t i).asFockTrial_meanParticles
  have hE (i : ι) : Summable (s i).weightedSectorEnergy := (t i).asFockTrial_weightedSectorEnergy_summable
  have hBudget (β₀ : ℝ) (hβlow : ∀ᶠ i in l, β₀ ≤ β i) : ∀ᶠ i in l, β₀ ≤ β i ∧
      u i ^ (-(1 / 2 : ℝ)) ≤ (L i).val ∧ Summable (s i).weightedSectorEnergy ∧
      (s i).meanParticles / (L i).val ^ 3 ≤ D ∧
      (s i).rescaledFreeEnergy (hβ i) / (L i).val ^ 3 +
        idealContinuumLogPressure (β i) / β i ≤ M * u i := by
    filter_upwards [hβlow, hData] with i hi hb
    exact ⟨hi, hb.1, hE i, (hN i).trans_le hb.2.1, (hFree i).trans_le hb.2.2⟩
  have hβ₁ := hCold.eventually_ge_atTop 1
  have hShell (κ : ℝ) (hκ : 0 < κ) (hκ₁ : κ < 1) :
      ∃ C > 0, ∀ {r : ℝ} (hr : 0 < r), r ≤ 1 → ∀ᶠ i in l,
        κ * (s i).auxiliaryAnnularMean hr - C * (r + (u i) ^ 2 / r ^ 3 + (u i) ^ (3 / 16 : ℝ)) ≤ E i := by
    obtain ⟨C, hC, hLo⟩ := exists_eventually_densityDilation_auxiliaryAnnular_freeEnergy_lower
      v ρ hρ hρ₀ L β hβ s one_pos hD hM hκ hκ₁ hL (hBudget 1 hβ₁)
    refine ⟨C, hC, fun {r} hr hr₁ ↦ (hLo hr hr₁).mono fun i hi ↦ ?_⟩
    simpa only [hFree i] using hi.2
  by_cases hd₀ : d = 0
  · obtain ⟨C, hC, hLo⟩ := hShell (1 / 2) (by norm_num) (by norm_num)
    let r := min 1 (ε / (4 * C))
    have hr : 0 < r := lt_min one_pos (div_pos hε (by positivity))
    have hr₁ : r ≤ 1 := min_le_left _ _
    have hCr : C * r ≤ ε / 4 := by
      have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hC)).mp (min_le_right (1 : ℝ) (ε / (4 * C)))
      linarith only [h]
    have hRpow : Tendsto (fun i ↦ (u i) ^ (3 / 16 : ℝ)) l (𝓝 0) := by
      rw [← Real.zero_rpow (by norm_num : (3 / 16 : ℝ) ≠ 0)]
      exact (Real.continuousAt_rpow_const 0 _ (Or.inr (by norm_num))).tendsto.comp hu₀
    have hErr : Tendsto (fun i ↦ C * ((u i) ^ 2 / r ^ 3 + (u i) ^ (3 / 16 : ℝ))) l (𝓝 0) := by
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, add_zero, mul_zero] using
        (((hu₀.pow 2).div_const (r ^ 3)).add hRpow).const_mul C
    filter_upwards [hLo hr hr₁, hErr.eventually_lt_const (half_pos hε)] with i hi he
    rw [hd₀, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_sub]
    have hMean := (s i).auxiliaryAnnularMean_nonneg hr
    linarith only [hi, he, hMean, hCr, hε]
  by_contra hFail
  let bad := l ⊓ 𝓟 {i : ι | E i < d ^ 2 - ε}
  have hBad : NeBot bad := frequently_iff_neBot.mp (by
    simpa only [Filter.Frequently, not_lt] using hFail)
  obtain ⟨U, hU⟩ := exists_ultrafilter_iff.mpr hBad
  let f : Filter ι := U
  have : NeBot f := inferInstanceAs (NeBot (U : Filter ι))
  have hf : f ≤ l := hU.trans inf_le_left
  have hCap : ∀ᶠ i in f, E i < d ^ 2 - ε := hU.trans inf_le_right (mem_principal_self _)
  have hf₀ : 0 < d ^ 2 := sq_pos_of_ne_zero hd₀
  have hKinetic := tendsto_localEquilibrium_kinetic_density_cold L w s u β hu hβ hu₀ hCold hD hM
    (hData.mono fun _ hi ↦ hi.1) (Eventually.of_forall hE)
    ((hBudget 1 hβ₁).mono fun _ hi ↦ hi.2.2.2.1) ((hBudget 1 hβ₁).mono fun _ hi ↦ hi.2.2.2.2)
  obtain ⟨β', mass, r, _, hβ', hm, hm₀, hr, hr₀, hDefect, _⟩ :=
    exists_coldReferenceEntropy_scales L w s (hL.mono_left hf) (hKinetic.mono_left hf)
      (Eventually.of_forall hE) hD (((hBudget 1 hβ₁).mono fun _ hi ↦ hi.2.2.2.1).filter_mono hf)
  let S (i : ι) := weylLowModes (L i) (r i)
  let A (i : ι) := thermalAnnulusModes (L i) (r i) (P i)
  have hMom := eventually_husimiLowField_norm_sq_le_of_density_and_cutoff t
    (Eventually.of_forall fun i ↦ canonicalPhysicalSectorTrial_selectedHusimiWaveStationary _ _ _ (hZ i))
    ((hData.mono fun _ hi ↦ hi.2.1).filter_mono hf) (hL.mono_left hf) hr₀ A
  obtain ⟨μ, hWeak, hInt⟩ := exists_weak_ultrafilterLimit_of_secondMoment_bound U
    (fun i ↦ (t i).husimiLowFieldProbability (S i) (A i)) (D + 1) (by positivity)
    (fun i ↦ (t i).integrable_husimiLowField_norm_sq (S i) (A i)) hMom
  have hrP : ∀ᶠ i in f, r i ≤ P i := by
    filter_upwards [hr₀.eventually_lt_const one_pos, (hL.mono_left hf).eventually_ge_atTop 1] with i hri hPi
    exact hri.le.trans hPi
  obtain ⟨C, hC, hBulk⟩ := exists_canonicalPhysicalSectorTrial_twoTemperature_le one_pos hD hM
  have hBulk' : ∀ᶠ i in f, (2 * canonicalFreeEnergy (B i) (w i) (τ i) -
      canonicalFreeEnergy (B i) (w i) (doubleTemperature (τ i))) / (B i).volume ≤ C := by
    filter_upwards [hData.filter_mono hf, hβ₁.filter_mono hf, (hu₀.mono_left hf).eventually_lt_const one_pos,
      (hL.mono_left hf).eventually_ge_atTop 1] with i hi hbi hui hLi
    exact hBulk (B i) (w i) hbi (hu i) hui.le hLi hi.2.1 hi.2.2 (hZ i)
  let R (j : ℕ) := (1 : ℝ) / (((j + 1 : ℕ) : ℝ))
  have hR (j : ℕ) : 0 < R j := by dsimp only [R]; positivity
  have hR₁ (j : ℕ) : R j ≤ 1 := by
    apply div_le_one_of_le₀
    · exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.succ_ne_zero j)
    · positivity
  have hR₀ : Tendsto R atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1)
  have hBasis (j : ℕ) (i : ι) (S' : Finset (Fin (B i).particles)) :
      ∃ W : Set (Lp ℂ 2 (cutOutsideMeasure (B i) S' (annularScatteringCutCube (R j)))),
        ∃ _ : HilbertBasis W ℂ (Lp ℂ 2 (cutOutsideMeasure (B i) S' (annularScatteringCutCube (R j)))), True := by
    obtain ⟨W, basis, _⟩ := exists_hilbertBasis (𝕜 := ℂ)
      (E := Lp ℂ 2 (cutOutsideMeasure (B i) S' (annularScatteringCutCube (R j))))
    exact ⟨W, basis, trivial⟩
  choose J basis _ using hBasis
  let ν := coldCoherentAmplitudeLaw (μ : Measure ℂ)
  have hLocal (j : ℕ) :
      Tendsto (eventualCanonicalAnnularCut B w τ (hR j) (basis j)) f
        (𝓝 (annularContinuousFieldCoherentMixture (R j) ν)) ∧
      (∫ z : ℂ, ‖z‖ ^ 2 ∂(μ : Measure ℂ)) = d := by
    refine canonicalAnnular_cold_of_weakLowField B w τ hZ hC.le (hL.mono_left hf)
      hβ' hm hm₀ hr hr₀ (hL.mono_left hf) hrP (hDensity.mono_left hf)
      hBulk' μ hInt (hR j) (basis j) hDefect hWeak ?_
    intro η hη
    obtain ⟨N, hTail⟩ := exists_eventually_auxiliaryFockTail_of_densityDilation
      v ρ hρ hρ₀ L β hβ s one_pos hD hM hL
      (fun i ↦ canonicalPhysicalSectorTrial_cellCounts _ _ _ (hZ i))
      (annularScatteringCutSide (hR j)) (hBudget 1 hβ₁) η hη
    refine ⟨N, (hTail.filter_mono hf).mono fun i hi ↦ ?_⟩
    rw [integral_canonicalTerminalNumberLaw_numberTail_eq_fockTail _ _ _ (hZ i)
      ((measurePreserving_localTorusPositionLift (B i).side).measurable
        (measurableSet_annularScatteringCutCube (R j)))]
    exact hi
  have hShell' (κ : ℝ) (hκ : 0 < κ) (hκ₁ : κ < 1) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ∀ᶠ i in f,
        κ * canonicalPhysicalAnnularShellMean (B i) (w i) (τ i) (hZ i) (hR j) -
          C * (R j + (u i) ^ 2 / (R j) ^ 3 + (u i) ^ (3 / 16 : ℝ)) ≤ E i := by
    obtain ⟨C, hC, hLo⟩ := hShell κ hκ hκ₁
    refine ⟨C, hC.le, fun j ↦ ?_⟩
    filter_upwards [(hLo (hR j) (hR₁ j)).filter_mono hf, (hL.mono_left hf).eventually_ge_atTop 1] with i hi hLi
    unfold canonicalPhysicalAnnularShellMean
    rw [(t i).annularScattering_unitCube_eq_of_waveCovariance
      (canonicalSector_waveCovariance (B i) (w i) (τ i) (hZ i)) hLi (hR j)]
    exact hi
  obtain ⟨h4, hMoment⟩ := canonicalPhysicalQuartic_le_of_annular_limits B w τ hZ (hL.mono_left hf)
    ν (coldCoherentAmplitudeLaw_stationary (μ : Measure ℂ)) R hR hR₀ basis
    (fun j ↦ (hLocal j).1) u E (hu₀.mono_left hf) (fun i ↦ (hu i).le) (le_max_left 0 (d ^ 2 - ε))
    (fun η hη ↦ hCap.mono fun _ hi ↦ hi.le.trans ((le_max_right _ _).trans (le_add_of_nonneg_right hη.le))) hShell'
  have hTest : Measurable (fun φ : ContinuousMap Position ℂ ↦ ‖φ 0‖ ^ 4) :=
    (ContinuousMap.measurable_eval 0).norm.pow_const 4
  change Integrable _ (coldCoherentAmplitudeLaw (μ : Measure ℂ)) at h4
  rw [coldCoherentAmplitudeLaw, integrable_map_measure hTest.aestronglyMeasurable
    measurable_constantContinuousAmplitude.aemeasurable] at h4
  change Integrable (fun z : ℂ ↦ ‖z‖ ^ 4) (μ : Measure ℂ) at h4
  change (∫ φ : ContinuousMap Position ℂ, ‖φ 0‖ ^ 4 ∂coldCoherentAmplitudeLaw (μ : Measure ℂ)) ≤ _ at hMoment
  rw [coldCoherentAmplitudeLaw, integral_map measurable_constantContinuousAmplitude.aemeasurable
    hTest.aestronglyMeasurable] at hMoment
  have hVariance := coherentQuartic_eq_localScatteringPolynomial_add_variance (μ : Measure ℂ) id
    (b := 0) hInt h4 (by simpa only [id_eq, sub_zero] using (hLocal 0).2)
  have hSquare : d ^ 2 = localScatteringPolynomial 0 d := by unfold localScatteringPolynomial; ring
  have hLower : d ^ 2 ≤ ∫ z : ℂ, ‖z‖ ^ 4 ∂(μ : Measure ℂ) := by
    rw [hSquare]
    simp only [id_eq, sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, add_zero] at hVariance
    rw [hVariance]
    exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)
  change (∫ z : ℂ, ‖z‖ ^ 4 ∂(μ : Measure ℂ)) ≤ _ at hMoment
  exact (not_lt_of_ge (hLower.trans hMoment)) (max_lt hf₀ (sub_lt_self _ hε))

end
end BoseEinstein
