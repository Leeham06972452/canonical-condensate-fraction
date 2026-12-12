import BoseEinstein.CanonicalAnnularPhysicalSaturation
import BoseEinstein.CanonicalAnnularWeakLimit

/-! # Physical subsequential Husimi phase saturation -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal Topology
open private tendsto_volumeThenDilute_fst from BoseEinstein.CanonicalTerminalShortCycleThermodynamic

noncomputable section

variable {ι I : Type*} {dilute : Filter ι} {filt : Filter I} [NeBot filt]
  (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (T : ι → Temperature)
  (hρ₀ : Tendsto ρ dilute (𝓝 0)) {β₀ b₀ : ℝ} (hβ₀ : 0 < β₀)
  (hβ : ∀ᶠ i in dilute, β₀ ≤ scaledInverseTemperature (ρ i) (T i))
  (hb : Tendsto (fun i ↦ zetaThreeHalves * (scaledInverseTemperature (ρ i) (T i)) ^ (-(3 / 2 : ℝ))) dilute (𝓝 b₀))
  (hb₀ : b₀ < 1) (γ : I → ι × Box) (hγ : Tendsto γ filt (volumeThenDilute dilute ρ))

include hρ₀ hβ₀ hβ hb hb₀ hγ

private theorem canonicalPhysicalAnnularQuartic_and_mean
    (ν : Measure (ContinuousMap Position ℂ)) [IsFiniteMeasure ν] (hb₀' : 0 ≤ b₀)
    (hStationary : ∀ y, ν.map (recenterContinuousField y) = ν) (claim : Prop) :
    let i (n : I) := (γ n).1
    let B (n : I) := scaledBox (hρ (i n)) (γ n).2
    let w (n : I) := v.densityDilation (hρ (i n))
    let τ (n : I) := densityDilationTemperature (hρ (i n)) (T (i n))
    (∀ n, 0 < interactionPartitionFunction (B n) (w n) (τ n)) →
    (∀ {a : ℝ} (ha : 0 < a) {J : (n : I) → Finset (Fin (B n).particles) → Type}
      (basis : ∀ n S, HilbertBasis (J n S) ℂ (Lp ℂ 2 (cutOutsideMeasure (B n) S (annularScatteringCutCube a)))),
      Tendsto (eventualCanonicalAnnularCut B w τ ha basis) filt
        (𝓝 (annularContinuousFieldCoherentMixture a ν)) ∧ claim) →
    (Integrable (fun ψ : ContinuousMap Position ℂ ↦ ‖ψ 0‖ ^ 4) ν ∧
      (∫ ψ : ContinuousMap Position ℂ, ‖ψ 0‖ ^ 4 ∂ν) ≤ localScatteringPolynomial b₀ 1) ∧ claim := by
  intro i B w τ hZ hAnn
  let a (j : ℕ) := (1 : ℝ) / (((j + 1 : ℕ) : ℝ))
  have ha (j : ℕ) : 0 < a j := by dsimp only [a]; positivity
  have ha₁ (j : ℕ) : a j ≤ 1 := by
    apply div_le_one_of_le₀
    · exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.succ_ne_zero j)
    · positivity
  have ha₀ : Tendsto a atTop (𝓝 0) := (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1)
  have hBasis (j : ℕ) (n : I) (S : Finset (Fin (B n).particles)) :
      ∃ W : Set (Lp ℂ 2 (cutOutsideMeasure (B n) S (annularScatteringCutCube (a j)))),
        ∃ _ : HilbertBasis W ℂ (Lp ℂ 2 (cutOutsideMeasure (B n) S (annularScatteringCutCube (a j)))), True := by
    obtain ⟨W, basis, _⟩ := exists_hilbertBasis (𝕜 := ℂ)
      (E := Lp ℂ 2 (cutOutsideMeasure (B n) S (annularScatteringCutCube (a j))))
    exact ⟨W, basis, trivial⟩
  choose J basis _ using hBasis
  exact ⟨canonicalPhysicalQuartic_le_from_original v ρ hρ T hρ₀ hβ₀ hβ hb hb₀ hb₀' γ hγ ν hStationary
    a ha ha₁ ha₀ hZ basis (fun j ↦ (hAnn (ha j) (basis j)).1), (hAnn (ha 0) (basis 0)).2⟩

set_option maxHeartbeats 1200000 in
/-- Every weak cluster law of the actual warm low Husimi field is the
uniform phase law at the transverse condensate radius. -/
theorem canonicalPhysicalHusimiSaturation_warm
    {βlim : ℝ} (hβlim : 0 < βlim) (hVariance : b₀ = zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ)))
    (hβLimit : Tendsto (fun n ↦ scaledInverseTemperature (ρ (γ n).1) (T (γ n).1)) filt (𝓝 βlim))
    {r P : I → ℝ} (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r filt (𝓝 0)) (hP : Tendsto P filt atTop)
    (μ : ProbabilityMeasure ℂ) (hμ : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (μ : Measure ℂ)) :
    let i (n : I) := (γ n).1
    let B (n : I) := scaledBox (hρ (i n)) (γ n).2
    let w (n : I) := v.densityDilation (hρ (i n))
    let τ (n : I) := densityDilationTemperature (hρ (i n)) (T (i n))
    let u (n : I) := (ρ (i n)) ^ (1 / 3 : ℝ) * v.scatteringLength
    ∀ hZ : ∀ n, 0 < interactionPartitionFunction (B n) (w n) (τ n),
      let s (n : I) := canonicalPhysicalSectorTrial (B n) (w n) (τ n) (hZ n)
      Tendsto (fun n ↦ u n / (r n) ^ 2) filt (𝓝 0) →
      Tendsto (fun n ↦ (s n).husimiLowFieldProbability (weylLowModes (B n).side (r n))
        (thermalAnnulusModes (B n).side (r n) (P n))) filt (𝓝 μ) →
      (μ : Measure ℂ) = condensatePhaseLaw (Real.sqrt (1 - b₀)) := by
  intro i B w τ u hZ s hRate hWeak
  let β (n : I) := scaledInverseTemperature (ρ (i n)) (T (i n))
  let m (n : I) := (u n) ^ (5 / 4 : ℝ)
  have hU₀ : Tendsto u filt (𝓝 0) := by
    have hρ' := hρ₀.comp ((tendsto_volumeThenDilute_fst dilute ρ).comp hγ)
    have hPow := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ'
    simpa only [Function.comp_apply, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), zero_mul] using
      hPow.mul_const v.scatteringLength
  have hm (n : I) : 0 < m n := Real.rpow_pos_of_pos
    (mul_pos (Real.rpow_pos_of_pos (hρ (i n)) _) v.scatteringLength_pos) _
  have hm₀ : Tendsto m filt (𝓝 0) := by
    rw [← Real.zero_rpow (by norm_num : (5 / 4 : ℝ) ≠ 0)]
    exact (Real.continuousAt_rpow_const 0 (5 / 4 : ℝ) (Or.inr (by norm_num))).tendsto.comp hU₀
  have hL := (tendsto_scaledBox_side_volumeThenDilute dilute ρ hρ).comp hγ
  have hDensity := (tendsto_scaledBox_density_volumeThenDilute dilute ρ hρ).comp hγ
  have hβLower := hγ.eventually (eventually_canonicalPhysicalWeyl_freeEnergy_inputs v ρ hρ T hρ₀ hβ₀ hβ hb hb₀)
  have hPhys := canonicalPhysicalWeyl_inputs_from_original_upper v ρ hρ T hρ₀ hβ₀ hβ hb hb₀ γ hγ hZ
  obtain ⟨C, hC, hBulk⟩ := hPhys.1
  have hCapβ : ∃ β₁ : ℝ, ∀ᶠ n in filt, β n ≤ β₁ :=
    ⟨βlim + 1, (hβLimit.eventually_lt_const (by linarith)).mono fun _ hn ↦ hn.le⟩
  have hD := hPhys.2.2.1 hCapβ r hr hRate
  have hRP : ∀ᶠ n in filt, r n ≤ P n := by
    filter_upwards [hr₀.eventually_lt_const one_pos, hP.eventually_ge_atTop 1] with n hn hPn
    exact hn.le.trans hPn
  have hb₀' : 0 ≤ b₀ := hVariance.symm ▸ mul_nonneg zetaThreeHalves_pos.le (Real.rpow_nonneg hβlim.le _)
  obtain ⟨⟨hInt, hQuartic⟩, hMean⟩ := canonicalPhysicalAnnularQuartic_and_mean v ρ hρ T hρ₀ hβ₀ hβ hb hb₀ γ hγ
    (thermalCoherentAmplitudeLaw hβlim μ) hb₀' (thermalCoherentAmplitudeLaw_stationary hβlim μ)
    ((∫ z : ℂ, ‖z‖ ^ 2 ∂(μ : Measure ℂ)) = 1 - zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ))) hZ (fun {_} ha {_} basis ↦
      canonicalAnnular_warm_of_weakLowField B w τ hZ hβ₀ hβlim hC.le hL hβLimit (hβLower.mono fun _ hn ↦ hn.1)
        hm hm₀ hr hr₀ hP hRP hDensity hBulk μ hμ ha basis hD hWeak
        (canonicalPhysicalCountTail_from_original_upper v ρ hρ T hρ₀ hβ₀ hβ hb hb₀ γ hγ (annularScatteringCutSide ha) hZ))
  have hRot := measure_map_rotation_eq_of_husimi_weak_limit s (fun n ↦ weylLowModes (B n).side (r n))
    (fun n ↦ thermalAnnulusModes (B n).side (r n) (P n)) hWeak
  rw [hVariance] at hQuartic ⊢
  exact condensatePhaseLaw_eq_of_warmCoherentQuartic hβlim μ hRot hμ hMean hInt hQuartic

set_option maxHeartbeats 1200000 in
/-- Every cold weak Husimi cluster law is the uniform phase law of unit
radius when the reference entropy vanishes at the chosen momentum scale. -/
theorem canonicalPhysicalHusimiSaturation_cold
    (hVariance : b₀ = 0) {β m r P : I → ℝ} (hβLimit : Tendsto β filt atTop)
    (hm : ∀ n, 0 < m n) (hm₀ : Tendsto m filt (𝓝 0))
    (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r filt (𝓝 0)) (hP : Tendsto P filt atTop)
    (μ : ProbabilityMeasure ℂ) (hμ : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (μ : Measure ℂ)) :
    let i (n : I) := (γ n).1
    let B (n : I) := scaledBox (hρ (i n)) (γ n).2
    let w (n : I) := v.densityDilation (hρ (i n))
    let τ (n : I) := densityDilationTemperature (hρ (i n)) (T (i n))
    ∀ hZ : ∀ n, 0 < interactionPartitionFunction (B n) (w n) (τ n),
      let s (n : I) := canonicalPhysicalSectorTrial (B n) (w n) (τ n) (hZ n)
      Tendsto (fun n ↦ (ENNReal.ofReal ((s n).asFockTrial.idealEntropyDefect
        (idealModeGap (B n).side (β n) (m n)))).toReal / ((B n).volume * r n ^ 2)) filt (𝓝 0) →
      Tendsto (fun n ↦ (s n).husimiLowFieldProbability (weylLowModes (B n).side (r n))
        (thermalAnnulusModes (B n).side (r n) (P n))) filt (𝓝 μ) →
      (μ : Measure ℂ) = condensatePhaseLaw 1 := by
  intro i B w τ hZ s hD hWeak
  have hL := (tendsto_scaledBox_side_volumeThenDilute dilute ρ hρ).comp hγ
  have hDensity := (tendsto_scaledBox_density_volumeThenDilute dilute ρ hρ).comp hγ
  obtain ⟨C, hC, hBulk⟩ := (canonicalPhysicalWeyl_inputs_from_original_upper v ρ hρ T hρ₀ hβ₀ hβ hb hb₀ γ hγ hZ).1
  have hRP : ∀ᶠ n in filt, r n ≤ P n := by
    filter_upwards [hr₀.eventually_lt_const one_pos, hP.eventually_ge_atTop 1] with n hn hPn
    exact hn.le.trans hPn
  obtain ⟨⟨hInt, hQuartic⟩, hMean⟩ := canonicalPhysicalAnnularQuartic_and_mean v ρ hρ T hρ₀ hβ₀ hβ hb hb₀ γ hγ
    (coldCoherentAmplitudeLaw μ) hVariance.ge (coldCoherentAmplitudeLaw_stationary μ)
    ((∫ z : ℂ, ‖z‖ ^ 2 ∂(μ : Measure ℂ)) = 1) hZ (fun {_} ha {_} basis ↦
      canonicalAnnular_cold_of_weakLowField B w τ hZ hC.le hL hβLimit hm hm₀ hr hr₀ hP hRP
        hDensity hBulk μ hμ ha basis hD hWeak
        (canonicalPhysicalCountTail_from_original_upper v ρ hρ T hρ₀ hβ₀ hβ hb hb₀ γ hγ (annularScatteringCutSide ha) hZ))
  have hRot := measure_map_rotation_eq_of_husimi_weak_limit s (fun n ↦ weylLowModes (B n).side (r n))
    (fun n ↦ thermalAnnulusModes (B n).side (r n) (P n)) hWeak
  rw [hVariance] at hQuartic
  simpa only [Real.sqrt_one] using condensatePhaseLaw_eq_of_coldCoherentQuartic μ hRot hμ hMean hInt hQuartic

end
end BoseEinstein
