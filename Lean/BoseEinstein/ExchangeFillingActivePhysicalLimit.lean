import BoseEinstein.ExchangeFillingFilterLimit

/-! The actual phase-zero filling estimate from physical exchange bounds. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped Topology

noncomputable section

/-- A balanced sparse list has negligible work on the healing surface
energy scale. This applies to the actual active attractive excess via the
doubled-field pressure bound. -/
theorem tendsto_exchangeFillingActiveExcess_div_surfaceEnergy
    {ι : Type*} {F : Filter ι} {E h K r probes : ι → ℝ} {C G ν : ℝ}
    (hC : 0 ≤ C) (hν : ν < 1) (hSmall : Tendsto (fun i ↦ r i / K i) F (𝓝 0))
    (hFields : ∀ᶠ i in F, 0 < h i ∧ 0 < r i ∧ 0 < K i ∧
      0 ≤ E i ∧ E i ≤ C * probes i * r i ∧ probes i ≤ h i * G * (K i / r i) ^ ν) :
    Tendsto (fun i ↦ E i / (h i * K i)) F (𝓝 0) := by
  have hPow : Tendsto (fun i ↦ (r i / K i) ^ (1 - ν)) F (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 (1 - ν)
      (Or.inr (sub_nonneg.mpr hν.le))).tendsto.comp hSmall)
    simpa only [Real.zero_rpow (sub_ne_zero.mpr (ne_of_gt hν)), Function.comp_def] using h
  have hLimit : Tendsto (fun i ↦ (C * G) * (r i / K i) ^ (1 - ν)) F (𝓝 0) := by
    simpa only [mul_zero] using hPow.const_mul (C * G)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLimit ?_ ?_
  · exact hFields.mono fun i hi ↦ div_nonneg hi.2.2.2.1 (mul_nonneg hi.1.le hi.2.2.1.le)
  · filter_upwards [hFields] with i hi
    obtain ⟨hh, hr, hk, _, hE, hG⟩ := hi
    have hId : (r i / K i) ^ (1 - ν) = (r i / K i) * (K i / r i) ^ ν := by
      rw [Real.rpow_sub (div_pos hr hk), Real.rpow_one, Real.div_rpow hr.le hk.le,
        Real.div_rpow hk.le hr.le]
      field_simp [(Real.rpow_pos_of_pos hr ν).ne', (Real.rpow_pos_of_pos hk ν).ne']
    apply (div_le_iff₀ (mul_pos hh hk)).mpr
    calc
      E i ≤ C * probes i * r i := hE
      _ ≤ C * (h i * G * (K i / r i) ^ ν) * r i :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG hC) hr.le
      _ = _ := by rw [hId]; field_simp

set_option maxHeartbeats 1600000 in
/-- The physical joint comparison, costs on the healing collar and exact
terminal readout imply filling of the actual tilted path law. The only
limiting thermodynamic input is the auxiliary sharp free-energy lower bound
at convergent thermal and output densities and bounded scaled energy. -/
theorem eventually_exchangeFilling_tiltedTerminalCount_of_physicalCosts
    {ι I : Type*} {F : Filter ι}
    (b : ι → Box) (v : ι → Interaction) (T : ι → Temperature)
    (Q : ∀ i, Set (Torus (b i).side)) (field : ∀ i, Torus (b i).side → ℝ)
    (coupling : ι → ℝ) (tori : ι → Finset I) (H : ι → SideLength)
    (w : ι → Interaction) (trial average : ∀ i, FockSpectralTrial (H i) (w i))
    {u K β thermal excess localCount shell screenCost rotateCost discardCount slope trialErr : ι → ℝ}
    (hβpos : ∀ i, 0 < β i)
    {A R βstar B D countCap kineticCap screenCap slopeCap densityCap δ : ℝ}
    (hβstar : 0 < βstar) (hA : 1 ≤ A) (hR : 1 ≤ R) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hCountCap : 0 ≤ countCap) (hKineticCap : 0 ≤ kineticCap)
    (hScreenCap : 0 ≤ screenCap) (hSlopeCap : 0 ≤ slopeCap)
    (hδ : 0 < δ) (hThermal : ∀ᶠ i in F, 0 ≤ thermal i ∧ thermal i + δ ≤ 1)
    (hu : Tendsto u F (𝓝 0)) (hK : Tendsto K F atTop)
    (hExcess : Tendsto (fun i ↦ excess i / (((tori i).card : ℝ) * K i)) F (𝓝 0))
    (hScale : ∀ᶠ i in F, 0 < (tori i).card ∧ βstar ≤ β i ∧ 0 < u i ∧
      A * K i ≤ (H i).val ∧ (H i).val ≤ R * K i ∧ u i * K i ^ 2 = 1)
    (hBounds : ∀ᶠ i in F, 0 ≤ excess i ∧ 0 ≤ localCount i ∧ 0 ≤ discardCount i ∧
      shell i ≤ B * (((tori i).card : ℝ) * (H i).val ^ 2 * K i) + D * (excess i / u i) ∧
      localCount i ≤ countCap * (((tori i).card : ℝ) * (H i).val ^ 3) ∧
      screenCost i + rotateCost i ≤ kineticCap * u i * shell i ∧
      discardCount i ≤ screenCap * u i ^ 3 * shell i ∧ slope i ≤ slopeCap * u i)
    (hSlope : Tendsto (fun i ↦ slope i / u i - 2 * (1 + thermal i)) F (𝓝 0))
    (hTrialDensity : Tendsto (fun i ↦ (trial i).meanParticles / (H i).val ^ 3) F (𝓝 1))
    (hTrialErr : Tendsto trialErr F (𝓝 0))
    (hCost : kineticCap * (B / A) < (δ / 4) ^ 2) (hShellCost : B / A < δ / 4) :
    let d (i : ι) := (average i).meanParticles / (H i).val ^ 3
    let V (i : ι) := ((tori i).card : ℝ) * (H i).val ^ 3
    let mean (i : ι) := ∫ p, canonicalTerminalCount (b i) (Q i) (fun _ ↦ univ) p
      ∂canonicalStaticFieldTiltedLaw (b i) (v i) (T i) (field i) (coupling i)
    let f (i : ι) := ((average i).rescaledFreeEnergy (hβpos i) / (H i).val ^ 3 +
      idealContinuumLogPressure (β i) / β i) / u i
    let trialFree (i : ι) := ((trial i).rescaledFreeEnergy (hβpos i) / (H i).val ^ 3 +
      idealContinuumLogPressure (β i) / β i) / u i
    (∀ᶠ i in F, d i ∈ Icc 0 densityCap ∧ |d i - mean i / V i| ≤ shell i / V i ∧
      trialFree i ≤ localScatteringPolynomial (thermal i) 1 + trialErr i ∧
      f i - (slope i / u i) * d i ≤
        trialFree i - (slope i / u i) * ((trial i).meanParticles / (H i).val ^ 3) +
          exchangeFillingJointCost (β i) (u i) (V i) (slope i) (excess i) (localCount i)
            (screenCost i) (rotateCost i) (discardCount i)
            (exchangeDiscardPressureBound (tori i) (fun _ ↦ H i) (β i) (u i))) →
    (∀ U : Ultrafilter ι, (U : Filter ι) ≤ F → ∀ b₀ d₀ : ℝ,
      Tendsto thermal (U : Filter ι) (𝓝 b₀) → Tendsto d (U : Filter ι) (𝓝 d₀) →
      (∃ C : ℝ, ∀ᶠ i in (U : Filter ι), f i ≤ C) →
      ∀ ε > 0, ∀ᶠ i in (U : Filter ι), localScatteringPolynomial b₀ d₀ - ε ≤ f i) →
    ∀ᶠ i in F, (thermal i + δ / 2) * V i ≤ mean i := by
  intro d V mean f trialFree hPhysical hLower
  obtain ⟨err, shellErr, hErr, hShellErr, hCostErr, hShellErrBound⟩ :=
    eventually_exchangeFilling_cost_and_collar tori H hβstar hA hR hB hD hCountCap hKineticCap
      hScreenCap hSlopeCap hu hK hExcess hScale hBounds
  have hShell : ∀ᶠ i in F, |d i - mean i / V i| ≤ B / A + shellErr i := by
    filter_upwards [hPhysical, hShellErrBound] with i hi h₁
    exact hi.2.1.trans h₁
  have hBalance : ∀ᶠ i in F, f i - (slope i / u i) * d i ≤
      trialFree i - (slope i / u i) * ((trial i).meanParticles / (H i).val ^ 3) +
        kineticCap * (B / A) + err i := by
    filter_upwards [hPhysical, hCostErr] with i hi h₁
    linarith only [hi.2.2.2, h₁]
  have hFill := eventually_exchangeFilling_of_boundedThermalDensity_filter hδ
    (hThermal.mono fun _ hi ↦ hi.1) (hThermal.mono fun _ hi ↦ hi.2)
    (hPhysical.mono fun _ hi ↦ hi.1) hSlope hTrialDensity hErr hTrialErr hShellErr hShell
    (hPhysical.mono fun _ hi ↦ hi.2.2.1) hBalance hLower hCost hShellCost
  filter_upwards [hFill, hScale] with i hi hSi
  exact (le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hSi.1) (pow_pos (H i).property 3))).mp hi

end
end BoseEinstein
