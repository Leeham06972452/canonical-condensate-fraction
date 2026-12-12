import BoseEinstein.CanonicalPhysicalWarmLocalLimit
import BoseEinstein.CanonicalPhysicalColdLocalLimit
import BoseEinstein.TerminalGaussianCount

/-! # Sharp physical canonical free energy below the critical temperature -/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped ENNReal Topology
open private constantContinuousAmplitude measurable_constantContinuousAmplitude from
  BoseEinstein.CanonicalLocalEquilibriumColdLimit
open private tendsto_volumeThenDilute_fst from BoseEinstein.CanonicalTerminalShortCycleThermodynamic
open private tendsto_coldIdealDensity from BoseEinstein.CanonicalPhysicalColdLocalLimit

noncomputable section

private theorem thermalPhase_quartic_ge {β : ℝ} (hβ : 0 < β)
    (hb : zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) ≤ 1)
    (hInt : Integrable (fun φ : ContinuousMap Position ℂ ↦ ‖φ 0‖ ^ 4)
      (thermalCoherentAmplitudeLaw hβ
        (condensatePhaseLaw (Real.sqrt (1 - zetaThreeHalves * β ^ (-(3 / 2 : ℝ))))))) :
    localScatteringPolynomial (zetaThreeHalves * β ^ (-(3 / 2 : ℝ))) 1 ≤
      ∫ φ : ContinuousMap Position ℂ, ‖φ 0‖ ^ 4 ∂thermalCoherentAmplitudeLaw hβ
        (condensatePhaseLaw (Real.sqrt (1 - zetaThreeHalves * β ^ (-(3 / 2 : ℝ))))) := by
  let b := zetaThreeHalves * β ^ (-(3 / 2 : ℝ))
  let μ := condensatePhaseLaw (Real.sqrt (1 - b))
  let ν : Measure (ContinuousMap Position ℂ) := continuousThermalGaussianProbability hβ
  let P := ∫ φ : ContinuousMap Position ℂ, ‖φ 0‖ ^ 4 ∂thermalCoherentAmplitudeLaw hβ μ
  have hb₀ : 0 ≤ b := mul_nonneg zetaThreeHalves_pos.le (Real.rpow_nonneg hβ.le _)
  have hb' : (b.toNNReal : ℝ) = b := by rw [Real.toNNReal_of_nonneg hb₀]; rfl
  have hRadius : (fun z : ℂ ↦ ‖z‖ ^ 2) =ᵐ[μ] fun _ ↦ 1 - b := by
    have hSq : (Real.sqrt (1 - b)) ^ 2 = 1 - b :=
      Real.sq_sqrt (sub_nonneg.mpr hb)
    filter_upwards [ae_norm_sq_condensatePhaseLaw (Real.sqrt (1 - b))] with z hz
    exact hz.trans hSq
  have h₂ : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) μ :=
    (integrable_const (1 - b)).congr hRadius.symm
  have hMean : (∫ z : ℂ, ‖z‖ ^ 2 ∂μ) = 1 - (b.toNNReal : ℝ) := by
    rw [hb', integral_congr_ae hRadius, integral_const, probReal_univ, one_smul]
  let W (p : ℂ × ℂ) := ENNReal.ofReal (‖p.1 + p.2‖ ^ 4)
  have hW : Measurable W := by fun_prop
  have hMap : (μ.prod ν).map (Prod.map id (fun φ : ContinuousMap Position ℂ ↦ φ 0)) =
      μ.prod (circularGaussian b.toNNReal) := by
    rw [← Measure.map_prod_map μ ν measurable_id (ContinuousMap.measurable_eval 0), Measure.map_id]
    rw [show ν.map (fun φ : ContinuousMap Position ℂ ↦ φ 0) = circularGaussian b.toNNReal from
      continuousThermalGaussianProbability_map_eval hβ 0]
  have hEnergy : (∫⁻ p, W p ∂μ.prod (circularGaussian b.toNNReal)) ≤ ENNReal.ofReal P := by
    rw [← hMap, lintegral_map hW (measurable_id.prodMap (ContinuousMap.measurable_eval 0))]
    have hMeas : Measurable (fun φ : ContinuousMap Position ℂ ↦ ENNReal.ofReal (‖φ 0‖ ^ 4)) :=
      ((ContinuousMap.measurable_eval 0).norm.pow_const 4).ennreal_ofReal
    change (∫⁻ p, ENNReal.ofReal (‖addConstantContinuousField p 0‖ ^ 4) ∂μ.prod ν) ≤ _
    rw [← lintegral_map hMeas measurable_addConstantContinuousField]
    change (∫⁻ φ : ContinuousMap Position ℂ, ENNReal.ofReal (‖φ 0‖ ^ 4)
      ∂thermalCoherentAmplitudeLaw hβ μ) ≤ _
    exact (ofReal_integral_eq_lintegral_ofReal hInt
      (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) _)).ge
  have hP : 0 ≤ P := integral_nonneg (fun _ ↦ pow_nonneg (norm_nonneg _) _)
  simpa only [hb'] using
    (localGaussianScatteringPolynomial_le_and_modulus_of_energy_bound μ id b.toNNReal
      measurable_id h₂ hMean hP hEnergy).1

private theorem coldPhase_quartic_eq :
    (∫ φ : ContinuousMap Position ℂ, ‖φ 0‖ ^ 4 ∂coldCoherentAmplitudeLaw (condensatePhaseLaw 1)) =
      localScatteringPolynomial 0 1 := by
  have hF : Measurable (fun φ : ContinuousMap Position ℂ ↦ ‖φ 0‖ ^ 4) :=
    (ContinuousMap.measurable_eval 0).norm.pow_const 4
  rw [coldCoherentAmplitudeLaw, integral_map measurable_constantContinuousAmplitude.aemeasurable
    hF.aestronglyMeasurable]
  change (∫ z : ℂ, ‖z‖ ^ 4 ∂condensatePhaseLaw 1) = _
  have hOne : (fun z : ℂ ↦ ‖z‖ ^ 4) =ᵐ[condensatePhaseLaw 1] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_norm_sq_condensatePhaseLaw 1] with z hz
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hz]
    norm_num
  rw [integral_congr_ae hOne, integral_const, probReal_univ, one_smul]
  norm_num [localScatteringPolynomial]

set_option maxHeartbeats 4800000 in
private theorem tendsto_scatteringExcess_of_annular_local_limit
    {ι I : Type*} {dilute : Filter ι} {filt : Filter I}
    (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (T : ι → Temperature)
    (hρ₀ : Tendsto ρ dilute (𝓝 0)) {β₀ b₀ : ℝ} (hβ₀ : 0 < β₀)
    (hβ : ∀ᶠ i in dilute, β₀ ≤ scaledInverseTemperature (ρ i) (T i))
    (hb : Tendsto (fun i ↦ zetaThreeHalves * scaledInverseTemperature (ρ i) (T i) ^ (-(3 / 2 : ℝ)))
      dilute (𝓝 b₀)) (hb₀ : b₀ < 1) (hb₀' : 0 ≤ b₀)
    (γ : I → ι × Box) (hγ : Tendsto γ filt (volumeThenDilute dilute ρ))
    (ν : Measure (ContinuousMap Position ℂ)) [IsFiniteMeasure ν]
    (hStationary : ∀ y, ν.map (recenterContinuousField y) = ν)
    (hQuartic : Integrable (fun φ : ContinuousMap Position ℂ ↦ ‖φ 0‖ ^ 4) ν →
      localScatteringPolynomial b₀ 1 ≤ ∫ φ : ContinuousMap Position ℂ, ‖φ 0‖ ^ 4 ∂ν) :
    let B (n : I) := scaledBox (hρ (γ n).1) (γ n).2
    let w (n : I) := v.densityDilation (hρ (γ n).1)
    let τ (n : I) := densityDilationTemperature (hρ (γ n).1) (T (γ n).1)
    (∀ n, 0 < interactionPartitionFunction (B n) (w n) (τ n)) →
    (∀ {r : ℝ} (hr : 0 < r) {J : (n : I) → Finset (Fin (B n).particles) → Type}
      (basis : ∀ n S, HilbertBasis (J n S) ℂ
        (Lp ℂ 2 (cutOutsideMeasure (B n) S (annularScatteringCutCube r)))),
      Tendsto (eventualCanonicalAnnularCut B w τ hr basis) filt
        (𝓝 (annularContinuousFieldCoherentMixture r ν))) →
    Tendsto (fun n ↦ canonicalOriginalScatteringExcess v ρ hρ T (γ n)) filt
      (𝓝 (localScatteringPolynomial b₀ 1)) := by
  intro B w τ hZ hLocal
  let u (n : I) := (ρ (γ n).1) ^ (1 / 3 : ℝ) * v.scatteringLength
  let E (n : I) := canonicalOriginalScatteringExcess v ρ hρ T (γ n)
  let J₀ := localScatteringPolynomial b₀ 1
  have hSide := (tendsto_scaledBox_side_volumeThenDilute dilute ρ hρ).comp hγ
  have hu : Tendsto u filt (𝓝 0) := by
    have hρ' := hρ₀.comp ((tendsto_volumeThenDilute_fst dilute ρ).comp hγ)
    have hPow := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ'
    simpa only [Function.comp_apply, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), zero_mul] using
      hPow.mul_const v.scatteringLength
  have hU (n : I) : 0 ≤ u n :=
    mul_nonneg (Real.rpow_nonneg (hρ (γ n).1).le _) v.scatteringLength_pos.le
  have hJ : 0 < J₀ := by
    have hSquare : 0 < (1 - b₀) ^ 2 := pow_pos (sub_pos.mpr hb₀) 2
    have hMix : 0 ≤ 4 * b₀ * (1 - b₀) := by positivity
    have hThermal : 0 ≤ 2 * b₀ ^ 2 := by positivity
    unfold J₀ localScatteringPolynomial
    nlinarith only [hSquare, hMix, hThermal]
  apply tendsto_order.2
  constructor
  · intro x hx
    by_contra hFails
    let bad := filt ⊓ 𝓟 {n : I | E n ≤ x}
    have hFreq : ∃ᶠ n in filt, E n ≤ x := by
      simpa only [Filter.Frequently, not_le] using hFails
    have : NeBot bad := frequently_iff_neBot.mp hFreq
    have hBad : bad ≤ filt := inf_le_left
    have hCap : ∀ᶠ n in bad, E n ≤ x := mem_inf_of_right (mem_principal_self _)
    let r (j : ℕ) := (1 : ℝ) / (((j + 1 : ℕ) : ℝ))
    have hr (j : ℕ) : 0 < r j := by dsimp only [r]; positivity
    have hr₁ (j : ℕ) : r j ≤ 1 := by
      apply div_le_one_of_le₀
      · exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.succ_ne_zero j)
      · positivity
    have hr₀ : Tendsto r atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1)
    have hBasis (j : ℕ) (n : I) (S : Finset (Fin (B n).particles)) :
        ∃ W : Set (Lp ℂ 2 (cutOutsideMeasure (B n) S (annularScatteringCutCube (r j)))),
          ∃ _ : HilbertBasis W ℂ (Lp ℂ 2 (cutOutsideMeasure (B n) S (annularScatteringCutCube (r j)))),
          True := by
      obtain ⟨W, basis, _⟩ := exists_hilbertBasis (𝕜 := ℂ)
        (E := Lp ℂ 2 (cutOutsideMeasure (B n) S (annularScatteringCutCube (r j))))
      exact ⟨W, basis, trivial⟩
    choose J basis _ using hBasis
    have hShell (κ : ℝ) (hκ : 0 < κ) (hκ₁ : κ < 1) :
        ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ∀ᶠ n in bad,
          κ * canonicalPhysicalAnnularShellMean (B n) (w n) (τ n) (hZ n) (hr j) -
            C * (r j + (u n) ^ 2 / (r j) ^ 3 + (u n) ^ (3 / 16 : ℝ)) ≤ E n := by
      obtain ⟨C, hC, hLower⟩ := canonicalNormalizedScatteringExcess_lower_from_original
        v ρ hρ T hρ₀ hβ₀ hβ hb hb₀ γ (hγ.mono_left hBad) hZ κ hκ hκ₁
      exact ⟨C, hC, fun j ↦ hLower (hr j) (hr₁ j)⟩
    have hCap' (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in bad, E n ≤ max 0 x + ε :=
      hCap.mono fun _ hn ↦ hn.trans ((le_max_right 0 x).trans (le_add_of_nonneg_right hε.le))
    have hAnnular (j : ℕ) : Tendsto (eventualCanonicalAnnularCut B w τ (hr j) (basis j)) bad
        (𝓝 (annularContinuousFieldCoherentMixture (r j) ν)) :=
      (hLocal (r := r j) (hr j) (J := fun n S ↦ J j n S) (basis j)).mono_left hBad
    obtain ⟨hInt, hMoment⟩ := canonicalPhysicalQuartic_le_of_annular_limits B w τ hZ (hSide.mono_left hBad)
      ν hStationary r hr hr₀ basis hAnnular
      u E (hu.mono_left hBad) hU (le_max_left 0 x) hCap' hShell
    exact (not_lt_of_ge ((hQuartic hInt).trans hMoment)) (max_lt hJ hx)
  · intro x hx
    have hε : 0 < (x - J₀) / 2 := half_pos (sub_pos.mpr hx)
    filter_upwards [hγ.eventually
      (canonicalNormalizedScatteringExcess_upper_from_original v ρ hρ T hρ₀ hβ₀ hβ hb hb₀ _ hε)]
      with n hn
    linarith only [hn, hε]

set_option maxHeartbeats 1600000 in
/-- The normalized physical canonical free energy tends to the sharp
scattering coefficient at positive subcritical reduced temperature. -/
theorem tendsto_canonicalOriginalScatteringExcess_warm
    {ι : Type*} {dilute : Filter ι}
    (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (T : ι → Temperature)
    (hρ₀ : Tendsto ρ dilute (𝓝 0)) {βlim : ℝ} (hβlim : 0 < βlim)
    (hWarm : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) dilute (𝓝 βlim))
    (hBelow : zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ)) < 1) :
    Tendsto (canonicalOriginalScatteringExcess v ρ hρ T) (volumeThenDilute dilute ρ)
      (𝓝 (localScatteringPolynomial (zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ))) 1)) := by
  let F := volumeThenDilute dilute ρ
  let C := {p : ι × Box | 0 < interactionPartitionFunction (scaledBox (hρ p.1) p.2)
    (v.densityDilation (hρ p.1)) (densityDilationTemperature (hρ p.1) (T p.1))}
  let k : C → ι × Box := Subtype.val
  have hC : range k ∈ F := by
    rw [show range k = C from Subtype.range_coe]
    exact eventually_scaledBox_partition_pos_volumeThenDilute v ρ hρ T hρ₀
  change Tendsto _ F _
  rw [← map_comap_of_mem hC, tendsto_map'_iff]
  let f := comap k F
  let b₀ := zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ))
  let μ := condensatePhaseLaw (Real.sqrt (1 - b₀))
  let ν := thermalCoherentAmplitudeLaw hβlim μ
  have hb : Tendsto (fun i ↦ zetaThreeHalves * scaledInverseTemperature (ρ i) (T i) ^ (-(3 / 2 : ℝ)))
      dilute (𝓝 b₀) :=
    (((Real.continuousAt_rpow_const βlim (-(3 / 2 : ℝ)) (Or.inl hβlim.ne')).tendsto.comp hWarm).const_mul _)
  have hb₀ : 0 ≤ b₀ := mul_nonneg zetaThreeHalves_pos.le (Real.rpow_nonneg hβlim.le _)
  have hβ := ((tendsto_order.1 hWarm).1 (βlim / 2) (half_lt_self hβlim)).mono fun _ hn ↦ hn.le
  have hk : Tendsto k f F := tendsto_comap
  have hSide := (tendsto_scaledBox_side_volumeThenDilute dilute ρ hρ).comp hk
  refine tendsto_scatteringExcess_of_annular_local_limit v ρ hρ T hρ₀ (half_pos hβlim) hβ hb hBelow hb₀
    k hk ν (thermalCoherentAmplitudeLaw_stationary hβlim μ) (thermalPhase_quartic_ge hβlim hBelow.le)
    (fun p ↦ p.property) ?_
  intro r hr J basis
  apply tendsto_eventualCanonicalAnnularCut _ _ _ hSide hr basis ν
  let Q := {n : C | 1 + 6 * r ≤ (scaledBox (hρ (k n).1) (k n).2).side.val}
  let q : Q → C := Subtype.val
  have hQ : range q ∈ f := by
    rw [show range q = Q from Subtype.range_coe]
    exact hSide.eventually_ge_atTop _
  by_cases hF : NeBot f
  · have : NeBot (comap q f) := hF.comap_of_range_mem hQ
    exact canonicalPhysicalWarmLocalLimit_on_charts v ρ hρ T hρ₀ hβlim hWarm hBelow (k ∘ q)
      (hk.comp tendsto_comap) (annularScatteringCutSide hr) (fun n ↦ (q n).property)
      (fun n ↦ annularScatteringCutCube_subset_fundamental _ n.property) (fun n ↦ basis (q n))
  · rw [not_neBot] at hF
    change Tendsto _ (comap q f) _
    rw [hF, comap_bot]
    exact tendsto_bot

set_option maxHeartbeats 1600000 in
/-- The same normalized physical canonical free energy tends to the
zero-thermal-density scattering coefficient in the cold limit. -/
theorem tendsto_canonicalOriginalScatteringExcess_cold
    {ι : Type*} {dilute : Filter ι}
    (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (T : ι → Temperature)
    (hρ₀ : Tendsto ρ dilute (𝓝 0))
    (hCold : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) dilute atTop) :
    Tendsto (canonicalOriginalScatteringExcess v ρ hρ T) (volumeThenDilute dilute ρ)
      (𝓝 (localScatteringPolynomial 0 1)) := by
  let F := volumeThenDilute dilute ρ
  let C := {p : ι × Box | 0 < interactionPartitionFunction (scaledBox (hρ p.1) p.2)
    (v.densityDilation (hρ p.1)) (densityDilationTemperature (hρ p.1) (T p.1))}
  let k : C → ι × Box := Subtype.val
  have hC : range k ∈ F := by
    rw [show range k = C from Subtype.range_coe]
    exact eventually_scaledBox_partition_pos_volumeThenDilute v ρ hρ T hρ₀
  change Tendsto _ F _
  rw [← map_comap_of_mem hC, tendsto_map'_iff]
  let f := comap k F
  let μ := condensatePhaseLaw 1
  let ν := coldCoherentAmplitudeLaw μ
  have hk : Tendsto k f F := tendsto_comap
  have hSide := (tendsto_scaledBox_side_volumeThenDilute dilute ρ hρ).comp hk
  refine tendsto_scatteringExcess_of_annular_local_limit v ρ hρ T hρ₀ one_pos
    (hCold.eventually_ge_atTop 1) (tendsto_coldIdealDensity hCold) zero_lt_one le_rfl
    k hk ν (coldCoherentAmplitudeLaw_stationary μ) (fun _ ↦ coldPhase_quartic_eq.ge) (fun p ↦ p.property) ?_
  intro r hr J basis
  apply tendsto_eventualCanonicalAnnularCut _ _ _ hSide hr basis ν
  let Q := {n : C | 1 + 6 * r ≤ (scaledBox (hρ (k n).1) (k n).2).side.val}
  let q : Q → C := Subtype.val
  have hQ : range q ∈ f := by
    rw [show range q = Q from Subtype.range_coe]
    exact hSide.eventually_ge_atTop _
  by_cases hF : NeBot f
  · have : NeBot (comap q f) := hF.comap_of_range_mem hQ
    exact canonicalPhysicalColdLocalLimit_on_charts v ρ hρ T hρ₀ hCold (k ∘ q)
      (hk.comp tendsto_comap) (annularScatteringCutSide hr) (fun n ↦ (q n).property)
      (fun n ↦ annularScatteringCutCube_subset_fundamental _ n.property) (fun n ↦ basis (q n))
  · rw [not_neBot] at hF
    change Tendsto _ (comap q f) _
    rw [hF, comap_bot]
    exact tendsto_bot

/-- The normalized bulk value has the same dilute limit as the canonical
values in the successive thermodynamic and dilute limits. -/
theorem tendsto_canonicalBulkScatteringExcess_of_original
    {ι : Type*} {dilute : Filter ι}
    (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (T : ι → Temperature)
    (hPacking : ∀ᶠ i in dilute, CanonicalPacking (v.densityDilation (hρ i)) 2)
    {J : ℝ} (hLimit : Tendsto (canonicalOriginalScatteringExcess v ρ hρ T)
      (volumeThenDilute dilute ρ) (𝓝 J)) :
    Tendsto (fun i ↦
      let w := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      let β := scaledInverseTemperature (ρ i) (T i)
      let u := (ρ i) ^ (1 / 3 : ℝ) * v.scatteringLength
      (rescaledKineticCoefficient * canonicalBulkFreeEnergy w τ 1 + idealContinuumLogPressure β / β) / u)
      dilute (𝓝 J) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hE := (eventually_volumeThenDilute ρ).1
    (Metric.tendsto_nhds.1 hLimit (ε / 2) (half_pos hε))
  filter_upwards [hPacking, hE] with i hi hEi
  let w := v.densityDilation (hρ i)
  let τ := densityDilationTemperature (hρ i) (T i)
  let β := scaledInverseTemperature (ρ i) (T i)
  let u := (ρ i) ^ (1 / 3 : ℝ) * v.scatteringLength
  let G := (rescaledKineticCoefficient * canonicalBulkFreeEnergy w τ 1 + idealContinuumLogPressure β / β) / u
  have hVol := ((canonicalPacking_bulk_limits w τ hi).2 1 ⟨zero_lt_one, one_lt_two⟩).1
  have hVol' : Tendsto (fun B ↦ canonicalOriginalScatteringExcess v ρ hρ T (i, B))
      (thermodynamic (ρ i)) (𝓝 G) := by
    have h := ((hVol.const_mul rescaledKineticCoefficient).add_const
      (idealContinuumLogPressure β / β)).div_const u
    exact h.comp (tendsto_scaledBox (hρ i))
  have := thermodynamic_neBot (hρ i).le
  obtain ⟨B, hBF, hBJ⟩ := ((Metric.tendsto_nhds.1 hVol' (ε / 2) (half_pos hε)).and hEi).exists
  change dist G J < ε
  calc
    dist G J ≤ dist G (canonicalOriginalScatteringExcess v ρ hρ T (i, B)) +
        dist (canonicalOriginalScatteringExcess v ρ hρ T (i, B)) J := dist_triangle _ _ _
    _ < ε := by rw [dist_comm G]; linarith only [hBF, hBJ]

end
end BoseEinstein
