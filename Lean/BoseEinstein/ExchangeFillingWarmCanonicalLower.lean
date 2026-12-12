import BoseEinstein.ExchangeFillingAuxiliarySharpLower
import BoseEinstein.ExchangeFillingAuxiliaryLocalBudget
import BoseEinstein.CanonicalPhysicalWarmLocalLimit
import BoseEinstein.TerminalGaussianCount

/-! # The warm canonical lower bound at the joint auxiliary scale -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

private theorem thermalCoherentAmplitudeLaw_quartic_ge {β d : ℝ} (hβ : 0 < β)
    (μ : ProbabilityMeasure ℂ)
    (h₂ : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (μ : Measure ℂ))
    (hMean : (∫ z : ℂ, ‖z‖ ^ 2 ∂(μ : Measure ℂ)) = d - zetaThreeHalves * β ^ (-(3 / 2 : ℝ)))
    (hInt : Integrable (fun φ : ContinuousMap Position ℂ ↦ ‖φ 0‖ ^ 4) (thermalCoherentAmplitudeLaw hβ μ)) :
    localScatteringPolynomial (zetaThreeHalves * β ^ (-(3 / 2 : ℝ))) d ≤
      ∫ φ : ContinuousMap Position ℂ, ‖φ 0‖ ^ 4 ∂thermalCoherentAmplitudeLaw hβ μ := by
  let b := zetaThreeHalves * β ^ (-(3 / 2 : ℝ))
  let ν : Measure (ContinuousMap Position ℂ) := continuousThermalGaussianProbability hβ
  let P := ∫ φ : ContinuousMap Position ℂ, ‖φ 0‖ ^ 4 ∂thermalCoherentAmplitudeLaw hβ μ
  have hb₀ : 0 ≤ b := mul_nonneg zetaThreeHalves_pos.le (Real.rpow_nonneg hβ.le _)
  have hb' : (b.toNNReal : ℝ) = b := by rw [Real.toNNReal_of_nonneg hb₀]; rfl
  let W (p : ℂ × ℂ) := ENNReal.ofReal (‖p.1 + p.2‖ ^ 4)
  have hW : Measurable W := by fun_prop
  have hMap : ((μ : Measure ℂ).prod ν).map (Prod.map id (fun φ : ContinuousMap Position ℂ ↦ φ 0)) =
      (μ : Measure ℂ).prod (circularGaussian b.toNNReal) := by
    rw [← Measure.map_prod_map _ ν measurable_id (ContinuousMap.measurable_eval 0), Measure.map_id]
    rw [show ν.map (fun φ : ContinuousMap Position ℂ ↦ φ 0) = circularGaussian b.toNNReal from
      continuousThermalGaussianProbability_map_eval hβ 0]
  have hEnergy : (∫⁻ p, W p ∂(μ : Measure ℂ).prod (circularGaussian b.toNNReal)) ≤ ENNReal.ofReal P := by
    rw [← hMap, lintegral_map hW (measurable_id.prodMap (ContinuousMap.measurable_eval 0))]
    have hMeas : Measurable (fun φ : ContinuousMap Position ℂ ↦ ENNReal.ofReal (‖φ 0‖ ^ 4)) :=
      ((ContinuousMap.measurable_eval 0).norm.pow_const 4).ennreal_ofReal
    change (∫⁻ p, ENNReal.ofReal (‖addConstantContinuousField p 0‖ ^ 4) ∂(μ : Measure ℂ).prod ν) ≤ _
    rw [← lintegral_map hMeas measurable_addConstantContinuousField]
    change (∫⁻ φ : ContinuousMap Position ℂ, ENNReal.ofReal (‖φ 0‖ ^ 4)
      ∂thermalCoherentAmplitudeLaw hβ μ) ≤ _
    exact (ofReal_integral_eq_lintegral_ofReal hInt
      (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) _)).ge
  have hP : 0 ≤ P := integral_nonneg (fun _ ↦ pow_nonneg (norm_nonneg _) _)
  have hMean' : (∫ z : ℂ, ‖z‖ ^ 2 ∂(μ : Measure ℂ)) = d - (b.toNNReal : ℝ) := by
    rw [hb']; exact hMean
  simpa only [hb'] using
    (localGaussianScatteringPolynomial_le_and_modulus_of_energy_bound (μ : Measure ℂ) id b.toNNReal
      measurable_id h₂ hMean' hP hEnergy).1

private theorem canonicalSector_waveCovariance (b : Box) (v : Interaction) (τ : Temperature)
    (hZ : 0 < interactionPartitionFunction b v τ) :
    (canonicalPhysicalSectorTrial b v τ hZ).translationInvariantWaveCovariance := by
  cases v with
  | bounded g => exact canonicalBoundedSectorTrial_waveCovariance b g τ
  | hardSphere a => exact canonicalHardSphereSectorTrial_waveCovariance b a τ hZ

set_option maxHeartbeats 4200000 in
/-- A finite warm canonical sector on a healing-size auxiliary torus obeys
the sharp lower bound at its limiting density. This is a joint limit in the
side length, scattering length, density and inverse temperature. -/
theorem eventually_densityDilation_warmCanonicalFreeEnergy_ge_auxiliary
    {ι : Type*} {l : Filter ι} (v : Interaction)
    (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ l (𝓝 0))
    (B : ι → Box) (β : ι → ℝ) (hβ : ∀ i, 0 < β i)
    {βlim : ℝ} (hβlim : 0 < βlim) (hWarm : Tendsto β l (𝓝 βlim))
    (hL : Tendsto (fun i ↦ (B i).side.val) l atTop)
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
    ∀ ε > (0 : ℝ), ∀ᶠ i in l,
      localScatteringPolynomial (zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ))) d - ε ≤ e i / u i := by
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
  let βstar := βlim / 2
  have hβstar : 0 < βstar := half_pos hβlim
  have hβ₁ : ∀ᶠ i in l, βstar ≤ β i :=
    (hWarm.eventually_const_lt (half_lt_self hβlim)).mono fun _ h ↦ h.le
  have hShell (κ : ℝ) (hκ : 0 < κ) (hκ₁ : κ < 1) :
      ∃ C > 0, ∀ {r : ℝ} (hr : 0 < r), r ≤ 1 → ∀ᶠ i in l,
        κ * (s i).auxiliaryAnnularMean hr - C * (r + (u i) ^ 2 / r ^ 3 + (u i) ^ (3 / 16 : ℝ)) ≤ E i := by
    obtain ⟨C, hC, hLo⟩ := exists_eventually_densityDilation_auxiliaryAnnular_freeEnergy_lower
      v ρ hρ hρ₀ L β hβ s hβstar hD hM hκ hκ₁ hL (hBudget βstar hβ₁)
    refine ⟨C, hC, fun {r} hr hr₁ ↦ (hLo hr hr₁).mono fun i hi ↦ ?_⟩
    simpa only [hFree i] using hi.2
  let b₀ := zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ))
  let P₀ := localScatteringPolynomial b₀ d
  change ∀ᶠ i in l, P₀ - ε ≤ E i
  by_contra hFail
  let bad := l ⊓ 𝓟 {i : ι | E i < P₀ - ε}
  have hBad : NeBot bad := frequently_iff_neBot.mp (by
    simpa only [Filter.Frequently, not_lt] using hFail)
  obtain ⟨U, hU⟩ := exists_ultrafilter_iff.mpr hBad
  let f : Filter ι := U
  have : NeBot f := inferInstanceAs (NeBot (U : Filter ι))
  have hf : f ≤ l := hU.trans inf_le_left
  have hCap : ∀ᶠ i in f, E i < P₀ - ε := hU.trans inf_le_right (mem_principal_self _)
  let mass (i : ι) := u i ^ (5 / 4 : ℝ)
  let r (i : ι) := u i ^ (1 / 4 : ℝ)
  have hPow {a : ℝ} (ha : 0 < a) : Tendsto (fun i ↦ u i ^ a) l (𝓝 0) := by
    rw [← Real.zero_rpow ha.ne']
    exact (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.comp hu₀
  have hm (i : ι) : 0 < mass i := Real.rpow_pos_of_pos (hu i) _
  have hm₀ : Tendsto mass f (𝓝 0) := (hPow (by norm_num)).mono_left hf
  have hr (i : ι) : 0 < r i := Real.rpow_pos_of_pos (hu i) _
  have hr₀ : Tendsto r f (𝓝 0) := (hPow (by norm_num)).mono_left hf
  have hRate : Tendsto (fun i ↦ u i / (r i) ^ 2) f (𝓝 0) := by
    refine ((hPow (show 0 < (1 / 2 : ℝ) by norm_num)).mono_left hf).congr fun i ↦ ?_
    have hSquare : (r i) ^ 2 = (u i) ^ (1 / 2 : ℝ) := by
      unfold r
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hu i).le]
      norm_num
    rw [hSquare, show u i / (u i) ^ (1 / 2 : ℝ) =
      (u i) ^ (1 : ℝ) / (u i) ^ (1 / 2 : ℝ) by rw [Real.rpow_one], ← Real.rpow_sub (hu i)]
    norm_num
  obtain ⟨Cdef, hCdef, hDef⟩ := exists_sharpScattering_defect_le_volume hβstar hD hM
  have hβCap : ∀ᶠ i in l, β i ≤ βlim + 1 :=
    (hWarm.eventually_lt_const (lt_add_one _)).mono fun _ h ↦ h.le
  have hDefect :
      Tendsto (fun i ↦ (ENNReal.ofReal ((s i).idealEntropyDefect
        (idealModeGap (L i) (β i) (mass i)))).toReal / ((B i).volume * (r i) ^ 2)) f (𝓝 0) := by
    have hTop : Tendsto (fun i ↦ (Cdef * (βlim + 1)) * (u i / (r i) ^ 2)) f (𝓝 0) := by
      simpa only [mul_zero] using hRate.const_mul (Cdef * (βlim + 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTop
      (Eventually.of_forall fun i ↦ div_nonneg ENNReal.toReal_nonneg
        (mul_nonneg (B i).volume_pos.le (sq_nonneg _))) ?_
    filter_upwards [(hBudget βstar hβ₁).filter_mono hf, hβCap.filter_mono hf,
      (hu₀.mono_left hf).eventually_lt_const one_pos] with i hi hβi hui
    obtain ⟨hβlo, hHeal, hEi, hN, hFE⟩ := hi
    have hRef := hDef (L i) (w i) (s i) hβlo (hu i) hui.le hHeal hEi hN hFE
    have hRaw := (div_le_iff₀ (hβ i)).1 hRef
    have hBound := hRaw.trans (mul_le_mul_of_nonneg_left hβi
      (mul_nonneg (mul_nonneg hCdef.le (hu i).le) (pow_nonneg (L i).property.le 3)))
    apply (div_le_iff₀ (mul_pos (B i).volume_pos (sq_pos_of_pos (hr i)))).mpr
    have hTo : (ENNReal.ofReal ((s i).idealEntropyDefect
        (idealModeGap (L i) (β i) (mass i)))).toReal ≤
        Cdef * u i * (L i).val ^ 3 * (βlim + 1) := by
      rw [ENNReal.toReal_ofReal']
      exact max_le hBound (mul_nonneg
        (mul_nonneg (mul_nonneg hCdef.le (hu i).le) (pow_nonneg (L i).property.le 3))
        (add_nonneg hβlim.le zero_le_one))
    refine hTo.trans_eq ?_
    change _ = (Cdef * (βlim + 1)) * (u i / (r i) ^ 2) * ((L i).val ^ 3 * (r i) ^ 2)
    field_simp [(hr i).ne']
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
  obtain ⟨C, hC, hBulk⟩ := exists_canonicalPhysicalSectorTrial_twoTemperature_le hβstar hD hM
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
  let ν := thermalCoherentAmplitudeLaw hβlim μ
  have hLocal (j : ℕ) :
      Tendsto (eventualCanonicalAnnularCut B w τ (hR j) (basis j)) f
        (𝓝 (annularContinuousFieldCoherentMixture (R j) ν)) ∧
      (∫ z : ℂ, ‖z‖ ^ 2 ∂(μ : Measure ℂ)) = d - b₀ := by
    refine canonicalAnnular_warm_of_weakLowField B w τ hZ hβstar hβlim hC.le (hL.mono_left hf)
      (hWarm.mono_left hf) (hβ₁.filter_mono hf) hm hm₀ hr hr₀ (hL.mono_left hf) hrP (hDensity.mono_left hf)
      hBulk' μ hInt (hR j) (basis j) hDefect hWeak ?_
    intro η hη
    obtain ⟨N, hTail⟩ := exists_eventually_auxiliaryFockTail_of_densityDilation
      v ρ hρ hρ₀ L β hβ s hβstar hD hM hL
      (fun i ↦ canonicalPhysicalSectorTrial_cellCounts _ _ _ (hZ i))
      (annularScatteringCutSide (hR j)) (hBudget βstar hβ₁) η hη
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
    ν (thermalCoherentAmplitudeLaw_stationary hβlim μ) R hR hR₀ basis
    (fun j ↦ (hLocal j).1) u E (hu₀.mono_left hf) (fun i ↦ (hu i).le) (le_max_left 0 (P₀ - ε))
    (fun η hη ↦ hCap.mono fun _ hi ↦ hi.le.trans ((le_max_right _ _).trans (le_add_of_nonneg_right hη.le))) hShell'
  have hb₀ : 0 < b₀ := mul_pos zetaThreeHalves_pos (Real.rpow_pos_of_pos hβlim _)
  have hExcess : 0 ≤ d - b₀ := by
    rw [← (hLocal 0).2]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hPos : 0 < P₀ := by
    have hD₀ : 0 < d := hb₀.trans_le (sub_nonneg.mp hExcess)
    dsimp only [P₀, localScatteringPolynomial]
    nlinarith only [sq_pos_of_pos hD₀, mul_pos hb₀ (add_pos_of_pos_of_nonneg hD₀ hExcess)]
  have hLower : P₀ ≤ ∫ φ : ContinuousMap Position ℂ, ‖φ 0‖ ^ 4 ∂ν :=
    thermalCoherentAmplitudeLaw_quartic_ge hβlim μ hInt (hLocal 0).2 h4
  exact (not_lt_of_ge (hLower.trans hMoment)) (max_lt hPos (sub_lt_self _ hε))

end
end BoseEinstein
