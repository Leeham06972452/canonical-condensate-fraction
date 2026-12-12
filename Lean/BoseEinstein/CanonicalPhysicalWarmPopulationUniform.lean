import BoseEinstein.CanonicalPhysicalWarmTerminalPopulation
import BoseEinstein.CanonicalSubperiodTerminalPopulationUniform

/-! # Uniform large-window warm terminal population estimates -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal NNReal Topology
open private cartesianCutVolume coherentCountWeight from BoseEinstein.CanonicalTerminalCoherentProjection

noncomputable section

private def warmReferenceCount {β : ℝ} (hβ : 0 < β) (r a : ℝ) : Measure ℕ :=
  cartesianCoherentCountMixture (localClosedCube 0 a)
    ((condensatePhaseLaw r).prod (continuousThermalGaussianProbability hβ : Measure (ContinuousMap Position ℂ)))
    terminalDisplacedField

private def warmReferenceDeviation {β : ℝ} (hβ : 0 < β) (r a : ℝ) : ℝ :=
  ∫ n : ℕ, |(n : ℝ) / a ^ 3 - 1| ∂warmReferenceCount hβ r a

private theorem isProbabilityMeasure_warmReferenceCount {β : ℝ} (hβ : 0 < β) (r a : ℝ) :
    IsProbabilityMeasure (warmReferenceCount hβ r a) := by
  let Q := localClosedCube 0 a
  have hQ : IsCompact Q := isCompact_localClosedCube 0 a
  have : IsFiniteMeasure (cartesianCutVolume Q) :=
    ⟨by rw [cartesianCutVolume, Measure.restrict_apply_univ]; exact hQ.measure_lt_top⟩
  exact isProbabilityMeasure_cartesianCoherentCountMixture _ measurable_terminalDisplacedField
    (integrable_terminalDisplacedField_on_compact hQ)

private theorem tendsto_warmReferenceDeviation {β : ℝ} (hβ : 0 < β) (r : ℝ)
    (hMass : r ^ 2 + zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) = 1) :
    Tendsto (warmReferenceDeviation hβ r) atTop (𝓝 0) := by
  let b := (zetaThreeHalves * β ^ (-(3 / 2 : ℝ))).toNNReal
  have hb : (b : ℝ) = zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) :=
    Real.coe_toNNReal _ (mul_nonneg zetaThreeHalves_pos.le (Real.rpow_nonneg hβ.le _))
  let g := terminalThermalTwoPoint β
  let c (x : Fin 3 → ℝ) := terminalCoherentIntensityCovariance (r ^ 2) (g x)
  let Q (a : ℝ) := localClosedCube 0 a
  have hG := continuousThermalGaussianProbability_terminalGaussianField hβ
  have hQ (a : ℝ) : IsCompact (Q a) := isCompact_localClosedCube 0 a
  have hV (a : ℝ) (ha : 0 ≤ a) : (volume : Measure (Fin 3 → ℝ)).real (Q a) = a ^ 3 := by
    rw [measureReal_def, show Q a = localClosedCube 0 a from rfl, volume_localClosedCube 0 ha,
      ENNReal.toReal_ofReal (pow_nonneg ha _)]
  have hLarge : Tendsto (fun a ↦ (volume : Measure (Fin 3 → ℝ)).real (Q a)) atTop atTop :=
    (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).congr' ((eventually_ge_atTop (0 : ℝ)).mono fun a ha ↦ (hV a ha).symm)
  have hBound (x : Fin 3 → ℝ) : ‖g x‖ ≤ (b : ℝ) := hb.symm ▸ norm_terminalThermalTwoPoint_le hβ x
  have hMom (a : ℝ) := cartesianCoherentCountMixture_terminalGaussian_moments (hQ a) hG r
    (continuous_terminalThermalTwoPoint hβ).measurable hBound
  let (a : ℝ) : IsProbabilityMeasure (warmReferenceCount hβ r a) := isProbabilityMeasure_warmReferenceCount hβ r a
  have h := (tendsto_terminalCount_of_factorialMoments volume Q (fun a ↦ (hQ a).measure_lt_top.ne) hLarge
    (warmReferenceCount hβ r) (fun _ (n : ℕ) ↦ (n : ℝ))
    ((continuous_terminalCoherentIntensityCovariance (r ^ 2)).comp (continuous_terminalThermalTwoPoint hβ)).measurable
    (show 0 ≤ (b : ℝ) ^ 2 + 2 * r ^ 2 * (b : ℝ) by positivity)
    (fun x ↦ norm_terminalCoherentIntensityCovariance_le (sq_nonneg r) (hBound x))
    (tendsto_terminalCoherentIntensityCovariance (r ^ 2) (tendsto_terminalThermalTwoPoint β))
    (fun a ↦ (hMom a).1.1) (fun a ↦ (hMom a).2.1) (fun a ↦ (hMom a).1.2) (fun a ↦ (hMom a).2.2)).2
  rw [hb, hMass] at h
  refine h.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun a ha ↦ ?_)
  change (∫ n : ℕ, |(n : ℝ) / volume.real (Q a) - 1| ∂warmReferenceCount hβ r a) = _
  rw [hV a ha]
  rfl

set_option maxHeartbeats 1700000 in
/-- The actual warm physical terminal population error is small uniformly
over every compact interval above a sufficiently large width. -/
theorem eventually_belowCriticalWarmTerminalPopulationDeviation_uniformWidth
    {ι σ : Type*} {dilute : Filter ι} [NeBot dilute] {large : Filter σ}
    (v : Interaction) (ρ : ι → ℝ) (T : ι → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ dilute (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) dilute (𝓝 θ))
    (A D : σ → ℝ) (hA : Tendsto A large atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in large, ∀ᶠ p in volumeThenDilute dilute ρ, ∀ a ∈ Icc (A s) (D s),
      let B := scaledBox (hρ p.1) p.2
      canonicalSubperiodTerminalCountDeviation B (v.densityDilation (hρ p.1))
        (densityDilationTemperature (hρ p.1) (T p.1)) (zeroTorusTerminalCube B.side a) 1 ≤ ε := by
  let βlim := (4 * Real.pi) / (idealTemperature 1 * θ)
  have hβlim : 0 < βlim := div_pos (mul_pos (by norm_num) Real.pi_pos) (mul_pos (idealTemperature_pos one_pos) hθ)
  let r := Real.sqrt (1 - θ ^ (3 / 2 : ℝ))
  let b := (zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ))).toNNReal
  have hb₀ := mul_nonneg zetaThreeHalves_pos.le (Real.rpow_nonneg hβlim.le (-(3 / 2 : ℝ)))
  have hb : (b : ℝ) = zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ)) := Real.coe_toNNReal _ hb₀
  have hbθ : (b : ℝ) = θ ^ (3 / 2 : ℝ) := by
    have hBeta := (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).2
    have hVar := (((Real.continuousAt_rpow_const βlim (-(3 / 2 : ℝ)) (Or.inl hβlim.ne')).tendsto.comp hBeta).const_mul
      zetaThreeHalves)
    change Tendsto (fun i ↦ zetaThreeHalves * scaledInverseTemperature (ρ i) (T i) ^ (-(3 / 2 : ℝ))) dilute
      (𝓝 (zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ)))) at hVar
    rw [hb]
    exact tendsto_nhds_unique hVar (tendsto_idealDensities_of_reducedTemperature ρ T hρ hWarm).1
  have hMass : r ^ 2 + (b : ℝ) = 1 := by
    rw [hbθ, show r ^ 2 = 1 - θ ^ (3 / 2 : ℝ) from
      Real.sq_sqrt (sub_nonneg.mpr (Real.rpow_lt_one hθ.le hθ₁ (by norm_num : (0 : ℝ) < 3 / 2)).le)]
    ring
  have hLim := (tendsto_warmReferenceDeviation hβlim r (hb ▸ hMass)).eventually_lt_const (half_pos hε)
  obtain ⟨R, hR⟩ := eventually_atTop.1 hLim
  let B (p : ι × Box) := scaledBox (hρ p.1) p.2
  let w (p : ι × Box) := v.densityDilation (hρ p.1)
  let τ (p : ι × Box) := densityDilationTemperature (hρ p.1) (T p.1)
  have hZ := eventually_scaledBox_partition_pos_volumeThenDilute v ρ hρ T hρ₀
  have hDensity := tendsto_scaledBox_density_volumeThenDilute dilute ρ hρ
  have hSide := tendsto_scaledBox_side_volumeThenDilute dilute ρ hρ
  have hG := continuousThermalGaussianProbability_terminalGaussianField hβlim
  have hBound (x : Fin 3 → ℝ) : ‖terminalThermalTwoPoint βlim x‖ ≤ (b : ℝ) := hb.symm ▸ norm_terminalThermalTwoPoint_le hβlim x
  filter_upwards [hA.eventually_gt_atTop 0, hA.eventually_ge_atTop R] with s hA₀ hAs
  refine eventually_canonicalSubperiodTerminalCountDeviation_uniformWidth B w τ hZ hDensity hSide hA₀ hε ?_
  intro a ha
  have ha₀ := hA₀.trans_le ha.1
  let Q := localClosedCube 0 a
  have hQ : IsCompact Q := isCompact_localClosedCube 0 a
  have hV : (volume : Measure (Fin 3 → ℝ)).real Q = a ^ 3 := by
    rw [measureReal_def, show Q = localClosedCube 0 a from rfl, volume_localClosedCube 0 ha₀.le,
      ENNReal.toReal_ofReal (pow_nonneg ha₀.le _)]
  have hMom := (cartesianCoherentCountMixture_terminalGaussian_moments hQ hG r
    (continuous_terminalThermalTwoPoint hβlim).measurable hBound).1
  rw [hMass, hV] at hMom
  have : IsProbabilityMeasure (warmReferenceCount hβlim r a) := isProbabilityMeasure_warmReferenceCount hβlim r a
  have : IsFiniteMeasure (cartesianCutVolume (localHalfOpenCube 0 a)) :=
    ⟨by rw [cartesianCutVolume, restrict_localHalfOpenCube_eq, Measure.restrict_apply_univ]; exact hQ.measure_lt_top⟩
  have hEq : cartesianCoherentCountMixture (localHalfOpenCube 0 a)
      (thermalCoherentAmplitudeLaw hβlim (condensatePhaseLaw r)) localContinuousFieldCartesian =
      warmReferenceCount hβlim r a := by
    rw [cartesianCoherentCountMixture_thermalCoherentAmplitudeLaw]
    apply Measure.ext_of_singleton
    intro j
    simp only [warmReferenceCount, cartesianCoherentCountMixture_apply]
    apply lintegral_congr
    intro p
    unfold coherentCountWeight
    rw [show cartesianCutVolume (localHalfOpenCube 0 a) = cartesianCutVolume (localClosedCube 0 a) from
      restrict_localHalfOpenCube_eq 0 a]
  have hFixed := tendsto_canonicalSubperiodTerminalCountDeviation_zeroCube B w τ hZ hDensity ha₀
    (hSide.eventually_gt_atTop a) (warmReferenceCount hβlim r a) hMom (fun k ↦ by
      have hLaw := belowCriticalWarmNumberLimit_from_physical v ρ T hρ hρ₀ hθ hθ₁ hWarm ⟨a, ha₀⟩ k
      change Tendsto _ _ (𝓝 ((cartesianCoherentCountMixture (localHalfOpenCube 0 a)
        (thermalCoherentAmplitudeLaw hβlim (condensatePhaseLaw r)) localContinuousFieldCartesian).real {k})) at hLaw
      rwa [hEq] at hLaw)
  exact (tendsto_order.1 hFixed).2 _ (hR a (hAs.trans ha.1))

/-- The mean absolute total-count error is uniformly small on the warm
rounded terminal subdivisions in the manuscript’s successive limit. -/
theorem eventually_canonicalSubperiodTerminalCountDeviation_warm_on_roundedMeshes
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    (base : ℕ) {t₀ ε : ℝ} (ht₀ : 0 < t₀) (hwHalf : t₀ ^ (1 / 4 : ℝ) < 1 / 2) (hε : 0 < ε) :
    ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
      let b := scaledBox (hρ i) box
      ∀ {m n : ℕ}, 0 < m → 0 < n →
      let R := torusMeshWidth b.side m
      let w := t₀ ^ (1 / 4 : ℝ)
      let width := torusTerminalCubeWidth b.side m n w
      R ∈ Ico nominal ((base : ℝ) * nominal) → (t₀ ^ 2 * R / 4) ^ 3 ≤ width ^ 3 →
      2 * width ≤ t₀ ^ 2 * R →
      ∀ (site : Fin 3 → Fin m) (cell : Fin 3 → Fin n),
        canonicalSubperiodTerminalCountDeviation b (v.densityDilation (hρ i)) (densityDilationTemperature (hρ i) (T i))
          (torusTerminalCube b.side site w cell) 1 ≤ ε := by
  let A (nominal : ℝ) := t₀ ^ 2 * nominal / 4
  let D (nominal : ℝ) := t₀ ^ 2 * ((base : ℝ) * nominal) / 2
  have hA : Tendsto A atTop atTop := by
    have h := (tendsto_const_mul_atTop_of_pos (by positivity : 0 < t₀ ^ 2 / 4)).2 tendsto_id
    exact h.congr fun x ↦ by dsimp only [A, id]; ring
  have hAll := eventually_belowCriticalWarmTerminalPopulationDeviation_uniformWidth
    v ρ T hρ hρ₀ hθ hθ₁ hWarm A D hA hε
  have hL := tendsto_scaledBox_side_volumeThenDilute atTop ρ hρ
  filter_upwards [eventually_gt_atTop (0 : ℝ), hAll] with nominal hNominal hUniform
  have hBox := hL.eventually_ge_atTop (D nominal)
  filter_upwards [(eventually_volumeThenDilute ρ).1 hUniform, (eventually_volumeThenDilute ρ).1 hBox] with i hi hSide
  filter_upwards [hi, hSide] with box hp hFit
  intro b' m n hm hn R w width hR hWidth₀ hWidth₁ site cell
  have hw₀ : 0 ≤ w := Real.rpow_nonneg ht₀.le _
  have hwidth : 0 < width := torusTerminalCubeWidth_pos b'.side hm hn hwHalf
  have hR₀ : 0 ≤ R := hNominal.le.trans hR.1
  have hBound₀ : A nominal ≤ width := by
    have hLo := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR.1 (sq_nonneg t₀))
      (by norm_num : (0 : ℝ) ≤ 4)
    exact hLo.trans ((pow_le_pow_iff_left₀ (div_nonneg (mul_nonneg (sq_nonneg t₀) hR₀) (by norm_num))
      hwidth.le (by decide : (3 : ℕ) ≠ 0)).1 hWidth₀)
  have hBound₁ : width ≤ D nominal := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    exact (by linear_combination hWidth₁ : width * 2 ≤ t₀ ^ 2 * R).trans
      (mul_le_mul_of_nonneg_left hR.2.le (sq_nonneg t₀))
  rw [canonicalSubperiodTerminalCountDeviation_terminalCube_eq_zero _ _ _ hm hn site cell hw₀ hwHalf
    (hBound₁.trans hFit) 1]
  exact hp width ⟨hBound₀, hBound₁⟩

end
end BoseEinstein
