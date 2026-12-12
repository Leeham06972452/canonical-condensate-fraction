import BoseEinstein.ScatteringLocalSlice

/-!
# Radial densities as scattering shell laws
-/

namespace BoseEinstein

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal

noncomputable section

private theorem map_withDensity_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Measurable f) {g : Y → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    setLIntegral_map hs hg hf]
  rfl

private abbrev PositiveRadius := Ioi (0 : ℝ)
private abbrev DirectionSphere := sphere (0 : Position) 1

private def positiveScatteringPoint (p : PositiveRadius × DirectionSphere) : Position :=
  (p.1 : ℝ) • (p.2 : Position)

private theorem measurable_positiveScatteringPoint : Measurable positiveScatteringPoint :=
  (measurable_subtype_coe.comp measurable_fst).smul (measurable_subtype_coe.comp measurable_snd)

private theorem norm_positiveScatteringPoint (p : PositiveRadius × DirectionSphere) :
    ‖positiveScatteringPoint p‖ = (p.1 : ℝ) := by
  rw [positiveScatteringPoint, norm_smul, norm_eq_of_mem_sphere p.2, mul_one,
    Real.norm_of_nonneg (le_of_lt p.1.property)]

private theorem map_positiveScatteringPoint_volume :
    ((Measure.volumeIoiPow 2).prod positionSphereMeasure).map positiveScatteringPoint = volume := by
  let X := ({(0 : Position)}ᶜ : Set Position)
  let e := homeomorphUnitSphereProd Position
  let μ := (volume : Measure Position).comap (Subtype.val : X → Position)
  have hdim : Module.finrank ℝ Position = 3 := by simp [Position]
  have hp : MeasurePreserving e μ (positionSphereMeasure.prod (Measure.volumeIoiPow 2)) := by
    simpa only [e, μ, positionSphereMeasure, hdim] using
      (Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure Position))
  have he : positiveScatteringPoint ∘ Prod.swap ∘ e = (Subtype.val : X → Position) := by
    funext x
    change ((e x).2 : ℝ) • ((e x).1 : Position) = (x : Position)
    rw [← homeomorphUnitSphereProd_symm_apply_coe Position (e x), e.symm_apply_apply]
  calc
    _ = ((μ.map e).map Prod.swap).map positiveScatteringPoint := by rw [hp.map_eq, Measure.prod_swap]
    _ = μ.map (positiveScatteringPoint ∘ Prod.swap ∘ e) := by
      rw [Measure.map_map measurable_swap hp.measurable,
        Measure.map_map measurable_positiveScatteringPoint (measurable_swap.comp hp.measurable)]
    _ = volume := by
      rw [he]
      dsimp only [μ]
      rw [map_comap_subtype_coe (measurableSet_singleton _).compl, restrict_compl_singleton]

/-- The radial law of a radial position density, including the surface area
and the positive-radius polar Jacobian. -/
def scatteringShellRadiusMeasure (h : ℝ → ℝ≥0∞) : Measure ℝ :=
  positionSphereMeasure univ •
    (((Measure.volumeIoiPow 2).withDensity (fun r : PositiveRadius ↦ h r)).map Subtype.val)

/-- The shell formed by a uniform direction and the associated positive
radius measure is exactly the radial density with respect to volume. -/
theorem scatteringShellLaw_radiusMeasure {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    scatteringShellLaw (scatteringShellRadiusMeasure h) = volume.withDensity (fun x : Position ↦ h ‖x‖) := by
  let ν := (Measure.volumeIoiPow 2).withDensity (fun r : PositiveRadius ↦ h r)
  let p (z : ℝ × DirectionSphere) : Position := z.1 • (z.2 : Position)
  have hp : Measurable p := measurable_fst.smul (measurable_subtype_coe.comp measurable_snd)
  have hσ : positionSphereMeasure univ ≠ 0 := by
    intro h0
    have H := positionSphereMeasure_real_univ
    rw [Measure.real, h0, ENNReal.toReal_zero] at H
    exact (mul_pos (by norm_num) Real.pi_pos).ne' H.symm
  have hProd : (ν.map Subtype.val).prod positionSphereMeasure =
      (ν.prod positionSphereMeasure).map (Prod.map Subtype.val id) := by
    simpa only [Measure.map_id] using
      (Measure.map_prod_map ν positionSphereMeasure measurable_subtype_coe measurable_id)
  change ((positionSphereMeasure univ • ν.map Subtype.val).prod
    ((positionSphereMeasure univ)⁻¹ • positionSphereMeasure)).map p = _
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ENNReal.mul_inv_cancel hσ (measure_ne_top _ _), one_smul, hProd,
    Measure.map_map hp (measurable_subtype_coe.prodMap measurable_id)]
  change (ν.prod positionSphereMeasure).map positiveScatteringPoint = _
  dsimp only [ν]
  have hh' : Measurable (fun r : PositiveRadius ↦ h r) := hh.comp measurable_subtype_coe
  rw [prod_withDensity_left hh']
  have hDensity : (fun z : PositiveRadius × DirectionSphere ↦ h z.1) =
      (fun x : Position ↦ h ‖x‖) ∘ positiveScatteringPoint := by
    funext z
    rw [comp_apply, norm_positiveScatteringPoint]
  have hhNorm : Measurable (fun x : Position ↦ h ‖x‖) := hh.comp continuous_norm.measurable
  rw [hDensity, map_withDensity_comp _ measurable_positiveScatteringPoint hhNorm,
    map_positiveScatteringPoint_volume]

/-- A finite-valued radial kernel density supplies the shell-law identity
in the normalization used by the bounded sector observable. -/
theorem scatteringShellLaw_radiusMeasure_nnreal {h : ℝ → ℝ≥0} (hh : Measurable h) :
    scatteringShellLaw (scatteringShellRadiusMeasure (fun r ↦ (h r : ℝ≥0∞))) =
      volume.withDensity (fun x : Position ↦ (h ‖x‖ : ℝ≥0∞)) :=
  scatteringShellLaw_radiusMeasure hh.coe_nnreal_ennreal

/-- A normalized radial spatial density gives a probability law on radii. -/
theorem isProbabilityMeasure_scatteringShellRadiusMeasure {h : ℝ → ℝ≥0∞} (hh : Measurable h)
    (hMass : (∫⁻ x : Position, h ‖x‖) = 1) : IsProbabilityMeasure (scatteringShellRadiusMeasure h) := by
  let p (z : ℝ × DirectionSphere) : Position := z.1 • (z.2 : Position)
  have hp : Measurable p := measurable_fst.smul (measurable_subtype_coe.comp measurable_snd)
  let μ := scatteringShellRadiusMeasure h
  have hShell : scatteringShellLaw μ univ = μ univ := by
    change ((μ.prod positionSphereProbability).map p) univ = _
    rw [Measure.map_apply hp MeasurableSet.univ, preimage_univ, ← univ_prod_univ, Measure.prod_prod,
      measure_univ (μ := positionSphereProbability), mul_one]
  refine ⟨hShell.symm.trans ?_⟩
  rw [scatteringShellLaw_radiusMeasure hh, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hMass]

/-- Any measurable set supporting the density supports its radius law. -/
theorem ae_mem_scatteringShellRadiusMeasure {h : ℝ → ℝ≥0∞} (hh : Measurable h)
    {s : Set ℝ} (hs : MeasurableSet s) (hZero : ∀ r ∉ s, h r = 0) :
    ∀ᵐ r ∂scatteringShellRadiusMeasure h, r ∈ s := by
  unfold scatteringShellRadiusMeasure
  apply Measure.ae_smul_measure
  apply (ae_map_iff measurable_subtype_coe.aemeasurable hs).2
  exact (ae_withDensity_iff (hh.comp measurable_subtype_coe)).2
    (Eventually.of_forall fun r hr ↦ by by_contra h; exact hr (hZero r h))

/-- Every such radial shell has vanishing spatial first moment. -/
theorem integral_scatteringShellLaw_radiusMeasure_eq_zero {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    (∫ x : Position, x ∂scatteringShellLaw (scatteringShellRadiusMeasure h)) = 0 := by
  rw [scatteringShellLaw_radiusMeasure hh]
  exact integral_position_eq_zero_of_even_density _ (fun x ↦ by rw [norm_neg])

/-- The annulus whose inner boundary is excluded and outer boundary is included. -/
def scatteringAnnulus (r R : ℝ) : Set Position := {x | ‖x‖ ∈ Ioc r R}

theorem measurableSet_scatteringAnnulus (r R : ℝ) : MeasurableSet (scatteringAnnulus r R) :=
  continuous_norm.measurable measurableSet_Ioc

/-- The radial profile of the normalized uniform volume on the annulus. -/
def scatteringAnnulusDensity (r R : ℝ) : ℝ → ℝ≥0 :=
  (Ioc r R).indicator (fun _ ↦ ((volume (scatteringAnnulus r R))⁻¹).toNNReal)

theorem measurable_scatteringAnnulusDensity (r R : ℝ) : Measurable (scatteringAnnulusDensity r R) :=
  measurable_const.indicator measurableSet_Ioc

theorem scatteringAnnulusDensity_le (r R t : ℝ) :
    scatteringAnnulusDensity r R t ≤ ((volume (scatteringAnnulus r R))⁻¹).toNNReal :=
  indicator_le_self' (fun _ _ ↦ zero_le) _

theorem lintegral_scatteringAnnulusDensity {r R : ℝ} (hr : 0 ≤ r) (hR : r < R) :
    (∫⁻ x : Position, (scatteringAnnulusDensity r R ‖x‖ : ℝ≥0∞)) = 1 := by
  let A := scatteringAnnulus r R
  let B : Set Position := {x | r < ‖x‖ ∧ ‖x‖ < R}
  have hOpen : IsOpen B :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let t := (r + R) / 2
  have ht₁ : r < t := by dsimp [t]; linarith only [hR]
  have ht₂ : t < R := by dsimp [t]; linarith only [hR]
  let x : Position := t • EuclideanSpace.basisFun (Fin 3) ℝ 0
  have hx : ‖x‖ = t := by
    rw [show x = t • EuclideanSpace.basisFun (Fin 3) ℝ 0 from rfl, norm_smul,
      (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one, mul_one, Real.norm_of_nonneg (hr.trans ht₁.le)]
  have hv₀ : volume A ≠ 0 := by
    apply ne_of_gt ((hOpen.measure_pos volume ⟨x, show r < ‖x‖ ∧ ‖x‖ < R from hx.symm ▸ ⟨ht₁, ht₂⟩⟩).trans_le ?_)
    exact measure_mono fun _ hy ↦ ⟨hy.1, hy.2.le⟩
  have hSub : A ⊆ closedBall (0 : Position) R := fun y hy ↦
    mem_closedBall.mpr (by simpa only [dist_zero_right] using hy.2)
  have hvTop : volume A ≠ ∞ :=
    ((measure_mono hSub).trans_lt (isCompact_closedBall (0 : Position) R).measure_lt_top).ne
  have hEq : (fun y : Position ↦ (scatteringAnnulusDensity r R ‖y‖ : ℝ≥0∞)) =
      A.indicator (fun _ ↦ (volume A)⁻¹) := by
    funext y
    by_cases hy : y ∈ A
    · rw [scatteringAnnulusDensity, indicator_of_mem (show ‖y‖ ∈ Ioc r R from hy), indicator_of_mem hy]
      exact ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hv₀)
    · rw [scatteringAnnulusDensity, indicator_of_notMem (show ‖y‖ ∉ Ioc r R from hy), indicator_of_notMem hy,
        ENNReal.coe_zero]
  rw [hEq, lintegral_indicator_const (measurableSet_scatteringAnnulus r R), ENNReal.inv_mul_cancel hv₀ hvTop]

/-- The radius law of the normalized uniform volume on the annulus. -/
def scatteringAnnulusRadiusMeasure (r R : ℝ) : Measure ℝ :=
  scatteringShellRadiusMeasure (fun t ↦ (scatteringAnnulusDensity r R t : ℝ≥0∞))

theorem isProbabilityMeasure_scatteringAnnulusRadiusMeasure {r R : ℝ} (hr : 0 ≤ r) (hR : r < R) :
    IsProbabilityMeasure (scatteringAnnulusRadiusMeasure r R) :=
  isProbabilityMeasure_scatteringShellRadiusMeasure (measurable_scatteringAnnulusDensity r R).coe_nnreal_ennreal
    (lintegral_scatteringAnnulusDensity hr hR)

theorem ae_mem_scatteringAnnulusRadiusMeasure (r R : ℝ) :
    ∀ᵐ t ∂scatteringAnnulusRadiusMeasure r R, r < t ∧ t ≤ R := by
  apply ae_mem_scatteringShellRadiusMeasure (measurable_scatteringAnnulusDensity r R).coe_nnreal_ennreal
    measurableSet_Ioc
  intro t ht
  rw [scatteringAnnulusDensity, indicator_of_notMem ht, ENNReal.coe_zero]

/-- The normalized annulus profile has a finite squared integral. -/
theorem exists_scatteringAnnulusDensity_L2_bound {r R : ℝ} (hr : 0 ≤ r) (hR : r < R) :
    ∃ B : ℝ≥0, (∫⁻ x : Position, (scatteringAnnulusDensity r R ‖x‖ : ℝ≥0∞) ^ 2) ≤ (B : ℝ≥0∞) ^ 2 := by
  let C : ℝ≥0 := ((volume (scatteringAnnulus r R))⁻¹).toNNReal
  let B : ℝ≥0 := 1 + C
  let h (x : Position) : ℝ≥0∞ := scatteringAnnulusDensity r R ‖x‖
  have hh : Measurable h :=
    (measurable_scatteringAnnulusDensity r R).coe_nnreal_ennreal.comp continuous_norm.measurable
  have hC (x : Position) : h x ≤ (C : ℝ≥0∞) :=
    ENNReal.coe_le_coe.mpr (scatteringAnnulusDensity_le r R ‖x‖)
  have hB₁ : (1 : ℝ≥0) ≤ B := le_add_of_nonneg_right zero_le
  have hB₂ : C ≤ B := le_add_of_nonneg_left zero_le
  refine ⟨B, ?_⟩
  calc
    (∫⁻ x : Position, (h x) ^ 2) ≤ ∫⁻ x : Position, (C : ℝ≥0∞) * h x :=
      lintegral_mono (fun x ↦ by rw [pow_two]; exact mul_le_mul' (hC x) le_rfl)
    _ = (C : ℝ≥0∞) * 1 := by rw [lintegral_const_mul _ hh, lintegral_scatteringAnnulusDensity hr hR]
    _ ≤ (B : ℝ≥0∞) ^ 2 := by
      rw [pow_two]
      exact mul_le_mul' (ENNReal.coe_le_coe.mpr hB₂) (ENNReal.one_le_coe_iff.mpr hB₁)

end
end BoseEinstein
