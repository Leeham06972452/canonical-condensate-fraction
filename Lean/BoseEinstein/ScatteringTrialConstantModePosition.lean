import BoseEinstein.ScatteringTrialFiniteCoherent
import BoseEinstein.CoherentPoissonPositionMixture
import BoseEinstein.OccupationBasis

/-!
# The torus position process of the displaced constant mode

The oscillator number probabilities weight the uniform position law in
each sector. Their position mixture is the Cox process of the Gaussian
constant orbital, in the same physical volume convention as the trial.
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace ComplexConjugate BigOperators

noncomputable section

private theorem torus_volume_univ (L : SideLength) :
    (volume : Measure (Torus L)) univ = ENNReal.ofReal (L.val ^ 3) := by
  have h : (volume : Measure (AddCircle L.val)) univ = ENNReal.ofReal L.val := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, Measure.smul_apply, measure_univ, smul_eq_mul,
      mul_one]
  change (Measure.pi (fun _ : Fin 3 ↦ (volume : Measure (AddCircle L.val)))) univ = _
  rw [Measure.pi_univ]
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (ENNReal.ofReal_pow L.property.le _).symm

/-- The constant coherent amplitude in the physical torus of side `L`. -/
def scatteringConstantModeAmplitude (L : SideLength) (z : ℂ) (_ : Torus L) : ℂ :=
  z * ((Real.sqrt (L.val ^ 3))⁻¹ : ℝ)

theorem scatteringConstantModeAmplitude_eq_planeWave (L : SideLength) (z : ℂ) (x : Torus L) :
    scatteringConstantModeAmplitude L z x = z * planeWave L 0 x := by
  simp [scatteringConstantModeAmplitude, planeWave]

private theorem continuous_scatteringConstantModeAmplitude (L : SideLength) :
    Continuous (fun a : ℂ × Torus L ↦ scatteringConstantModeAmplitude L a.1 a.2) := by
  unfold scatteringConstantModeAmplitude
  fun_prop

private theorem sq_integrable_scatteringConstantModeAmplitude (L : SideLength) (z : ℂ) :
    Integrable (fun x ↦ ‖scatteringConstantModeAmplitude L z x‖ ^ 2) (volume : Measure (Torus L)) := by
  let : IsFiniteMeasure (volume : Measure (Torus L)) :=
    ⟨by rw [torus_volume_univ]; exact ENNReal.ofReal_lt_top⟩
  change Integrable (fun _ : Torus L ↦ ‖scatteringConstantModeAmplitude L z 0‖ ^ 2) volume
  exact integrable_const _

private theorem coherentIntensity_scatteringConstantMode (L : SideLength) (z : ℂ) :
    (coherentIntensity volume (scatteringConstantModeAmplitude L z)).real univ = ‖z‖ ^ 2 := by
  have hL : 0 < L.val ^ 3 := pow_pos L.property _
  rw [measureReal_def, coherentIntensity, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  simp only [scatteringConstantModeAmplitude, lintegral_const, torus_volume_univ, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    mul_pow, inv_pow, Real.sq_sqrt hL.le]
  rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hL.le)),
    mul_assoc, inv_mul_cancel₀ hL.ne', mul_one, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Configuration law of the normalized constant orbital at fixed particle
number. -/
def scatteringConstantModeSectorLaw (L : SideLength) (n : ℕ) :
    Measure (Fin n → Torus L) :=
  ENNReal.ofReal ((L.val ^ 3)⁻¹ ^ n) • Measure.pi (fun _ : Fin n ↦ volume)

/-- The occupation with every particle in the constant orbital. -/
def scatteringConstantModeOccupation (n : ℕ) : Occupation n :=
  ⟨Finsupp.single 0 n, by simp⟩

private theorem scatteringConstantModeOccupation_wave (L : SideLength) (n : ℕ) :
    occupationWave ⟨n, L⟩ (scatteringConstantModeOccupation n) =
      configurationFourierBasis ⟨n, L⟩ (fun _ ↦ 0) := by
  classical
  let a := scatteringConstantModeOccupation n
  have hVal (k : AssignmentFiber a) : k.val = fun _ ↦ 0 := by
    funext i
    by_contra hi
    have h := mem_support_of_assignmentFiber k i
    simp [a, scatteringConstantModeOccupation, Finsupp.mem_support_iff, hi] at h
  have hCard : Fintype.card (AssignmentFiber a) = 1 := by
    apply le_antisymm
    · exact Fintype.card_le_one_iff.2 (fun k j ↦ Subtype.ext ((hVal k).trans (hVal j).symm))
    · exact Fintype.card_pos
  change occupationWave ⟨n, L⟩ a = _
  simp only [occupationWave, occupationNormalization, hCard, Nat.cast_one, Real.sqrt_one,
    inv_one, Complex.ofReal_one, one_smul, hVal, Finset.sum_const, Finset.card_univ]

/-- The uniform sector law is the Born position measure of the actual
normalized occupation vector with only the constant mode occupied. -/
theorem scatteringConstantModeSectorLaw_eq_born (L : SideLength) (n : ℕ) :
    scatteringConstantModeSectorLaw L n =
      volume.withDensity (fun X ↦ ENNReal.ofReal
        (‖(occupationBasis ⟨n, L⟩ (scatteringConstantModeOccupation n)).val X‖ ^ 2)) := by
  have hL : 0 < L.val ^ 3 := pow_pos L.property _
  let b : Box := ⟨n, L⟩
  let k : ModeAssignment n := fun _ ↦ 0
  rw [scatteringConstantModeSectorLaw, ← volume_pi, ← withDensity_const]
  ext S hS
  rw [withDensity_apply _ hS, withDensity_apply _ hS]
  have hAe : (occupationBasis b (scatteringConstantModeOccupation n)).val =ᵐ[volume]
      configurationWave b k := by
    rw [occupationBasis_apply]
    change occupationWave b (scatteringConstantModeOccupation n) =ᵐ[volume] _
    rw [scatteringConstantModeOccupation_wave L n]
    exact configurationFourierBasis_ae_eq b k
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hAe] with X hX
  rw [hX, configurationWave_eq_prod_planeWave]
  have hOne (x : Torus L) : planeWave L 0 x = ((Real.sqrt (L.val ^ 3))⁻¹ : ℝ) := by
    simpa only [scatteringConstantModeAmplitude, one_mul] using
      (scatteringConstantModeAmplitude_eq_planeWave L 1 x).symm
  change ENNReal.ofReal ((L.val ^ 3)⁻¹ ^ n) =
    ENNReal.ofReal (‖∏ i : Fin n, planeWave L 0 (X i)‖ ^ 2)
  simp only [hOne, Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    pow_right_comm _ n 2, inv_pow, Real.sq_sqrt hL.le]

theorem coherentSectorPosition_scatteringConstantMode (L : SideLength) (z : ℂ) (n : ℕ) :
    coherentSectorPosition volume (scatteringConstantModeAmplitude L z) n =
      ENNReal.ofReal (‖scatteringModeCoherent z n‖ ^ 2) • scatteringConstantModeSectorLaw L n := by
  have hL : 0 < L.val ^ 3 := pow_pos L.property _
  let a : ℂ := ((Real.sqrt (L.val ^ 3))⁻¹ : ℝ)
  have hAmp (X : Fin n → Torus L) :
      coherentSectorAmplitude volume (scatteringConstantModeAmplitude L z) n X =
        scatteringModeCoherent z n * a ^ n := by
    rw [coherentSectorAmplitude, coherentIntensity_scatteringConstantMode, scatteringModeCoherent_apply]
    simp only [scatteringConstantModeAmplitude, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      mul_pow, Complex.ofReal_div]
    change ((Real.exp (-‖z‖ ^ 2 / 2) : ℂ) / (Real.sqrt (n.factorial : ℝ) : ℂ)) *
      (z ^ n * a ^ n) = _
    ring
  have hNorm : ‖a‖ ^ 2 = (L.val ^ 3)⁻¹ := by
    dsimp only [a]
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt hL.le]
  unfold coherentSectorPosition scatteringConstantModeSectorLaw
  simp_rw [hAmp, norm_mul, norm_pow, mul_pow, pow_right_comm ‖a‖ n 2, hNorm,
    ENNReal.ofReal_mul (sq_nonneg _), withDensity_const, smul_smul]

private def displacedModeGibbsFrequency {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (d : ℂ) (n : ℕ) : ℝ :=
  (oneModeWeyl d (scatteringModeThermalOperator hq hq₁
    ((oneModeWeyl d).symm (lp.single 2 n 1))) n).re

private theorem continuous_scatteringModeCoherent_shift_coord (d : ℂ) (n : ℕ) :
    Continuous (fun z ↦ scatteringModeCoherent (d + z) n) :=
  (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n).continuous.comp
    (continuous_scatteringModeCoherent.comp (continuous_const.add continuous_id))

private theorem lintegral_scatteringModeCoherent_norm_sq {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (d : ℂ) (n : ℕ) :
    (∫⁻ z, ENNReal.ofReal (‖scatteringModeCoherent (d + z) n‖ ^ 2) ∂scatteringModeCoherentLaw q) =
      ENNReal.ofReal (displacedModeGibbsFrequency hq hq₁ d n) := by
  have hCoeff := continuous_scatteringModeCoherent_shift_coord d n
  have hBound (z : ℂ) : ‖scatteringModeCoherent (d + z) n‖ ≤ 1 :=
    (lp.norm_apply_le_norm (by norm_num) _ _).trans_eq (norm_scatteringModeCoherent (d + z))
  have hI : Integrable (fun z ↦ ‖scatteringModeCoherent (d + z) n‖ ^ 2) (scatteringModeCoherentLaw q) := by
    apply (integrable_const (1 : ℝ)).mono' (hCoeff.norm.pow 2).aestronglyMeasurable
    filter_upwards with z
    change ‖‖scatteringModeCoherent (d + z) n‖ ^ 2‖ ≤ 1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) (hBound z)
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  congr 1
  have h := integral_scatteringModeCoherent_shift_matrix q d n n
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  rw [integral_complex_ofReal, scatteringModeCoherentMixture_eq_weyl hq hq₁ d] at h
  exact congrArg Complex.re h

/-- The measured physical position law of the displaced thermal
constant mode, using its oscillator density operator. -/
def scatteringConstantModeThermalPosition (L : SideLength) {q : ℝ}
    (hq : 0 < q) (hq₁ : q < 1) (d : ℂ) : Measure (CoherentPositionConfiguration (Torus L)) :=
  Measure.sum fun n ↦ Measure.map (Sigma.mk n)
    (ENNReal.ofReal (displacedModeGibbsFrequency hq hq₁ d n) • scatteringConstantModeSectorLaw L n)

set_option maxHeartbeats 950000 in
/-- The position law of the Weyl-displaced massive ideal state with only
the constant oscillator retained is a physical Cox process on the torus. -/
theorem scatteringConstantModeThermalPosition_eq_cox (L : SideLength)
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (d : ℂ) :
    scatteringConstantModeThermalPosition L hq hq₁ d =
      (scatteringModeCoherentLaw q).bind (fun z ↦ coherentPoissonPosition
        (coherentIntensity volume (scatteringConstantModeAmplitude L (d + z)))) := by
  let φ (z : ℂ) (x : Torus L) := scatteringConstantModeAmplitude L (d + z) x
  have hφ : Measurable (fun p : ℂ × Torus L ↦ φ p.1 p.2) := by
    exact (continuous_scatteringConstantModeAmplitude L).measurable.comp
      ((measurable_const.add measurable_fst).prodMk measurable_snd)
  rw [← coherentPositionMixture_eq (scatteringModeCoherentLaw q) volume hφ
    (fun z ↦ sq_integrable_scatteringConstantModeAmplitude L (d + z))]
  ext S hS
  rw [coherentPositionMixture, Measure.bind_apply hS (measurable_coherentPosition_born volume hφ).aemeasurable,
    scatteringConstantModeThermalPosition, Measure.sum_apply _ hS]
  simp_rw [Measure.sum_apply _ hS, Measure.map_apply (measurable_coherentPosition_mk _) hS,
    φ, coherentSectorPosition_scatteringConstantMode, Measure.smul_apply, smul_eq_mul]
  rw [lintegral_tsum]
  · refine tsum_congr fun n ↦ ?_
    have hCoeff := continuous_scatteringModeCoherent_shift_coord d n
    have hC : AEMeasurable (fun z ↦ ENNReal.ofReal (‖scatteringModeCoherent (d + z) n‖ ^ 2))
        (scatteringModeCoherentLaw q) := (hCoeff.norm.pow 2).measurable.ennreal_ofReal.aemeasurable
    let c := (scatteringConstantModeSectorLaw L n)
      ((fun x : Fin n → Torus L ↦ (⟨n, x⟩ : CoherentPositionConfiguration (Torus L))) ⁻¹' S)
    exact ((lintegral_mul_const'' c hC).trans
      (congrArg (fun a : ℝ≥0∞ ↦ a * c) (lintegral_scatteringModeCoherent_norm_sq hq hq₁ d n))).symm
  · intro n
    have hCoeff := continuous_scatteringModeCoherent_shift_coord d n
    exact ((hCoeff.norm.pow 2).measurable.ennreal_ofReal.mul_const _).aemeasurable

end
end BoseEinstein
