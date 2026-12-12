import BoseEinstein.DisplacedThermalModeTruncation
import BoseEinstein.ScatteringTrialDisplacedSector
import BoseEinstein.CoherentPoissonPosition
import BoseEinstein.DeletionTransportKernelMixture
import BoseEinstein.LocalStateTranslationMeasure

/-!
# Position measurement of the full and mode-truncated Weyl state

The physical Born law is a Markov kernel on the spectral labels.
Comparing both states with the same label shows that position
measurement preserves the discarded-mode error bound.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology InnerProductSpace
open private occupationNormSq_hasSum from BoseEinstein.ScatteringTrialDisplacedSector

noncomputable section

/-- Parseval across all physical particle-number sectors. -/
theorem displacedOccupationSectorProjection_norm_sq_hasSum (L : SideLength)
    (u : OccupationAmplitudes (ℕ × ExcitedOccupation)) :
    HasSum (fun n ↦ ‖displacedOccupationSectorProjection L n u‖ ^ 2) (‖u‖ ^ 2) := by
  have hAll : HasSum (fun j : Σ n : ℕ, Occupation n ↦ ‖u (grandOccupationZeroModeEquiv j)‖ ^ 2)
      (‖u‖ ^ 2) := grandOccupationZeroModeEquiv.hasSum_iff.mpr (occupationNormSq_hasSum u)
  refine hAll.sigma (fun n ↦ ?_)
  rw [displacedOccupationSectorProjection_apply, displacedOccupationSectorWave, LinearIsometryEquiv.norm_map]
  exact occupationNormSq_hasSum (displacedOccupationSectorCoefficients u n)

/-- The position measurement of a wave, retaining the number label. -/
def displacedOccupationBornLaw (L : SideLength)
    (u : OccupationAmplitudes (ℕ × ExcitedOccupation)) : Measure (CoherentPositionConfiguration (Torus L)) :=
  Measure.sum fun n ↦ Measure.map (Sigma.mk n) ((volume : Measure (Configuration ⟨n, L⟩)).withDensity
    (fun X ↦ ENNReal.ofReal (‖(displacedOccupationSectorProjection L n u).val X‖ ^ 2)))

theorem displacedOccupationBornLaw_mass (L : SideLength)
    (u : OccupationAmplitudes (ℕ × ExcitedOccupation)) :
    displacedOccupationBornLaw L u univ = ENNReal.ofReal (‖u‖ ^ 2) := by
  rw [displacedOccupationBornLaw, Measure.sum_apply _ MeasurableSet.univ]
  have hTerm (n : ℕ) : ((volume : Measure (Configuration ⟨n, L⟩)).withDensity
      (fun X ↦ ENNReal.ofReal (‖(displacedOccupationSectorProjection L n u).val X‖ ^ 2))) univ =
      ENNReal.ofReal (‖displacedOccupationSectorProjection L n u‖ ^ 2) := by
    let v := (displacedOccupationSectorProjection L n u).val
    have h := (Lp.memLp v).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change (∫⁻ X, ENNReal.ofReal (‖v X‖ ^ 2)) = ENNReal.ofReal (‖v‖ ^ 2)
    rw [← ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall fun _ ↦ sq_nonneg _),
      integral_lp_norm_sq]
  simp_rw [Measure.map_apply (measurable_coherentPosition_mk _) MeasurableSet.univ, preimage_univ, hTerm]
  have h := displacedOccupationSectorProjection_norm_sq_hasSum L u
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) h.summable, h.tsum_eq]

section Mixture

local instance : MeasurableSpace (ℕ × ExcitedOccupation) := ⊤
local instance : DiscreteMeasurableSpace (ℕ × ExcitedOccupation) := ⟨fun _ ↦ trivial⟩

private theorem measurable_weylLabels {X : Type*} [MeasurableSpace X]
    (f : ℕ × ExcitedOccupation → X) : Measurable f :=
  fun _ _ ↦ trivial

private def weylOccupationLabelMeasure (L : SideLength) (β m : ℝ) :
    Measure (ℕ × ExcitedOccupation) :=
  Measure.sum fun x ↦ ENNReal.ofReal (displacedThermalWeight L β m x) • Measure.dirac x

private theorem isProbabilityMeasure_weylOccupationLabelMeasure (L : SideLength)
    {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    IsProbabilityMeasure (weylOccupationLabelMeasure L β m) := by
  constructor
  rw [weylOccupationLabelMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  have h := displacedThermalWeight_hasSum L hβ hm
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x ↦ (displacedThermalWeight_pos L β m x).le)
    h.summable, h.tsum_eq, ENNReal.ofReal_one]

private def weylOccupationPositionKernel (L : SideLength) (D : ℝ)
    (cut : (ℕ × ExcitedOccupation) → (ℕ × ExcitedOccupation)) :
    Kernel (ℕ × ExcitedOccupation) (CoherentPositionConfiguration (Torus L)) :=
  ⟨fun x ↦ displacedOccupationBornLaw L
      (displacedThermalEigenbasis (oneModeWeyl (constantOrbitalDisplacement L D)) (cut x)),
    measurable_weylLabels _⟩

private instance (L : SideLength) (D : ℝ) (cut : (ℕ × ExcitedOccupation) → (ℕ × ExcitedOccupation)) :
    IsMarkovKernel (weylOccupationPositionKernel L D cut) := by
  constructor
  intro x
  constructor
  change displacedOccupationBornLaw L
    (displacedThermalEigenbasis (oneModeWeyl (constantOrbitalDisplacement L D)) (cut x)) univ = 1
  rw [displacedOccupationBornLaw_mass,
    (displacedThermalEigenbasis (oneModeWeyl (constantOrbitalDisplacement L D))).orthonormal.norm_eq_one,
    one_pow, ENNReal.ofReal_one]

/-- The position process measured in the full massive Weyl state. -/
def weylDisplacedThermalPosition (L : SideLength) {β m : ℝ} (_hβ : 0 < β) (_hm : 0 < m) (D : ℝ) :
    Measure (CoherentPositionConfiguration (Torus L)) :=
  weylOccupationPositionKernel L D id ∘ₘ weylOccupationLabelMeasure L β m

/-- The same position measurement after replacing discarded excited
modes with their vacuum. -/
def weylDisplacedThermalTruncatedPosition (L : SideLength) {β m : ℝ}
    (_hβ : 0 < β) (_hm : 0 < m) (D : ℝ) (A : Finset Mode) :
    Measure (CoherentPositionConfiguration (Torus L)) :=
  weylOccupationPositionKernel L D (truncateDisplacedOccupation A) ∘ₘ
    weylOccupationLabelMeasure L β m

instance (L : SideLength) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (D : ℝ) :
    IsProbabilityMeasure (weylDisplacedThermalPosition L hβ hm D) := by
  let : IsProbabilityMeasure (weylOccupationLabelMeasure L β m) :=
    isProbabilityMeasure_weylOccupationLabelMeasure L hβ hm
  unfold weylDisplacedThermalPosition
  infer_instance

instance (L : SideLength) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (D : ℝ) (A : Finset Mode) :
    IsProbabilityMeasure (weylDisplacedThermalTruncatedPosition L hβ hm D A) := by
  let : IsProbabilityMeasure (weylOccupationLabelMeasure L β m) :=
    isProbabilityMeasure_weylOccupationLabelMeasure L hβ hm
  unfold weylDisplacedThermalTruncatedPosition
  infer_instance

set_option maxHeartbeats 1000000 in
/-- The error in the measured position law is bounded in total variation
by twice the probability that the common input occupation was cut. -/
theorem weylDisplacedThermalTruncatedPosition_totalVariation_le
    (L : SideLength) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (D : ℝ) (A : Finset Mode) :
    ((weylDisplacedThermalTruncatedPosition L hβ hm D A).toSignedMeasure -
      (weylDisplacedThermalPosition L hβ hm D).toSignedMeasure).totalVariation univ ≤
        ENNReal.ofReal (2 * displacedThermalDiscardedMass L β m A) := by
  let ν := weylOccupationLabelMeasure L β m
  let κ := weylOccupationPositionKernel L D (truncateDisplacedOccupation A)
  let η := weylOccupationPositionKernel L D id
  let B := displacedThermalEigenbasis (oneModeWeyl (constantOrbitalDisplacement L D))
  let ε (x : ℕ × ExcitedOccupation) : ℝ≥0∞ :=
    if truncateDisplacedOccupation A x = x then 0 else 2
  let : IsProbabilityMeasure ν := isProbabilityMeasure_weylOccupationLabelMeasure L hβ hm
  have hε : ∀ᵐ x ∂ν, ((κ x).toSignedMeasure - (η x).toSignedMeasure).totalVariation univ ≤ ε x := by
    refine Eventually.of_forall fun x ↦ ?_
    by_cases hx : truncateDisplacedOccupation A x = x
    · have he : κ x = η x := by
        change displacedOccupationBornLaw L (B (truncateDisplacedOccupation A x)) =
          displacedOccupationBornLaw L (B x)
        rw [hx]
      simp [ε, hx, he, SignedMeasure.totalVariation_eq_variation]
    · have h := Measure.le_iff.mp (VectorMeasure.variation_sub_le (μ := (κ x).toSignedMeasure)
        (ν := (η x).toSignedMeasure)) univ MeasurableSet.univ
      change _ ≤ if truncateDisplacedOccupation A x = x then 0 else 2
      rw [ite_eq_right hx]
      simpa [SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure,
        one_add_one_eq_two] using h
  refine (deletionKernelMixture_totalVariation_le_lintegral ν κ η ε hε).trans_eq ?_
  change (∫⁻ x, ε x ∂(Measure.sum fun y ↦ ENNReal.ofReal (displacedThermalWeight L β m y) •
    Measure.dirac y)) = _
  rw [lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac' _ (measurable_weylLabels ε)]
  let p := displacedThermalWeight L β m
  let f (x : ℕ × ExcitedOccupation) := if truncateDisplacedOccupation A x = x then 0 else p x
  have hp (x) : 0 ≤ p x := (displacedThermalWeight_pos _ _ _ _).le
  have hs : Summable f := (displacedThermalWeight_hasSum L hβ hm).summable.of_nonneg_of_le
    (fun x ↦ by unfold f; split_ifs <;> first | exact le_rfl | exact hp x)
    (fun x ↦ by unfold f; split_ifs <;> first | exact le_rfl | exact hp x)
  have hTerm (x : ℕ × ExcitedOccupation) : ENNReal.ofReal (p x) * ε x = ENNReal.ofReal (2 * f x) := by
    by_cases hx : truncateDisplacedOccupation A x = x
    · simp [ε, f, hx]
    · change ENNReal.ofReal (p x) * (if truncateDisplacedOccupation A x = x then 0 else 2) =
        ENNReal.ofReal (2 * (if truncateDisplacedOccupation A x = x then 0 else p x))
      rw [ite_eq_right hx, ite_eq_right hx, mul_comm (2 : ℝ),
        ENNReal.ofReal_mul (hp x), ENNReal.ofReal_ofNat]
  refine (tsum_congr hTerm).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x ↦ mul_nonneg (by norm_num) (by
    unfold f; split_ifs <;> first | exact le_rfl | exact hp x)) (hs.mul_left 2), tsum_mul_left]
  rfl

theorem tendsto_weylDisplacedThermalTruncatedPosition_totalVariation
    (L : SideLength) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (D : ℝ) :
    Tendsto (fun A ↦ ((weylDisplacedThermalTruncatedPosition L hβ hm D A).toSignedMeasure -
      (weylDisplacedThermalPosition L hβ hm D).toSignedMeasure).totalVariation univ)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ ↦ bot_le) (fun A ↦ weylDisplacedThermalTruncatedPosition_totalVariation_le L hβ hm D A)
  change Tendsto (ENNReal.ofReal ∘ fun A ↦ 2 * displacedThermalDiscardedMass L β m A) atTop (𝓝 0)
  simpa only [mul_zero, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((tendsto_displacedThermalDiscardedMass L hβ hm).const_mul 2)

end Mixture

end
end BoseEinstein
