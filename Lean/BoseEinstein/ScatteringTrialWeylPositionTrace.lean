import BoseEinstein.ScatteringTrialPositionTruncation

/-!
# Position observables as exact weighted Weyl-column traces

The displaced Fock law is the sum of the physical position densities of
the square-root weighted columns. The formula applies to any measurable
nonnegative observable, including unbounded number and Jastrow costs.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
open private weylOccupationLabelMeasure weylOccupationPositionKernel measurable_weylLabels
  from BoseEinstein.ScatteringTrialPositionTruncation

noncomputable section

local instance weylColumnLabelsMeasurable : MeasurableSpace (ℕ × ExcitedOccupation) := ⊤
local instance weylColumnLabelsDiscrete : DiscreteMeasurableSpace (ℕ × ExcitedOccupation) := ⟨fun _ ↦ trivial⟩

/-- The joint label and number-sector Born density of the already
weighted reference columns. -/
def weylScatteringReferencePositionMeasure (L : SideLength) (β m D : ℝ) :
    Measure (CoherentPositionConfiguration (Torus L)) :=
  Measure.sum fun p : ℕ × (ℕ × ExcitedOccupation) ↦
    Measure.map (Sigma.mk p.1) (volume.withDensity
      (fun X ↦ ENNReal.ofReal (‖(weylScatteringReferenceColumn L β m D p.1 p.2).val X‖ ^ 2)))

private theorem weylScatteringReferenceColumn_density_ae (L : SideLength) (β m D : ℝ)
    (n : ℕ) (i : ℕ × ExcitedOccupation) :
    let ψ := displacedOccupationSectorProjection L n
      (displacedThermalEigenbasis (oneModeWeyl (constantOrbitalDisplacement L D)) i)
    (fun X ↦ ENNReal.ofReal (‖(weylScatteringReferenceColumn L β m D n i).val X‖ ^ 2)) =ᵐ[volume]
      fun X ↦ ENNReal.ofReal (displacedThermalWeight L β m i) * ENNReal.ofReal (‖ψ.val X‖ ^ 2) := by
  intro ψ
  let q := displacedThermalWeight L β m i
  let z : ℂ := (Real.sqrt q : ℂ)
  have hz : ‖z‖ ^ 2 = q := by
    dsimp only [z]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (displacedThermalWeight_pos L β m i).le]
  filter_upwards [Lp.coeFn_smul z ψ.val] with X hX
  change ENNReal.ofReal (‖(z • ψ.val) X‖ ^ 2) = ENNReal.ofReal q * ENNReal.ofReal (‖ψ.val X‖ ^ 2)
  rw [hX, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, hz,
    ENNReal.ofReal_mul (displacedThermalWeight_pos L β m i).le]

set_option maxHeartbeats 1500000 in
theorem weylDisplacedThermalPosition_eq_columnMeasure (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (D : ℝ) :
    weylDisplacedThermalPosition L hβ hm D = weylScatteringReferencePositionMeasure L β m D := by
  let B := displacedThermalEigenbasis (oneModeWeyl (constantOrbitalDisplacement L D))
  let q (i : ℕ × ExcitedOccupation) := ENNReal.ofReal (displacedThermalWeight L β m i)
  ext S hS
  have hMeas : Measurable (fun i ↦ displacedOccupationBornLaw L (B i)) := measurable_weylLabels _
  change ((weylOccupationLabelMeasure L β m).bind (fun i ↦ displacedOccupationBornLaw L (B i))) S = _
  rw [Measure.bind_apply hS hMeas.aemeasurable, weylOccupationLabelMeasure, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac' _ (measurable_weylLabels _)]
  have hRight : weylScatteringReferencePositionMeasure L β m D S =
      ∑' n, ∑' i : ℕ × ExcitedOccupation,
        (Measure.map (Sigma.mk n) (volume.withDensity
          (fun X ↦ ENNReal.ofReal (‖(weylScatteringReferenceColumn L β m D n i).val X‖ ^ 2)))) S := by
    rw [weylScatteringReferencePositionMeasure, Measure.sum_apply _ hS]
    exact ENNReal.tsum_prod'
  rw [hRight]
  have hBorn (i : ℕ × ExcitedOccupation) : displacedOccupationBornLaw L (B i) S =
      ∑' n, (Measure.map (Sigma.mk n) ((volume : Measure (Configuration ⟨n, L⟩)).withDensity
        (fun X ↦ ENNReal.ofReal (‖(displacedOccupationSectorProjection L n (B i)).val X‖ ^ 2)))) S :=
    Measure.sum_apply _ hS
  simp_rw [hBorn, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro n
  apply tsum_congr
  intro i
  let ψ := (displacedOccupationSectorProjection L n (B i)).val
  let d (X : Configuration ⟨n, L⟩) := ENNReal.ofReal (‖ψ X‖ ^ 2)
  have hd : Measurable d := ((Lp.stronglyMeasurable ψ).measurable.norm.pow_const 2).ennreal_ofReal
  have hEq : (volume : Measure (Configuration ⟨n, L⟩)).withDensity
      (fun X ↦ ENNReal.ofReal (‖(weylScatteringReferenceColumn L β m D n i).val X‖ ^ 2)) =
      q i • (volume : Measure (Configuration ⟨n, L⟩)).withDensity d := by
    refine (withDensity_congr_ae (weylScatteringReferenceColumn_density_ae L β m D n i)).trans ?_
    exact withDensity_smul (q i) hd
  rw [hEq, Measure.map_smul, Measure.smul_apply, smul_eq_mul]
  exact (measurable_coherentPosition_mk n).aemeasurable

/-- Any nonnegative position observable is the sum of its integrals
against the square-root Gibbs-weighted column densities. -/
theorem lintegral_weylDisplacedThermalPosition_eq_referenceColumns (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (D : ℝ) {F : CoherentPositionConfiguration (Torus L) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ x, F x ∂weylDisplacedThermalPosition L hβ hm D) =
      ∑' p : ℕ × (ℕ × ExcitedOccupation), ∫⁻ X, F ⟨p.1, X⟩ *
        ENNReal.ofReal (‖(weylScatteringReferenceColumn L β m D p.1 p.2).val X‖ ^ 2) := by
  rw [weylDisplacedThermalPosition_eq_columnMeasure L hβ hm D, weylScatteringReferencePositionMeasure,
    lintegral_sum_measure]
  apply tsum_congr
  intro p
  have hm : Measurable (fun X : Configuration ⟨p.1, L⟩ ↦
      ENNReal.ofReal (‖(weylScatteringReferenceColumn L β m D p.1 p.2).val X‖ ^ 2)) :=
    ((Lp.stronglyMeasurable (weylScatteringReferenceColumn L β m D p.1 p.2).val).measurable.norm.pow_const 2).ennreal_ofReal
  rw [lintegral_map hF (measurable_coherentPosition_mk p.1)]
  change (∫⁻ X : Configuration ⟨p.1, L⟩, (F ∘ Sigma.mk p.1) X ∂_) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hm (hF.comp (measurable_coherentPosition_mk p.1))]
  exact lintegral_congr (fun _ ↦ mul_comm _ _)

end
end BoseEinstein
