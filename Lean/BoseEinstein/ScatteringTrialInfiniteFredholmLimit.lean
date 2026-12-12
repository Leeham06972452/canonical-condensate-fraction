import BoseEinstein.ScatteringTrialFinitePositionDeterminant

/-!
# The full position generating functional is the limit of the physical determinants
-/

namespace BoseEinstein

open MeasureTheory Filter Set ProbabilityTheory WithLp
open scoped ENNReal BigOperators Topology ComplexOrder Matrix
open private weylOccupationLabelMeasure weylOccupationPositionKernel
  isProbabilityMeasure_weylOccupationLabelMeasure from BoseEinstein.ScatteringTrialPositionTruncation

noncomputable section

local instance : MeasurableSpace (ℕ × ExcitedOccupation) := ⊤

/-- Bounded position observables converge when the omitted thermal
occupations are replaced by vacuum. -/
theorem tendsto_lintegral_weylDisplacedThermalTruncatedPosition
    (L : SideLength) {β m D : ℝ} (hβ : 0 < β) (hm : 0 < m)
    {F : CoherentPositionConfiguration (Torus L) → ℝ≥0∞}
    (hF : Measurable F) (hF₁ : ∀ X, F X ≤ 1) :
    Tendsto (fun n ↦ ∫⁻ X, F X ∂weylDisplacedThermalTruncatedPosition L hβ hm D
      (scatteringCoherentModeExhaustion n)) atTop
      (𝓝 (∫⁻ X, F X ∂weylDisplacedThermalPosition L hβ hm D)) := by
  let ν := weylOccupationLabelMeasure L β m
  let : IsProbabilityMeasure ν := isProbabilityMeasure_weylOccupationLabelMeasure L hβ hm
  let A := scatteringCoherentModeExhaustion
  let K (n : ℕ) := weylOccupationPositionKernel L D (truncateDisplacedOccupation (A n))
  let J := weylOccupationPositionKernel L D id
  let G (n : ℕ) (i : ℕ × ExcitedOccupation) := ∫⁻ X, F X ∂K n i
  let H (i : ℕ × ExcitedOccupation) := ∫⁻ X, F X ∂J i
  have hGK (n : ℕ) : Measurable (G n) := fun _ _ ↦ trivial
  have hBound (n : ℕ) (i : ℕ × ExcitedOccupation) : G n i ≤ 1 :=
    (lintegral_mono hF₁).trans_eq (by simp [K])
  have hLim (i : ℕ × ExcitedOccupation) : Tendsto (fun n ↦ G n i) atTop (𝓝 (H i)) := by
    apply tendsto_const_nhds.congr'
    have he := tendsto_scatteringCoherentModeExhaustion.eventually (eventually_truncateDisplacedOccupation_eq i)
    filter_upwards [he] with n hn
    change (∫⁻ X, F X ∂J i) = ∫⁻ X, F X ∂K n i
    have hJK : J i = K n i := by
      change displacedOccupationBornLaw L
        (displacedThermalEigenbasis (oneModeWeyl (constantOrbitalDisplacement L D)) i) =
          displacedOccupationBornLaw L
            (displacedThermalEigenbasis (oneModeWeyl (constantOrbitalDisplacement L D))
              (truncateDisplacedOccupation (A n) i))
      rw [hn]
    rw [hJK]
  have hd := tendsto_lintegral_of_dominated_convergence (μ := ν) (F := G) (f := H)
    (fun _ ↦ 1) hGK (fun n ↦ Eventually.of_forall (hBound n)) (by simp) (Eventually.of_forall hLim)
  have ha (n : ℕ) :
      (∫⁻ X, F X ∂weylDisplacedThermalTruncatedPosition L hβ hm D (A n)) = ∫⁻ i, G n i ∂ν :=
    Measure.lintegral_bind (K n).measurable.aemeasurable hF.aemeasurable
  have hb : (∫⁻ X, F X ∂weylDisplacedThermalPosition L hβ hm D) = ∫⁻ i, H i ∂ν :=
    Measure.lintegral_bind J.measurable.aemeasurable hF.aemeasurable
  rw [hb]
  exact hd.congr (fun n ↦ (ha n).symm)

/-- The physical finite determinant and source factors converge to
the generating functional of the full Weyl position process. -/
theorem tendsto_scatteringFinitePhysicalDeterminant (L : SideLength) {β m D : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D)
    {g : Torus L → ℝ≥0∞} (hg : Measurable g) (hg₁ : ∀ x, g x ≤ 1) :
    let A := scatteringCoherentModeExhaustion
    let W (n : ℕ) := scatteringFourierWeight L (A n)
      (show Measurable (fun x ↦ 1 - g x) from measurable_const.sub hg) (fun _ ↦ tsub_le_self)
    let T (n : ℕ) := scatteringThermalNoiseMatrix (fun k : A n ↦ massiveIdealModeWeight L β m k.val)
    let d (n : ℕ) := toLp 2 (scatteringFiniteThermalDisplacement L (A n) D)
    Tendsto (fun n ↦ ENNReal.ofReal (((scatteringGaussianPrecision (W n) (T n)).det.re)⁻¹ *
      Real.exp (-scatteringGaussianSource (W n) (T n) (d n)))) atTop
      (𝓝 (∫⁻ X, ∏ i, g (X.2 i) ∂weylDisplacedThermalPosition L hβ hm D)) := by
  intro A W T d
  let F (X : CoherentPositionConfiguration (Torus L)) := ∏ i, g (X.2 i)
  have hF : Measurable F := measurable_coherentPosition_of_sectors (fun n ↦
    Finset.measurable_fun_prod Finset.univ (fun i _ ↦ hg.comp (measurable_pi_apply i)))
  have hF₁ (X : CoherentPositionConfiguration (Torus L)) : F X ≤ 1 := by
    change (∏ i, g (X.2 i)) ≤ 1
    exact Finset.prod_le_one (fun i _ ↦ hg₁ (X.2 i))
  exact (tendsto_lintegral_weylDisplacedThermalTruncatedPosition L hβ hm hF hF₁).congr
    (fun n ↦ lintegral_weylDisplacedThermalTruncatedPosition_determinant L (A n)
      (scatteringCoherentModeExhaustion_has_zero n) hβ hm hD hg hg₁)

end
end BoseEinstein

