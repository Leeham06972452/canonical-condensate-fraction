import BoseEinstein.SharpScatteringScaledFockLower
import BoseEinstein.SharpScatteringShellMeasure

/-!
# A normalized annulus for the physical scattering lower bound
-/

namespace BoseEinstein

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal

noncomputable section

/-- Use a uniform spatial shell whose outer radius lies strictly inside
the ball in the local scattering estimate. -/
def sharpScatteringAnnulusDensity (l : ℝ) (x : Position) : ℝ≥0 :=
  scatteringAnnulusDensity (l / 2) (3 * l / 4) ‖x‖

theorem measurable_sharpScatteringAnnulusDensity (l : ℝ) : Measurable (sharpScatteringAnnulusDensity l) :=
  (measurable_scatteringAnnulusDensity _ _).comp continuous_norm.measurable

theorem sharpScatteringAnnulusDensity_zero {l : ℝ} (hl : 0 < l) (x : Position)
    (hx : x ∉ ball (0 : Position) l) : sharpScatteringAnnulusDensity l x = 0 := by
  have hnorm : l ≤ ‖x‖ := by simpa only [mem_ball, dist_zero_right, not_lt] using hx
  have h : ‖x‖ ∉ Ioc (l / 2) (3 * l / 4) := fun hm ↦ by linarith only [hm.2, hl, hnorm]
  simp [sharpScatteringAnnulusDensity, scatteringAnnulusDensity, h]

/-- The density, its probability radius law, and the row bound needed
by the bounded isolated-shell operator. -/
theorem sharpScatteringAnnulus_data {l : ℝ} (hl : 0 < l) :
    let μr := scatteringAnnulusRadiusMeasure (l / 2) (3 * l / 4)
    IsProbabilityMeasure μr ∧
      scatteringShellLaw μr = volume.withDensity (fun x ↦ (sharpScatteringAnnulusDensity l x : ℝ≥0∞)) ∧
      (∀ᵐ r ∂μr, r ∈ Ioo (l / 2) l) ∧
      ∃ B : ℝ≥0, (∫⁻ x, (sharpScatteringAnnulusDensity l x : ℝ≥0∞) ^ 2) ≤ (B : ℝ≥0∞) ^ 2 := by
  have hr : 0 ≤ l / 2 := by positivity
  have hlt : l / 2 < 3 * l / 4 := by linarith only [hl]
  refine ⟨isProbabilityMeasure_scatteringAnnulusRadiusMeasure hr hlt,
    scatteringShellLaw_radiusMeasure_nnreal (measurable_scatteringAnnulusDensity _ _), ?_,
    exists_scatteringAnnulusDensity_L2_bound hr hlt⟩
  exact (ae_mem_scatteringAnnulusRadiusMeasure (l / 2) (3 * l / 4)).mono fun r hr ↦
    ⟨hr.1, hr.2.trans_lt (by linarith only [hl])⟩

/-- The physical torus observable with the normalized annulus density. -/
def annularScatteringFockOperator (L : SideLength) {l : ℝ} (hl : 0 < l) :
    ∀ n, ConfigurationL2 ⟨n, L⟩ →L[ℂ] ConfigurationL2 ⟨n, L⟩ :=
  torusScatteringFockOperator L l (measurable_sharpScatteringAnnulusDensity l)
    (sharpScatteringAnnulus_data hl).2.2.2.choose (sharpScatteringAnnulus_data hl).2.2.2.choose_spec

/-- The scaled bounded-potential estimate for the explicit normalized
annulus, with no shell data left to supply. -/
theorem exists_sharpScattering_annularBoundedFock_freeEnergy_lower (v : BoundedRepulsion)
    {aPhys β₀ D F ε : ℝ} (haPhys : 0 < aPhys) (haV : 0 < v.scatteringLength)
    (hβ₀ : 0 < β₀) (hD : 0 ≤ D) (hF : 0 ≤ F) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ C > (0 : ℝ), ∃ u₀ > (0 : ℝ), ∀ (L : SideLength) {u β l : ℝ}
      (hu : 0 < u) (hβ : β₀ ≤ β) (hl : 0 < l),
      1 ≤ L.val → u ≤ u₀ → u ≤ l → l ≤ 1 → 3 * l ≤ L.val / 2 → u ^ (-(1 / 2 : ℝ)) ≤ L.val →
      (u / aPhys) * v.range < l / 2 →
      ∀ t : FockSpectralTrial L (.bounded (v.localTorusScaled (div_pos hu haPhys))),
      Summable t.weightedSectorEnergy → t.meanParticles / L.val ^ 3 ≤ D →
      t.rescaledFreeEnergy (hβ₀.trans_le hβ) / L.val ^ 3 + idealContinuumLogPressure β / β ≤ F * u →
      (1 - ε) ^ 2 * (v.scatteringLength / aPhys) *
        (t.sharpScatteringObservableMean (annularScatteringFockOperator L hl) / L.val ^ 3) -
        C * (l + u ^ 2 / l ^ 3 + u ^ (3 / 16 : ℝ)) ≤
        (t.rescaledFreeEnergy (hβ₀.trans_le hβ) / L.val ^ 3 + idealContinuumLogPressure β / β) / u := by
  obtain ⟨C, hC, u₀, hu₀, hLower⟩ := exists_sharpScattering_scaledFock_freeEnergy_lower v haPhys haV hβ₀ hD hF hε
  refine ⟨C, hC, u₀, hu₀, ?_⟩
  intro L u β l hu hβ hl hL hU hul hl₁ hSmall hSize hRange t hE hN hFree
  have hData := sharpScatteringAnnulus_data hl
  let hProb := hData.1
  exact hLower L hu hβ hL hU hul hl₁ hSmall hSize hRange (measurable_sharpScatteringAnnulusDensity l)
    (sharpScatteringAnnulusDensity_zero hl) hData.2.2.2.choose hData.2.2.2.choose_spec hData.2.1 hData.2.2.1 t hE hN hFree

/-- The hard-sphere estimate with the normalized annulus and any fixed
positive-scattering repulsion supported within the hard core. -/
theorem exists_sharpScattering_annularHardSphereFock_freeEnergy_lower (v : BoundedRepulsion)
    {aPhys β₀ D F ε : ℝ} (haPhys : 0 < aPhys) (hv : v.range ≤ aPhys) (haV : 0 < v.scatteringLength)
    (hβ₀ : 0 < β₀) (hD : 0 ≤ D) (hF : 0 ≤ F) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ C > (0 : ℝ), ∃ u₀ > (0 : ℝ), ∀ (L : SideLength) {u β l : ℝ}
      (hu : 0 < u) (hβ : β₀ ≤ β) (hl : 0 < l),
      1 ≤ L.val → u ≤ u₀ → u ≤ l → l ≤ 1 → 3 * l ≤ L.val / 2 → u ^ (-(1 / 2 : ℝ)) ≤ L.val →
      (u / aPhys) * v.range < l / 2 →
      ∀ t : FockSpectralTrial L (.hardSphere ⟨u, hu⟩),
      Summable t.weightedSectorEnergy → t.meanParticles / L.val ^ 3 ≤ D →
      t.rescaledFreeEnergy (hβ₀.trans_le hβ) / L.val ^ 3 + idealContinuumLogPressure β / β ≤ F * u →
      (1 - ε) ^ 2 * (v.scatteringLength / aPhys) *
        (t.sharpScatteringObservableMean (annularScatteringFockOperator L hl) / L.val ^ 3) -
        C * (l + u ^ 2 / l ^ 3 + u ^ (3 / 16 : ℝ)) ≤
        (t.rescaledFreeEnergy (hβ₀.trans_le hβ) / L.val ^ 3 + idealContinuumLogPressure β / β) / u := by
  obtain ⟨C, hC, u₀, hu₀, hLower⟩ :=
    exists_sharpScattering_hardSphereFock_freeEnergy_lower v haPhys hv haV hβ₀ hD hF hε
  refine ⟨C, hC, u₀, hu₀, ?_⟩
  intro L u β l hu hβ hl hL hU hul hl₁ hSmall hSize hRange t hE hN hFree
  have hData := sharpScatteringAnnulus_data hl
  let hProb := hData.1
  exact hLower L hu hβ hL hU hul hl₁ hSmall hSize hRange (measurable_sharpScatteringAnnulusDensity l)
    (sharpScatteringAnnulusDensity_zero hl) hData.2.2.2.choose hData.2.2.2.choose_spec hData.2.1 hData.2.2.1 t hE hN hFree

end
end BoseEinstein
