import BoseEinstein.SparseProbeInitialBathRetainedAnchors

/-! Average the initial retained-anchor contact over the old tilted law
and the actual independent new-proposal variables. -/

namespace BoseEinstein

open Set MeasureTheory ProbabilityTheory OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

noncomputable section

private abbrev BathPath (L : SideLength) := ConfigurationPath 1 L

/-- The indicator of any eligible old contact at the anchor. -/
def sparseProbeInitialRetainedBathCost {K : Type*} [Fintype K] (L : SideLength) (R : ℝ)
    (proposal : BathPath L) (bath : K → BathPath L) (eligible : K → Prop) : ℝ≥0∞ :=
  if ∃ h, eligible h ∧ (proposal, bath h) ∈ sparseProbeBinContact L R then 1 else 0

private theorem weighted_mean_le_of_pointwise {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] (μ : Measure α) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (f g : α → Ω → ℝ≥0∞) (B : α → ℝ≥0∞) (hB : Measurable B)
    (M q A : ℝ≥0∞) (h : ∀ p ω, f p ω ≤ g p ω + M * B p)
    (hMean : q * (∫⁻ p, B p ∂μ) ≤ A) :
    q * (∫⁻ p, ∫⁻ ω, f p ω ∂ν ∂μ) ≤ q * (∫⁻ p, ∫⁻ ω, g p ω ∂ν ∂μ) + M * A := by
  have hCond (p : α) : (∫⁻ ω, f p ω ∂ν) ≤ (∫⁻ ω, g p ω ∂ν) + M * B p := by
    refine (lintegral_mono (h p)).trans_eq ?_
    have hConst : Measurable (fun _ : Ω ↦ M * B p) := measurable_const
    rw [lintegral_add_right (g p) hConst, lintegral_const, measure_univ, mul_one]
  calc
    _ ≤ q * (∫⁻ p, (∫⁻ ω, g p ω ∂ν) + M * B p ∂μ) :=
      mul_le_mul' le_rfl (lintegral_mono hCond)
    _ = q * (∫⁻ p, ∫⁻ ω, g p ω ∂ν ∂μ) + M * (q * ∫⁻ p, B p ∂μ) := by
      rw [lintegral_add_right (fun p ↦ ∫⁻ ω, g p ω ∂ν) (hB.const_mul M),
        lintegral_const_mul _ hB, mul_add]
      ac_rfl
    _ ≤ _ := add_le_add le_rfl (mul_le_mul' le_rfl hMean)

set_option maxHeartbeats 1600000 in
/-- For a physical old bath bin starting at the anchor cut, the mean
initial rejection cost is the new escape loss plus the localized old
movement loss. No conditioning of the old tilted law on the retained
anchors is used. -/
theorem exists_sparseProbe_initialRetainedBathMean_le :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧
      ∀ {I J Ω : Type*} [Fintype I] [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
        (b : Box) (v : Interaction) (T : Temperature) (w : Torus b.side → ℝ) (q : ℝ≥0∞)
        (branch : Bool) (a d : Time)
        {R rStay rClear rVisit : ℝ}, 0 < rClear → 0 ≤ rVisit →
        0 ≤ sparseProbeBathBinDuration T a d → sparseProbeBathBinDuration T a d ≤ 1 →
      ∀ (center : I → Torus b.side) (active : CanonicalLoopSample b → I → Finset J)
        (anchor : CanonicalLoopSample b → J → Torus b.side) (M : ℕ),
        (∀ p i, (active p i).card ≤ M) →
      ∀ (proposal : CanonicalLoopSample b → J → Ω → BathPath b.side)
        (eligible : CanonicalLoopSample b → J → Fin b.particles → Prop),
        (∀ p i j, j ∈ active p i → torusDistance b.side (center i) (anchor p j) + rStay + R ≤ rVisit) →
        (∀ p i j, j ∈ active p i → ∀ h, eligible p j h →
          R + rStay + rClear < torusDistance b.side (anchor p j) (sparseProbeBathBin b T branch a d h p 0 0)) →
      ∀ {D : Torus b.side → ℝ≥0∞}, Measurable D →
        ∀ [SFinite ((volume : Measure (Torus b.side)).withDensity D)] (A C : ℝ≥0∞),
        (∀ z : Torus b.side, ∑ i, D (z + center i) ≤ A) →
        sparseProbeBathIntensity b v T w q branch a d ≤ C •
          (sparseProbeFreeBathLaw b.side (sparseProbeBathBinDuration T a d) D false +
            sparseProbeFreeBathLaw b.side (sparseProbeBathBinDuration T a d) D true) →
      let μ := canonicalStaticFieldTiltedLaw b v T w (-1)
      let costs (p : CanonicalLoopSample b) (ω : Ω) :=
        ∑ i, ∑ j ∈ active p i, sparseProbeInitialRetainedBathCost b.side R (proposal p j ω)
          (fun h : Fin b.particles ↦ sparseProbeBathBin b T branch a d h p) (eligible p j)
      let escape (p : CanonicalLoopSample b) (ω : Ω) :=
        ∑ i, ∑ j ∈ active p i, (if ∃ t : Time, rStay < torusDistance b.side (anchor p j)
          (proposal p j ω t 0) then 1 else 0 : ℝ≥0∞)
      q * (∫⁻ p, ∫⁻ ω, costs p ω ∂ν ∂μ) ≤ q * (∫⁻ p, ∫⁻ ω, escape p ω ∂ν ∂μ) +
        (M : ℝ≥0∞) * (C * ((A * ENNReal.ofReal (4 * Real.pi * (1 + rVisit) ^ 3)) *
          (ENNReal.ofReal (Real.sqrt (sparseProbeBathBinDuration T a d) / (rClear / 2)) * K))) := by
  obtain ⟨K, hK, hOld⟩ := exists_sparseProbeInitialBathCellCount_tilted_le
  refine ⟨K, hK, ?_⟩
  intro I J Ω _ _ ν _ b v T w q branch a d R rStay rClear rVisit hClear hVisit hs₀ hs₁ center active anchor M hM
    proposal eligible hNear hGap D hD _ A C hCap hDom μ costs escape
  let F := sparseProbeInitialBathCellCount b.side center rClear rVisit
  let B (p : CanonicalLoopSample b) := ∑ h : Fin b.particles, F (sparseProbeBathBin b T branch a d h p)
  have hF : Measurable F := measurable_sparseProbeInitialBathCellCount b.side center rClear rVisit
  have hB : Measurable B := by
    unfold B
    exact Finset.measurable_sum _ fun h _ ↦ hF.comp (measurable_sparseProbeBathBin b T branch a d h)
  have hPoint (p : CanonicalLoopSample b) (ω : Ω) :
      costs p ω ≤ escape p ω + (M : ℝ≥0∞) * B p := by
    dsimp only [costs, escape, B, F, sparseProbeInitialRetainedBathCost]
    exact sparseProbe_initialRetainedContact_le b.side center (anchor p) (active p) M (hM p)
      (fun j ↦ proposal p j ω) (fun h ↦ sparseProbeBathBin b T branch a d h p) (eligible p) (hNear p) (hGap p)
  refine weighted_mean_le_of_pointwise μ ν costs escape B hB (M : ℝ≥0∞) q _ hPoint ?_
  have hMeasure := lintegral_sparseProbeBathIntensity b v T w q branch a d hF
  change (∫⁻ γ, F γ ∂sparseProbeBathIntensity b v T w q branch a d) = q * ∫⁻ p, B p ∂μ at hMeasure
  exact hMeasure.ge.trans (hOld b v T w q branch a d hClear hVisit hs₀ hs₁ center hD A C hCap hDom)

end
end BoseEinstein
