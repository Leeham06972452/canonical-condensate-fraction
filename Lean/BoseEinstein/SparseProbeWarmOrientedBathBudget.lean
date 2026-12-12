import BoseEinstein.SparseProbeOrientedReferenceBathBudget
import BoseEinstein.SparseProbeWarmBathBudget

/-! Contact expectations for an anchor cell read in physical bath time. -/

namespace BoseEinstein

open MeasureTheory OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal NNReal

noncomputable section

open private sparseProbeBinContactExpectation_smul_proposal from BoseEinstein.SparseProbeWarmBathBudget

private abbrev BathPath (L : SideLength) := ConfigurationPath 1 L

set_option maxHeartbeats 1500000 in
/-- The retained cell may be coupled to the old canonical bath. The
same cubic estimate holds in either direction of the actual bin clock. -/
theorem exists_sparseProbe_warmOrientedCellBinBathBudget {R₀ Γ : ℝ} (hR₀ : 0 ≤ R₀) (hΓ : 0 ≤ Γ) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧
      ∀ {I : Type*} [Fintype I] (b : Box) (v : Interaction) (T : Temperature)
        (w : Torus b.side → ℝ) (q : ℝ≥0∞) (branch : Bool) (a d : Time)
        [SFinite (canonicalStaticFieldTiltedLaw b v T w (-1))]
        {u R : ℝ}, 0 < u → 0 ≤ R → R ≤ u * R₀ → sparseProbeBathBinDuration T a d ≤ u ^ 2 →
      ∀ (k : ℕ) (roots : I → CanonicalLoopSample b → Finset (Fin b.particles)) (side : Fin 2)
        (cell : I → Set (Torus b.side)) (near : Set (Torus b.side × Torus b.side)) (M : ℕ)
        (proposal : I → CanonicalLoopSample b → Fin b.particles → Measure (BathPath b.side))
        (center : I → Point) (V D : ℝ≥0) (σ : ℝ),
        Real.sqrt (4 * (D : ℝ)) ≤ Γ * u → |σ| ≤ Γ * u → ∀ (reverse : Bool),
      ∀ {density : Torus b.side → ℝ≥0∞}, Measurable density →
        ∀ [SFinite ((volume : Measure (Torus b.side)).withDensity density)] (A C P : ℝ≥0∞), P ≠ ∞ →
      (∀ z : Torus b.side, ∑ i, density (z + localTorusPositionProject b.side (center i)) ≤ A) →
      sparseProbeBathIntensity b v T w q branch a d ≤ C •
        (sparseProbeFreeBathLaw b.side (sparseProbeBathBinDuration T a d) density false +
         sparseProbeFreeBathLaw b.side (sparseProbeBathBinDuration T a d) density true) →
      let active (i : I) (p : CanonicalLoopSample b) := sparseProbeRetainedAnchorCell (roots i p)
        (fun _ ↦ p.2.1.1) (fun e ↦ sparseProbeWarmAnchorLabel b k e p) cell near M side i
      let read (p : _) := if reverse then reverseConfigurationPath 1 b.side (sparseProbeReadBinRecord b.side p)
        else sparseProbeReadBinRecord b.side p
      (∀ i p j, j ∈ active i p → proposal i p j ≤ P • (sparseProbeReferenceBinRecord (center i) V D σ).map read) →
      (∑ i, q * ∫⁻ p, ∑ j ∈ active i p, ∫⁻ γ, ∑ h : Fin b.particles,
        (sparseProbeBinContact b.side R).indicator 1 (γ, sparseProbeBathBin b T branch a d h p)
        ∂proposal i p j ∂canonicalStaticFieldTiltedLaw b v T w (-1)) ≤
        ((M : ℝ≥0∞) * P) * (ENNReal.ofReal (u ^ 3) * (C * (A * K))) := by
  obtain ⟨K, hK, hRef⟩ := exists_sparseProbe_sum_orientedReferenceBinBathContact_le hR₀ hΓ
  refine ⟨K, hK, ?_⟩
  intro I _ b v T w q branch a d _ u R hu hR hRange hBin k roots side cell near M proposal center V D σ hD hσ
    reverse density hDensity _ A C P hP hCap hBath active read hDom
  let ρ (i : I) := (sparseProbeReferenceBinRecord (center i) V D σ).map read
  have hρ (i : I) : IsFiniteMeasure (ρ i) := by
    have hRead : Measurable read := by
      cases reverse
      · exact measurable_sparseProbeReadBinRecord b.side
      · exact (reverseConfigurationPath_continuous 1 b.side).measurable.comp (measurable_sparseProbeReadBinRecord b.side)
    change IsFiniteMeasure ((sparseProbeReferenceBinRecord (center i) V D σ).map read)
    rw [← map_sparseProbeReferenceRecordFromNoise,
      Measure.map_map hRead (measurable_sparseProbeReferenceRecordFromNoise _ _ _ _)]
    infer_instance
  have hρ' (i : I) : IsFiniteMeasure (P • ρ i) := (ρ i).smul_finite hP
  let bath := sparseProbeBathIntensity b v T w q branch a d
  have hRefBound : (∑ i, sparseProbeBinContactExpectation b.side R (ρ i) bath) ≤
      ENNReal.ofReal (u ^ 3) * (C * (A * K)) :=
    hRef b.side hu hR hRange hBin center V D σ hD hσ reverse bath hDensity A C hCap hBath
  have hCell (i : I) :
      (q * ∫⁻ p, ∑ j ∈ active i p, ∫⁻ γ, ∑ h : Fin b.particles,
        (sparseProbeBinContact b.side R).indicator 1 (γ, sparseProbeBathBin b T branch a d h p)
        ∂proposal i p j ∂canonicalStaticFieldTiltedLaw b v T w (-1)) ≤
        ((M : ℝ≥0∞) * P) * sparseProbeBinContactExpectation b.side R (ρ i) bath := by
    have h := sparseProbe_warmCellContact_le b v T w q branch a d R k (roots i) side cell near M i
      (proposal i) (P • ρ i) (hDom i)
    dsimp only at h
    rw [sparseProbeBinContactExpectation_smul_proposal, ← mul_assoc] at h
    exact h
  calc
    _ ≤ ∑ i, ((M : ℝ≥0∞) * P) * sparseProbeBinContactExpectation b.side R (ρ i) bath :=
      Finset.sum_le_sum fun i _ ↦ hCell i
    _ = ((M : ℝ≥0∞) * P) * ∑ i, sparseProbeBinContactExpectation b.side R (ρ i) bath := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul' le_rfl hRefBound

end
end BoseEinstein
