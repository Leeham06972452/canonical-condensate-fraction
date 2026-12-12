import BoseEinstein.SparseProbeWarmSurvivalBathOnly

/-! Direct warm survival after the Kato and self-contact bounds. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal

open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect
open private SparseWarmPiece from BoseEinstein.SparseProbeWarmSelfContactUnion
open private μ₃ from BoseEinstein.SparseProbeCrossArmBinContact

noncomputable section

private theorem sparseWarmSelfWindingTail_ne_top (L a H : ℝ) :
    sparseWarmSelfWindingTail L a H ≠ ∞ := by
  unfold sparseWarmSelfWindingTail
  exact ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩

set_option maxHeartbeats 1900000 in
/-- The true sparse weighted warm proposal retains the probe volume
after the uniform field and self-contact losses and the actual bath loss. -/
theorem exists_sparseWholePeriodDirectSurvival_sparse_lower_bathOnly
    {C : ℝ≥0∞} (hC : C ≠ ∞) {ν c₀ A H : ℝ} (hν : ν < 1)
    (hc₀ : 0 < c₀) (hA : 0 ≤ A) (hH : 0 ≤ H) :
    ∃ B J : ℝ, 0 ≤ B ∧ 0 ≤ J ∧
      ∀ {ι : Type*} [Fintype ι] {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)
        [Subsingleton s.Active] (root : s.Active) (sites : ι → Torus b.side) {r K : ℝ},
        0 < r → r ≤ K → 4 * K < b.side.val → s.armDuration.val ≤ 4 * K ^ 2 →
        SparseTorusGrowth b.side sites r K C ν →
      ∀ (ε : ℝ), 0 ≤ ε → ∀ {w : Torus b.side → ℝ}, Measurable w → (∀ x, 0 ≤ w x) →
        ∀ (M : ℝ), (∀ x, |w x| ≤ M) →
        (∀ x, ENNReal.ofReal (w x) ≤ ENNReal.ofReal (ε / r ^ 2) * sparseTorusEnvelope b.side r sites x) →
      ∀ (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray) {D : Set (Torus b.side)},
        MeasurableSet D → c₀ ≤ s.halfTime.val →
        (∀ x ∈ D, ∀ d, torusDistance b.side (s.sparseWholePeriodAnchor root z (sparseRootArmIndex s root d).2) x ≤
          (H / 2) * Real.sqrt (2 * s.armDuration.val)) →
      ∀ {u a : ℝ}, 0 < u → 0 ≤ a → a ≤ A * u → 4 * u ^ 2 ≤ s.halfTime.val →
      let m := sparseWarmPhysicalMeshSize u s.halfTime.val
      let μ := staticProbeRootDirectProposal b D
      let y := s.sparseWholePeriodCenteredEnd root z
      let P := s.sparseWholePeriodDirectSample root z ξ (y 0) (y 1)
      let T := (((m * (Fintype.card (SparseWarmPiece s)) ^ 2 : ℕ) : ℝ≥0∞) *
        sparseWarmSelfWindingTail b.side.val (Real.sqrt (2 * s.armDuration.val)) H).toReal
      ENNReal.ofReal (max 0 (((1 - B * ε) - (J * u * s.armDuration.val + T)) *
        (volume : Measure (Torus b.side)).real D - μ.real (P ⁻¹' s.sparseWholePeriodBathBad a))) ≤
      ∫⁻ x in D, ∫⁻ β, s.sparseWholePeriodLiveWeight a w (P (x, β)) ∂Bridge.law.prod Bridge.law := by
  obtain ⟨B, hB, hField⟩ := exists_sparseWholePeriodDirectSurvival_sparse_lower hC hν
  obtain ⟨J, hJ, hReject⟩ := exists_sparseWholePeriodDirect_rejected_le_dilute_self_add_bath hc₀ hA hH
  refine ⟨B, J, hB, hJ, ?_⟩
  intro ι _ b k s _ root sites r K hr hrK hSide hTime hGrowth ε hε w hw hw₀ M hM hDom z ξ D hD ht hPins u a hu ha haA
    hSmall m μ y P T
  let clear := (fun p ↦ (s.reconstruct (P p)).2) ⁻¹' s.sparseWholePeriodLiveClear a
  let W : ℝ≥0∞ := ((m * (Fintype.card (SparseWarmPiece s)) ^ 2 : ℕ) : ℝ≥0∞) *
    sparseWarmSelfWindingTail b.side.val (Real.sqrt (2 * s.armDuration.val)) H
  let V := (volume : Measure (Torus b.side)) D
  let bath := P ⁻¹' s.sparseWholePeriodBathBad a
  have : IsFiniteMeasure μ := by unfold μ staticProbeRootDirectProposal; infer_instance
  have hBad : μ clearᶜ ≤ V * (ENNReal.ofReal (J * u * s.armDuration.val) + W) + μ bath :=
    hReject s root z ξ hD ht hPins hu ha haA hSmall
  have hW : W ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (sparseWarmSelfWindingTail_ne_top _ _ _)
  have hSum : V * (ENNReal.ofReal (J * u * s.armDuration.val) + W) + μ bath ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (measure_ne_top _ _)
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hW⟩), measure_ne_top _ _⟩
  have hReal := ENNReal.toReal_mono hSum hBad
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _)
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hW⟩)) (measure_ne_top _ _),
    ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.ofReal_ne_top hW,
    ENNReal.toReal_ofReal (by exact mul_nonneg (mul_nonneg hJ hu.le) s.armDuration.property.le)] at hReal
  have hSurvive := hField s root sites hr hrK hSide hTime hGrowth ε hε hw hw₀ M hM hDom a z ξ D
    (s.measurable_sparseWholePeriodCenteredEnd root z 0) (s.measurable_sparseWholePeriodCenteredEnd root z 1)
  refine (ENNReal.ofReal_le_ofReal (max_le_max le_rfl ?_)).trans hSurvive
  change ((1 - B * ε) - (J * u * s.armDuration.val + W.toReal)) * V.toReal - (μ bath).toReal ≤
    (1 - B * ε) * V.toReal - (μ clearᶜ).toReal
  linarith only [hReal]

end
end BoseEinstein.OpenArmWholePeriodStitch
