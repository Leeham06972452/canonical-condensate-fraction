import BoseEinstein.CuttingOutcomeMeasurement
import BoseEinstein.CuttingAssignedL2
import BoseEinstein.CuttingProductL2

/-!
# Hilbert-space test vectors for the cut measurement
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped InnerProductSpace ENNReal

noncomputable section

/-- The pair of retained and discarded spectral indices for one assignment. -/
abbrev CuttingPairIndex (b : Box) (v : Interaction) (w : ℝ)
    (s : Fin b.particles → Bool) :=
  CuttingDirichletIndex ⟨cuttingRetainedCount s, b.side⟩ v w × ModeAssignment (cuttingDiscardedCount s)

private def cuttingRelabelIsometry (b : Box) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) :
    Lp ℂ 2 ((volume : Measure (Configuration ⟨n, b.side⟩)).prod
      (volume : Measure (Configuration ⟨m, b.side⟩))) →ₗᵢ[ℂ] ConfigurationL2 b :=
  Lp.compMeasurePreservingₗᵢ ℂ (splitPi e.symm)
    (measurePreserving_splitPi (volume : Measure (Torus b.side)) e.symm)

private def cuttingProductTest (b : Box) (v : Interaction) (w : ℝ)
    (s : Fin b.particles → Bool) (p : CuttingPairIndex b v w s) : ConfigurationL2 b :=
  cuttingRelabelIsometry b (cuttingLabelSplit s)
    (cutProductL2 (cuttingDirichletBasis ⟨cuttingRetainedCount s, b.side⟩ v w p.1).val
      (configurationFourierBasis ⟨cuttingDiscardedCount s, b.side⟩ p.2))

set_option maxHeartbeats 850000 in
private theorem orthonormal_cuttingProductTest (b : Box) (v : Interaction) (w : ℝ)
    (s : Fin b.particles → Bool) : Orthonormal ℂ (cuttingProductTest b v w s) := by
  let A : Box := ⟨cuttingRetainedCount s, b.side⟩
  let B : Box := ⟨cuttingDiscardedCount s, b.side⟩
  let μ := (volume : Measure (Configuration A))
  let ν := (volume : Measure (Configuration B))
  let L := (CuttingDirichletWaveSpace A v w).subtypeₗᵢ
  let u : CuttingDirichletIndex A v w → ConfigurationL2 A := L ∘ cuttingDirichletBasis A v w
  let f : ModeAssignment B.particles → ConfigurationL2 B := configurationFourierBasis B
  have hu : Orthonormal ℂ u := L.orthonormal_comp_iff.mpr (cuttingDirichletBasis A v w).orthonormal
  have hf : Orthonormal ℂ f := (configurationFourierBasis B).orthonormal
  let P (p : CuttingPairIndex b v w s) : Lp ℂ 2 (μ.prod ν) := cutProductL2 (u p.1) (f p.2)
  have hP : Orthonormal ℂ P :=
    orthonormal_cutProductL2 (μ := μ) (ν := ν) (u := u) (v := f) hu hf
  let Q := cuttingRelabelIsometry b (cuttingLabelSplit s)
  change Orthonormal ℂ (Q ∘ P)
  exact Q.orthonormal_comp_iff.mpr hP

/-- The joint outcome is measured by taking the inner product with this test vector. -/
def cuttingOutcomeTest (b : Box) (v : Interaction) {w : ℝ} (hw : 0 < w)
    (a : CuttingOutcome b v w) : ConfigurationL2 b :=
  cuttingAssignedOperator b hw a.1 (cuttingProductTest b v w a.1 a.2)

theorem norm_cuttingOutcomeTest_le (b : Box) (v : Interaction) {w : ℝ} (hw : 0 < w)
    (a : CuttingOutcome b v w) : ‖cuttingOutcomeTest b v hw a‖ ≤ 1 :=
  (norm_cuttingAssignedOperator_le b hw a.1 _).trans_eq
    ((orthonormal_cuttingProductTest b v w a.1).norm_eq_one a.2)

set_option maxHeartbeats 850000 in
theorem cuttingOutcomeWeight_eq_inner (b : Box) (v : Interaction) {w : ℝ} (hw : 0 < w)
    (f : SmoothTest b v) (a : CuttingOutcome b v w) :
    cuttingOutcomeWeight b v hw f a = ‖⟪cuttingOutcomeTest b v hw a, f.jet.1⟫_ℂ‖ ^ 2 := by
  let e := cuttingLabelSplit a.1
  let μ := (volume : Measure (Configuration ⟨cuttingRetainedCount a.1, b.side⟩))
  let ν := (volume : Measure (Configuration ⟨cuttingDiscardedCount a.1, b.side⟩))
  let Q := splitPi (A := Torus b.side) e.symm
  let hQ := measurePreserving_splitPi (volume : Measure (Torus b.side)) e.symm
  let F := cuttingProductWave b v e hw f
  obtain ⟨C, hC⟩ := exists_bound_cuttingProductWave b v e hw f
  have hF : MemLp F 2 (μ.prod ν) := MemLp.of_bound
    (measurable_cuttingProductWave b v e hw f).aestronglyMeasurable C (Eventually.of_forall hC)
  have hCut : cuttingAssignedOperator b hw a.1 f.jet.1 =
      cuttingRelabelIsometry b e (hF.toLp F) := by
    apply Lp.ext
    have hPull := (Lp.coeFn_compMeasurePreserving (hF.toLp F) hQ)
    have hRep := hF.coeFn_toLp.comp_tendsto hQ.quasiMeasurePreserving.tendsto_ae
    filter_upwards [cuttingAssignedOperator_ae b hw a.1 f.jet.1, hPull, hRep, f.memLp.coeFn_toLp]
      with X h₁ h₂ h₃ h₄
    change cuttingRelabelIsometry b e (hF.toLp F) X = hF.toLp F (Q X) at h₂
    change hF.toLp F (Q X) = F (Q X) at h₃
    rw [h₁, h₂, h₃]
    change cuttingAssignedWave b (cuttingSeamAngle b.side w) a.1 f.jet.1 X = F (Q X)
    simp only [F, cuttingProductWave, Function.comp_apply, Q, MeasurableEquiv.symm_apply_apply,
      e, cuttingAssignment_cuttingLabelSplit, cuttingSmoothTest_toFun]
    change f.jet.1 X = f.toFun X at h₄
    simp only [cuttingAssignedWave, h₄]
  rw [cuttingOutcomeWeight, cutProductCoefficient_eq_inner hF, cuttingOutcomeTest,
    inner_cuttingAssignedOperator_left, hCut, cuttingProductTest, LinearIsometry.inner_map_map]

theorem cuttingOutcome_summable_fiber (b : Box) (v : Interaction) {w : ℝ} (hw : 0 < w)
    (ψ : ConfigurationL2 b) (s : Fin b.particles → Bool) :
    Summable (fun p : CuttingPairIndex b v w s ↦ ‖⟪cuttingOutcomeTest b v hw ⟨s, p⟩, ψ⟫_ℂ‖ ^ 2) := by
  have h (p : CuttingPairIndex b v w s) :
      ⟪cuttingOutcomeTest b v hw ⟨s, p⟩, ψ⟫_ℂ =
        ⟪cuttingProductTest b v w s p, cuttingAssignedOperator b hw s ψ⟫_ℂ :=
    inner_cuttingAssignedOperator_left b hw s _ _
  simpa only [h] using (orthonormal_cuttingProductTest b v w s).inner_products_summable
    (cuttingAssignedOperator b hw s ψ)

/-- The outcome tests give a summable square coefficient family on the whole wave space. -/
theorem summable_cuttingOutcomeTest (b : Box) (v : Interaction) {w : ℝ} (hw : 0 < w)
    (ψ : ConfigurationL2 b) :
    Summable (fun a : CuttingOutcome b v w ↦ ‖⟪cuttingOutcomeTest b v hw a, ψ⟫_ℂ‖ ^ 2) :=
  (summable_sigma_of_nonneg (fun _ ↦ sq_nonneg _)).2
    ⟨cuttingOutcome_summable_fiber b v hw ψ, (hasSum_fintype _).summable⟩

/-- Bessel's inequality on one branch of the cut. -/
theorem cuttingOutcome_tsum_fiber_le (b : Box) (v : Interaction) {w : ℝ} (hw : 0 < w)
    (ψ : ConfigurationL2 b) (s : Fin b.particles → Bool) :
    (∑' p : CuttingPairIndex b v w s, ‖⟪cuttingOutcomeTest b v hw ⟨s, p⟩, ψ⟫_ℂ‖ ^ 2) ≤
      ‖cuttingAssignedOperator b hw s ψ‖ ^ 2 := by
  have h (p : CuttingPairIndex b v w s) :
      ⟪cuttingOutcomeTest b v hw ⟨s, p⟩, ψ⟫_ℂ =
        ⟪cuttingProductTest b v w s p, cuttingAssignedOperator b hw s ψ⟫_ℂ :=
    inner_cuttingAssignedOperator_left b hw s _ _
  simpa only [h] using (orthonormal_cuttingProductTest b v w s).tsum_inner_products_le
    (cuttingAssignedOperator b hw s ψ)

/-- Bessel's inequality after summing over the label assignments. -/
theorem tsum_cuttingOutcomeTest_le (b : Box) (v : Interaction) {w : ℝ} (hw : 0 < w)
    (ψ : ConfigurationL2 b) :
    (∑' a : CuttingOutcome b v w, ‖⟪cuttingOutcomeTest b v hw a, ψ⟫_ℂ‖ ^ 2) ≤ ‖ψ‖ ^ 2 := by
  rw [(summable_cuttingOutcomeTest b v hw ψ).tsum_sigma' (cuttingOutcome_summable_fiber b v hw ψ),
    tsum_fintype, ← sum_norm_sq_cuttingAssignedOperator b hw ψ]
  exact Finset.sum_le_sum (fun s _ ↦ cuttingOutcome_tsum_fiber_le b v hw ψ s)

end
end BoseEinstein
