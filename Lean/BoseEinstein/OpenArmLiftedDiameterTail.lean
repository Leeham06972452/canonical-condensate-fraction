import BoseEinstein.OpenArmLiftedPinnedKernel
import BoseEinstein.MarkedSegmentWiener

/-! # Gaussian tails for the actual lifted arm diameter -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge
open scoped ENNReal

open private measurable_windingDisplacement_pair from BoseEinstein.ClosedCycleInsertion

noncomputable section

/-- The diameter test on the actual unwrapped arm, including its winding. -/
def openArmPinnedDiameterFail (t R : ℝ) : Set OpenArmPinnedSample :=
  {p | ∃ s u : Time, R < openArmLiftedNorm (leg t p.1 p.2.1 p.2.2 s - leg t p.1 p.2.1 p.2.2 u)}

theorem measurableSet_openArmPinnedDiameterFail (t R : ℝ) :
    MeasurableSet (openArmPinnedDiameterFail t R) := by
  have hEval (s : Time) : Continuous (fun p : OpenArmPinnedSample ↦ leg t p.1 p.2.1 p.2.2 s) := by
    change Continuous (fun p : OpenArmPinnedSample ↦ fun j ↦ mean p.1 p.2.1 s j + Real.sqrt (2 * t) * p.2.2 j s)
    unfold mean
    fun_prop
  rw [show openArmPinnedDiameterFail t R = ⋃ s : Time, ⋃ u : Time,
    {p | R < openArmLiftedNorm (leg t p.1 p.2.1 p.2.2 s - leg t p.1 p.2.1 p.2.2 u)} by
    ext p
    simp only [openArmPinnedDiameterFail, mem_ofPred_eq, mem_iUnion]]
  exact (isOpen_iUnion fun s ↦ isOpen_iUnion fun u ↦ isOpen_lt continuous_const
    (continuous_openArmLiftedNorm.comp ((hEval s).sub (hEval u)))).measurableSet

private theorem openArmLiftedPinnedSample_norm_sub_eq (L : SideLength) (t : ℝ)
    (e : LabelledEndpoints ⟨1, L⟩) (w : LoopBranch ⟨1, L⟩) (s u : Time) :
    let p := openArmLiftedPinnedSample L e w
    openArmLiftedNorm (leg t p.1 p.2.1 p.2.2 s - leg t p.1 p.2.1 p.2.2 u) =
      MarkedSegment.liftedEuclideanSeparation (MarkedSegment.liftedBridge L t
        (windingDisplacement ⟨1, L⟩ e w.1) w.2) s u := by
  intro p
  rw [openArmLiftedNorm, EuclideanSpace.norm_eq, MarkedSegment.liftedEuclideanSeparation]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change ‖(leg t p.1 p.2.1 p.2.2 s) j - (leg t p.1 p.2.1 p.2.2 u) j‖ ^ 2 = _
  simp only [Real.norm_eq_abs, sq_abs, MarkedSegment.liftedBridge_apply]
  congr 1
  unfold p openArmLiftedPinnedSample leg mean
  simp only [ContinuousMap.coe_mk, Pi.add_apply]
  ring

private theorem openArmPinnedDiameterFail_preimage_subset (L : SideLength) (t R : ℝ)
    (e : LabelledEndpoints ⟨1, L⟩) : openArmLiftedPinnedSample L e ⁻¹' openArmPinnedDiameterFail t R ⊆
      {w : LoopBranch ⟨1, L⟩ | ∃ s u : Time, R < MarkedSegment.liftedSeparation
        (MarkedSegment.liftedBridge L t (windingDisplacement ⟨1, L⟩ e w.1) w.2) s u} := by
  intro w hw
  change openArmLiftedPinnedSample L e w ∈ openArmPinnedDiameterFail t R at hw
  obtain ⟨s, u, h⟩ := hw
  have hEq := openArmLiftedPinnedSample_norm_sub_eq L t e w s u
  dsimp only at hEq
  rw [hEq] at h
  exact ⟨s, u, h.trans_le (MarkedSegment.liftedEuclideanSeparation_le _ s u)⟩

private theorem measurableSet_liftedBridgeDiameterSlice (L : SideLength) (t R : ℝ)
    (z : ConfigurationDisplacement ⟨1, L⟩) : MeasurableSet {β : CoordinatePaths 1 | ∃ s u : Time,
      R < MarkedSegment.liftedSeparation (MarkedSegment.liftedBridge L t z β) s u} := by
  change MeasurableSet ((fun β : CoordinatePaths 1 ↦ (z, β)) ⁻¹'
    {q : ConfigurationDisplacement ⟨1, L⟩ × CoordinatePaths 1 | ∃ s u : Time,
      R < MarkedSegment.liftedSeparation (MarkedSegment.liftedBridge L t q.1 q.2) s u})
  exact (MarkedSegment.isOpen_liftedBridge_diameter L t R).measurableSet.preimage
    (measurable_const.prodMk measurable_id)

set_option maxHeartbeats 1000000 in
/-- After restoring the original pinned heat factor, the actual lifted
diameter failure has an endpoint-uniform Gaussian tail with the heat
kernel at twice the arm duration. -/
theorem exists_openArmLiftedPinnedKernel_diameter_tail :
    ∃ (c : ℝ) (C : ℝ≥0∞), 0 < c ∧ C < ∞ ∧ ∀ (L : SideLength) {t : ℝ} (ht : 0 < t)
      {R : ℝ}, 0 ≤ R → ∀ e : LabelledEndpoints ⟨1, L⟩,
      freeTorusHeatKernel L t (e.1 0) (e.2 0) * openArmLiftedPinnedKernel L ht e (openArmPinnedDiameterFail t R) ≤
        C * ENNReal.ofReal (Real.exp (-c * R ^ 2 / t)) * freeTorusHeatKernel L (2 * t) (e.1 0) (e.2 0) := by
  obtain ⟨c, C, hc, hC, hTail⟩ := MarkedSegment.exists_liftedBridgeEndpointMass_diameter_tail
  refine ⟨c, C, hc, hC, ?_⟩
  intro L t ht R hR e
  let b : Box := ⟨1, L⟩
  let d (n : Direction b → ℤ) := windingDisplacement b e n
  let U (z : ConfigurationDisplacement b) : Set (CoordinatePaths 1) := {β | ∃ s u : Time,
    R < MarkedSegment.liftedSeparation (MarkedSegment.liftedBridge L t z β) s u}
  let S : Set (LoopBranch b) := {w | w.2 ∈ U (d w.1)}
  let A := openArmPinnedDiameterFail t R
  let H := bridgeEndpointKernel b t (fun _ ↦ 1) e
  have hH : H = freeTorusHeatKernel L t (e.1 0) (e.2 0) := by
    change bridgeEndpointKernel b t (fun _ ↦ 1) e = _
    rw [bridgeEndpointKernel_const_one_eq_prod, Fin.prod_univ_one]
  obtain ⟨hH₀, hH₁⟩ := freeEndpointKernel_pos_ne_top b ht e
  have hD : Measurable (fun w : LoopBranch b ↦ d w.1) :=
    (measurable_windingDisplacement_pair b).comp (measurable_const.prodMk measurable_fst)
  have hS : MeasurableSet S := by
    change MeasurableSet ((fun w : LoopBranch b ↦ (d w.1, w.2)) ⁻¹'
      {q : ConfigurationDisplacement b × CoordinatePaths 1 | q.2 ∈ U q.1})
    exact (MarkedSegment.isOpen_liftedBridge_diameter L t R).measurableSet.preimage (hD.prodMk measurable_snd)
  have hA : MeasurableSet A := measurableSet_openArmPinnedDiameterFail t R
  have hSub : openArmLiftedPinnedSample L e ⁻¹' A ⊆ S := openArmPinnedDiameterFail_preimage_subset L t R e
  have hWeight : Measurable (freeLoopBranchWeight b t e) := by
    change Measurable (fun w : LoopBranch b ↦ displacementPDF b t (d w.1))
    exact (measurable_displacementPDF b t).comp hD
  have hMass : (loopBranchReference b).withDensity (freeLoopBranchWeight b t e) S =
      MarkedSegment.liftedBridgeEndpointMass L t U e := by
    rw [withDensity_apply _ hS, ← lintegral_indicator hS, loopBranchReference,
      lintegral_prod _ ((hWeight.indicator hS).aemeasurable), lintegral_count]
    apply tsum_congr
    intro n
    change (∫⁻ β, S.indicator (freeLoopBranchWeight b t e) (n, β) ∂coordinateBridge 1) =
      displacementPDF b t (d n) * coordinateBridge 1 (U (d n))
    have hUn : MeasurableSet (U (d n)) := measurableSet_liftedBridgeDiameterSlice L t R (d n)
    have hInner (β : CoordinatePaths 1) : S.indicator (freeLoopBranchWeight b t e) (n, β) =
        (U (d n)).indicator (fun _ ↦ displacementPDF b t (d n)) β := by
      simp only [indicator, S, mem_ofPred_eq, freeLoopBranchWeight, d]
    exact (lintegral_congr hInner).trans (lintegral_indicator_const hUn _)
  rw [← hH, openArmLiftedPinnedKernel_apply, Measure.map_apply (measurable_openArmLiftedPinnedSample_at L e) hA]
  refine (mul_le_mul' le_rfl (measure_mono hSub)).trans ?_
  change H * openArmPinnedWindingKernel b t e S ≤ _
  rw [openArmPinnedWindingKernel_apply, Measure.smul_apply, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel hH₀.ne' hH₁, one_mul, hMass]
  exact hTail ht hR L e

end
end BoseEinstein
