import BoseEinstein.FreePinnedPathLaw
import BoseEinstein.PinnedBridgeSplit
import BoseEinstein.WindingFibre
import OAI.Analysis.HardSphere.Conditioning.ReverseConfigurationPath

/-! # Exact reversal of the fixed-endpoint pinned path -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

private theorem reversePinnedBridge_preserving :
    MeasurePreserving (fun ω : C(Time, ℝ) ↦ ω.comp reverseTime) bridgeLaw bridgeLaw := by
  have hC : Continuous (fun ω : C(Time, ℝ) ↦ ω.comp reverseTime) :=
    (ContinuousMap.compCLM ℝ ℝ reverseTime).continuous
  have hCenter := centerAtEndpoint_preserving
  have hAe : (fun ω : C(Time, ℝ) ↦ (centerAtEndpoint ω).comp reverseTime) =ᵐ[wiener]
      (centerAtEndpoint ∘ reverseIncrements) := by
    filter_upwards [wiener_start_zero] with ω hω
    ext s
    simp only [Function.comp_apply, ContinuousMap.comp_apply, centerAtEndpoint_apply,
      reverseIncrements_apply, reverseTime_one, hω]
    simp only [reverseTime, ContinuousMap.coe_mk]
    ring
  refine ⟨hC.measurable, ?_⟩
  conv_lhs => rw [← hCenter.map_eq]
  rw [Measure.map_map hC.measurable measurable_centerAtEndpoint]
  change wiener.map (fun ω ↦ (centerAtEndpoint ω).comp reverseTime) = _
  rw [Measure.map_congr hAe, ← Measure.map_map measurable_centerAtEndpoint
    reverseIncrements_preserving.measurable, reverseIncrements_preserving.map_eq, hCenter.map_eq]

private def reverseCoordinateBridge (b : Box) (β : CoordinatePaths b.particles) : CoordinatePaths b.particles :=
  fun j ↦ (β j).comp reverseTime

private theorem reverseCoordinateBridge_preserving (b : Box) :
    MeasurePreserving (reverseCoordinateBridge b) (coordinateBridge b.particles) (coordinateBridge b.particles) :=
  measurePreserving_pi _ _ (fun _ : Direction b ↦ reversePinnedBridge_preserving)

private theorem displaceConfiguration_neg_winding (b : Box) (e : LabelledEndpoints b)
    (n : Direction b → ℤ) :
    displaceConfiguration b e.2 (-windingDisplacement b e n) = e.1 := by
  ext i j
  have h := congrFun (congrFun (displaceConfiguration_windingDisplacement b e n) i) j
  let z := windingDisplacement b e n (i, j)
  change e.1 i j + (z : AddCircle b.side.val) = e.2 i j at h
  change e.2 i j + ((-z : ℝ) : AddCircle b.side.val) = e.1 i j
  rw [← h, AddCircle.coe_neg]
  simp

private theorem exists_reverseWindingEquiv (b : Box) (e : LabelledEndpoints b) :
    ∃ E : (Direction b → ℤ) ≃ (Direction b → ℤ),
      ∀ n, windingDisplacement b e.swap (E n) = -windingDisplacement b e n := by
  choose F hF _ using fun n ↦ existsUnique_windingDisplacement b e.swap _
    (displaceConfiguration_neg_winding b e n)
  choose G hG _ using fun n ↦ existsUnique_windingDisplacement b e _
    (displaceConfiguration_neg_winding b e.swap n)
  refine ⟨⟨F, G, ?_, ?_⟩, hF⟩
  · intro n
    apply windingDisplacement_injective b e
    rw [hG, hF, neg_neg]
  · intro n
    apply windingDisplacement_injective b e.swap
    rw [hF, hG, neg_neg]

private theorem reverse_loopBranchPath (b : Box) (t : ℝ) (e : LabelledEndpoints b)
    (n m : Direction b → ℤ) (hNeg : windingDisplacement b e.swap m = -windingDisplacement b e n)
    (β : CoordinatePaths b.particles) :
    reverseConfigurationPath b.particles b.side (loopBranchPath b t e (n, β)) =
      loopBranchPath b t e.swap (m, reverseCoordinateBridge b β) := by
  ext s i j
  let z := windingDisplacement b e n (i, j)
  let v := Real.sqrt (2 * t) * β (i, j) (reverseTime s)
  have hEnd := congrFun (congrFun (displaceConfiguration_windingDisplacement b e n) i) j
  change e.1 i j + (z : AddCircle b.side.val) = e.2 i j at hEnd
  have hW : windingDisplacement b e.swap m (i, j) = -z := congrFun hNeg (i, j)
  change e.1 i j + ((((1 - (s : ℝ)) * z + v) : ℝ) : AddCircle b.side.val) =
    e.2 i j + ((((s : ℝ) * windingDisplacement b e.swap m (i, j) + v) : ℝ) : AddCircle b.side.val)
  rw [hW, show (1 - (s : ℝ)) * z + v = z + ((s : ℝ) * (-z) + v) by ring,
    AddCircle.coe_add, ← add_assoc, hEnd]

/-- Reverse a fixed-endpoint bridge by negating its unfolded winding
displacement and reversing its pinned noise. All winding weights are
preserved, including for paths that wind around the torus. -/
theorem bridgeEndpointKernel_comp_reverse (b : Box) (t : ℝ) (e : LabelledEndpoints b)
    {w : ConfigurationPath b.particles b.side → ℝ≥0∞} (hw : Measurable w) :
    bridgeEndpointKernel b t (w ∘ reverseConfigurationPath b.particles b.side) e =
      bridgeEndpointKernel b t w e.swap := by
  obtain ⟨E, hE⟩ := exists_reverseWindingEquiv b e
  let z := windingDisplacement b e
  let z' := windingDisplacement b e.swap
  let f (m : Direction b → ℤ) := displacementPDF b t (z' m) *
    bridgeWeightAverage b t w e.2 (z' m)
  change (∑' n, displacementPDF b t (z n) *
    bridgeWeightAverage b t (w ∘ reverseConfigurationPath b.particles b.side) e.1 (z n)) = ∑' m, f m
  rw [← E.tsum_eq f]
  apply tsum_congr
  intro n
  have hPDF : displacementPDF b t (z' (E n)) = displacementPDF b t (z n) := by
    change displacementPDF b t (windingDisplacement b e.swap (E n)) =
      displacementPDF b t (windingDisplacement b e n)
    rw [hE, displacementPDF_neg]
  change displacementPDF b t (z n) * _ = displacementPDF b t (z' (E n)) * _
  rw [hPDF]
  congr 1
  let B (β : CoordinatePaths b.particles) := loopBranchPath b t e.swap (E n, β)
  have hB : Measurable B := (measurable_loopBranchPath_fixedEndpoints b t e.swap).comp
    (measurable_const.prodMk measurable_id)
  change (∫⁻ β, w (reverseConfigurationPath b.particles b.side (loopBranchPath b t e (n, β)))
      ∂coordinateBridge b.particles) = ∫⁻ β, w (B β) ∂coordinateBridge b.particles
  calc
    _ = ∫⁻ β, (w ∘ B) (reverseCoordinateBridge b β) ∂coordinateBridge b.particles :=
      lintegral_congr (fun β ↦ congrArg w (reverse_loopBranchPath b t e n (E n) (hE n) β))
    _ = _ := (reverseCoordinateBridge_preserving b).lintegral_comp (hw.comp hB)

/-- Time reversal exchanges the two prescribed endpoints of a free
canonical pinned path. -/
theorem map_freePinnedPathLaw_reverse (b : Box) (t : ℝ) (e : LabelledEndpoints b) :
    (freePinnedPathLaw b t e).map (reverseConfigurationPath b.particles b.side) =
      freePinnedPathLaw b t e.swap := by
  refine Measure.ext_of_lintegral _ (fun w hw ↦ ?_)
  let R := reverseConfigurationPath b.particles b.side
  have hR : Measurable R := (reverseConfigurationPath_continuous b.particles b.side).measurable
  have hK : bridgeEndpointKernel b t (fun _ ↦ 1) e = bridgeEndpointKernel b t (fun _ ↦ 1) e.swap :=
    bridgeEndpointKernel_comp_reverse b t e measurable_const
  rw [lintegral_map hw hR]
  change (∫⁻ ω, (w ∘ R) ω ∂freePinnedPathLaw b t e) = _
  rw [lintegral_freePinnedPathLaw b t e (hw.comp hR), lintegral_freePinnedPathLaw b t e.swap hw,
    bridgeEndpointKernel_comp_reverse b t e hw, hK]

end
end BoseEinstein
