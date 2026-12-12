import BoseEinstein.FreePinnedPathLaw

/-!
# Endpoint support of the free pinned path law
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 950000 in
theorem freePinnedPathLaw_endpoints_ae (b : Box) (t : ℝ) (e : LabelledEndpoints b) :
    ∀ᵐ ω ∂freePinnedPathLaw b t e, (ω 0, ω 1) = e := by
  let μ := (loopBranchReference b).withDensity (freeLoopBranchWeight b t e)
  let P := loopBranchPath b t e
  have hP := measurable_loopBranchPath_fixedEndpoints b t e
  let E := pathEndpoints b
  have hE : Measurable E := measurable_pathEndpoints b
  have hRef : ∀ᵐ r ∂loopBranchReference b, E (P r) = e := by
    have hβ := (Measure.quasiMeasurePreserving_snd
      (μ := (Measure.count : Measure (Direction b → ℤ)))
      (ν := coordinateBridge b.particles)).ae (coordinateBridge_endpoints b.particles)
    filter_upwards [hβ] with r hr
    apply Prod.ext
    · change displaceConfiguration b e.1
          (fun j ↦ (0 : ℝ) * windingDisplacement b e r.1 j + Real.sqrt (2 * t) * r.2 j 0) = e.1
      ext i j
      simp [displaceConfiguration, (hr (i, j)).1]
    · change displaceConfiguration b e.1
          (fun j ↦ (1 : ℝ) * windingDisplacement b e r.1 j + Real.sqrt (2 * t) * r.2 j 1) = e.2
      have hD : (fun j ↦ (1 : ℝ) * windingDisplacement b e r.1 j +
          Real.sqrt (2 * t) * r.2 j 1) = windingDisplacement b e r.1 := by
        funext j
        simp [(hr j).2]
      rw [hD, displaceConfiguration_windingDisplacement]
  have hAe : ∀ᵐ ω ∂μ.map P, E ω = e :=
    (ae_map_iff hP.aemeasurable (measurableSet_eq_fun hE measurable_const)).mpr
      ((withDensity_absolutelyContinuous _ _).ae_le hRef)
  exact Measure.ae_smul_measure hAe (bridgeEndpointKernel b t (fun _ ↦ 1) e)⁻¹

end
end BoseEinstein
