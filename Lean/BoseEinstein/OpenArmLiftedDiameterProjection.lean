import BoseEinstein.OpenArmLiftedDiameterTail
import BoseEinstein.TorusLocalPosition
import Mathlib.Topology.Order.IntermediateValue

/-! # Detecting a large lifted arm diameter on its projected path -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere (ConfigurationPath)
open OAI.HardSphere.Bridge (leg)
open OAI.HardSphere.Wiener (Time)

noncomputable section

/-- A projected path has two positions separated by more than `R`. -/
def openArmProjectedDiameterFail (L : SideLength) (R : ℝ) : Set (ConfigurationPath 1 L) :=
  {γ | ∃ s u : Time, R < torusDistance L (γ s 0) (γ u 0)}

set_option maxHeartbeats 900000 in
theorem measurableSet_openArmProjectedDiameterFail (L : SideLength) (R : ℝ) :
    MeasurableSet (openArmProjectedDiameterFail L R) := by
  have h (s : Time) : Continuous (fun γ : ConfigurationPath 1 L ↦ γ s 0) :=
    (continuous_apply (0 : Fin 1)).comp (continuous_eval_const s)
  have hDist (s u : Time) : Continuous (fun γ : ConfigurationPath 1 L ↦ torusDistance L (γ s 0) (γ u 0)) := by
    let ev (γ : ConfigurationPath 1 L) : Torus L × Torus L := (γ s 0, γ u 0)
    have hev : Continuous ev := (h s).prodMk (h u)
    change Continuous ((fun z : Torus L × Torus L ↦ torusDistance L z.1 z.2) ∘ ev)
    exact (continuous_torusDistance L).comp hev
  rw [show openArmProjectedDiameterFail L R = ⋃ s : Time, ⋃ u : Time,
    {γ : ConfigurationPath 1 L | R < torusDistance L (γ s 0) (γ u 0)} by
      ext γ
      simp only [openArmProjectedDiameterFail, mem_ofPred_eq, mem_iUnion]]
  have hOpen (s u : Time) : IsOpen {γ : ConfigurationPath 1 L | R < torusDistance L (γ s 0) (γ u 0)} :=
    isOpen_lt continuous_const (hDist s u)
  exact (isOpen_iUnion fun s ↦ isOpen_iUnion fun u ↦ hOpen s u).measurableSet

/-- A lifted excursion beyond any threshold below half the torus side
length crosses an intermediate displacement that projects isometrically.
No restriction on the total winding is needed. -/
theorem exists_torusDistance_gt_of_liftedDistance_gt (L : SideLength) {R : ℝ}
    (hR : 0 ≤ R) (hSide : R < L.val / 2) (γ : C(Time, Fin 3 → ℝ)) {s u : Time}
    (h : R < openArmLiftedNorm (γ s - γ u)) :
    ∃ w : Time, R < torusDistance L (localTorusPositionProject L (γ w)) (localTorusPositionProject L (γ u)) := by
  let f (t : Time) := openArmLiftedNorm (γ t - γ u)
  let M := min (L.val / 2) (f s)
  have hM : R < M := lt_min hSide h
  have hf : Continuous f := continuous_openArmLiftedNorm.comp (γ.continuous.sub continuous_const)
  have hu : f u = 0 := by simp [f, openArmLiftedNorm]
  obtain ⟨w, hw⟩ := intermediate_value_univ u s hf
    (show M ∈ Icc (f u) (f s) from ⟨hu.symm ▸ hR.trans hM.le, min_le_right _ _⟩)
  let y := localTorusPositionProject L (γ u)
  let d : Position := WithLp.toLp 2 (γ w - γ u)
  have hProj : localTorusPositionProject L (γ w) = torusProjectLocalPosition L y d := by
    have ha := localTorusPositionProject_add L (γ w - γ u) (γ u)
    rw [sub_add_cancel] at ha
    exact ha
  have hSmall : ‖d‖ ≤ L.val / 2 := by
    change f w ≤ _
    rw [hw]
    exact min_le_left _ _
  refine ⟨w, ?_⟩
  change R < torusDistance L (localTorusPositionProject L (γ w)) y
  rw [hProj, torusDistance_projectLocalPosition_center_eq L y d hSmall]
  change R < f w
  exact hw.symm ▸ hM

theorem openArmPinnedDiameterFail_subset_projected (L : SideLength) (t : ℝ) {R : ℝ}
    (hR : 0 ≤ R) (hSide : R < L.val / 2) :
    openArmPinnedDiameterFail t R ⊆ openArmPinnedSamplePath L t ⁻¹' openArmProjectedDiameterFail L R := by
  rintro p ⟨s, u, h⟩
  obtain ⟨w, hw⟩ := exists_torusDistance_gt_of_liftedDistance_gt L hR hSide (leg t p.1 p.2.1 p.2.2) h
  exact ⟨w, u, by simpa only [openArmPinnedSamplePath_apply] using hw⟩

end
end BoseEinstein
