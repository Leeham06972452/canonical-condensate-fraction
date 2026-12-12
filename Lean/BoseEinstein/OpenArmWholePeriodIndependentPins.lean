import BoseEinstein.OpenArmWholePeriodStitchedLaw

/-! Stitch independent chronological pinned arms with arbitrary end pins. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory OAI.HardSphere
open scoped ENNReal

open private lintegral_exterior_first from BoseEinstein.OpenArmWholePeriodStitchedLaw

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- This whole-arm integration allows distinct pins on the two sides of
the open root. Every internal joint is still integrated at its original
position and every exterior piece keeps its original measure. -/
theorem lintegral_independentWholeArmPins (pins : s.Arm → LabelledEndpoints ⟨1, b.side⟩)
    (ν : Measure s.ExteriorArray) [SFinite ν] {f : s.JointArray × (s.PieceArray × s.ExteriorArray) → ℝ≥0∞}
    (hf : Measurable f) :
    let Piece := fun a ↦ openArmFinPieceKernel ⟨1, b.side⟩ s.halfTime s.lengths (pins a)
    let Arms := Measure.pi fun a ↦ freePinnedPathLaw ⟨1, b.side⟩ s.armDuration.val (pins a)
    let Heat := ∏ a, bridgeEndpointKernel ⟨1, b.side⟩ s.armDuration.val (fun _ ↦ 1) (pins a)
    (∫⁻ y, ∫⁻ p, f (y, p) ∂(Measure.pi (fun a ↦ Piece a (y a))).prod ν ∂s.jointVolume) =
      ∫⁻ ξ, Heat * ∫⁻ ω, f ((fun a ↦ (s.cutArm (ω a)).1), ((fun a ↦ (s.cutArm (ω a)).2), ξ)) ∂Arms ∂ν := by
  intro Piece Arms Heat
  let κ : Kernel s.JointArray s.PieceArray := openArmIndependentKernels Piece
  let L (ξ : s.ExteriorArray) := ∫⁻ y, ∫⁻ x, f (y, (x, ξ)) ∂κ y ∂s.jointVolume
  let R (ξ : s.ExteriorArray) :=
    Heat * ∫⁻ ω, f ((fun a ↦ (s.cutArm (ω a)).1), ((fun a ↦ (s.cutArm (ω a)).2), ξ)) ∂Arms
  have hLR (ξ : s.ExteriorArray) : L ξ = R ξ := by
    let C := s.Arm → OpenArmFinJoints ⟨1, b.side⟩ s.lengths.length × OpenArmFinPieces ⟨1, b.side⟩ s.lengths.length
    let T (c : C) : s.JointArray × (s.PieceArray × s.ExteriorArray) :=
      ((fun a ↦ (c a).1), ((fun a ↦ (c a).2), ξ))
    have hY : Measurable (fun c : C ↦ fun a ↦ (c a).1) :=
      measurable_pi_iff.mpr (fun a ↦ (measurable_pi_apply a).fst)
    have hX : Measurable (fun c : C ↦ fun a ↦ (c a).2) :=
      measurable_pi_iff.mpr (fun a ↦ (measurable_pi_apply a).snd)
    have hT : Measurable T := hY.prodMk (hX.prodMk measurable_const)
    exact lintegral_openArmIndependentNumberedChains ⟨1, b.side⟩ s.halfTime s.lengths pins (f := f ∘ T) (hf.comp hT)
  exact (lintegral_exterior_first s.jointVolume ν κ hf).trans (lintegral_congr hLR)

end
end BoseEinstein.OpenArmWholePeriodStitch
