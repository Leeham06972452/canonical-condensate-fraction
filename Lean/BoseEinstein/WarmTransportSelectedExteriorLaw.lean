import BoseEinstein.WarmTransportCanonicalClosedMass
import BoseEinstein.WarmTransportClosedTerminalRetention

/-! # The actual closed selection preserves the statistics of exposed vertices -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)
variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "Tags" => Finset.powerset (Finset.univ : Finset s.Active)
local notation "law" => fun (F : Finset s.Active) ↦
  s.warmTransportPhysicalClosedRecordLaw F v r reg clearance cap visitors fill
local notation "branch" => fun (F : Finset s.Active) ↦
  s.physicalFreezeBranchLaw v r reg clearance cap visitors F fill

set_option maxHeartbeats 1400000 in
/-- All branch and selection tags are summed with their physical weights.
Any test of the exposed record then has its original fully lifted law. -/
theorem sum_lintegral_warmTransportPhysicalClosedRecordLaw_exterior
    (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ F : Tags, ∀ᵐ z ∂s.warmTransportClosedSelectionReference F.val,
      s.WarmTransportClosedSupportedMean F.val v r reg clearance cap visitors fill ε z)
    {g : s.LiftedExterior → ℝ≥0∞} (hg : Measurable g) :
    (∑ F : Tags, ∑ sel : RemainingArm F.val → Bool, ∫⁻ z, g z.1 ∂law F.val q sel) =
      ∫⁻ p, g p.1 ∂s.fullyLiftedFreezeMeasure v := by
  let Ω := FreezeOutcome s.LiftedExterior s.FreezeArm (Finset.univ : Finset s.Active)
  let test (p : Ω) := g p.2.1.1
  have hTest : Measurable test := Measurable.of_comap_le (le_iInf fun F ↦
    MeasurableSpace.comap_le_iff_le_map.mpr (hg.comp measurable_fst.fst))
  let obs := s.observePhysicalFreeze r reg clearance cap visitors fill
  have hObs : Measurable obs := (s.physicalFreezeGeometry r reg clearance cap visitors fill).measurable_observe
    Finset.univ s.physicalFreezeEnds s.measurable_physicalFreezeEnds fill
  have hTag (F : Tags) : Measurable (tagFreezeOutcome (Ω := s.LiftedExterior) (A := s.FreezeArm) Finset.univ F) :=
    Measurable.of_le_map (iInf_le _ F)
  calc
    _ = ∑ F : Tags, ∫⁻ p, g p.1.1 ∂branch F.val := by
      apply Finset.sum_congr rfl
      intro F _
      rw [← lintegral_finsetSum_measure,
        s.sum_warmTransportPhysicalClosedRecordLaw_eq_marginal F.val v r reg clearance cap visitors fill
          hRange hr hε hq hq₁ hScale hSmall (hMean F)]
      exact lintegral_map (show Measurable (fun z : s.PhysicalFreezeBranchRecord F.val ↦ g z.1) from
        hg.comp measurable_fst) measurable_fst
    _ = ∫⁻ p, test p ∂(s.fullyLiftedFreezeMeasure v).map obs := by
      rw [s.map_observePhysicalFreeze_eq_sum v r reg clearance cap visitors fill, lintegral_finsetSum_measure]
      apply Finset.sum_congr rfl
      intro F _
      rw [lintegral_map hTest (hTag F)]
      rfl
    _ = _ := by
      rw [lintegral_map hTest hObs]
      rfl

end
end BoseEinstein.OpenArmWholePeriodStitch
