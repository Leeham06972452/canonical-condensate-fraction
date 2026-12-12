import BoseEinstein.ExchangeFillingNativeManyChartPlateauFeatures
import BoseEinstein.ExchangeFillingNativeManyChartScreenMeasurable

/-! Remote physical particles are unchanged by every native upper exchange branch. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private coefficient destination partner physicalAngle auxiliaryAngle sineCoefficient
  from BoseEinstein.ExchangeFillingNativeManyChartLabelled

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M

/-- The union of the actual physical exchange charts. -/
def physicalChartUnion : Set (Torus L) := ⋃ c, localExchangeCell L (F.physicalOrigin c) (F.H c)

omit [DecidableEq C] in
theorem measurableSet_physicalChartUnion : MeasurableSet F.physicalChartUnion :=
  MeasurableSet.iUnion (fun c ↦ measurableSet_localExchangeCell L (F.physicalOrigin c) (F.H c))

/-- The original label indicates a physical particle outside every exchange chart. -/
def remotePhysicalFeature : InputPoint → ℕ := Sum.elim (fun x ↦ if x ∈ F.physicalChartUnion then 0 else 1) (fun _ ↦ 0)

/-- The same test is read on the actual output, regardless of discard tags. -/
def outputRemotePhysicalFeature : Point → ℕ := F.remotePhysicalFeature ∘ forgetRoute

omit [Fintype C] [DecidableEq C] in
theorem remotePhysicalFeature_le (x : InputPoint) : F.remotePhysicalFeature x ≤ if inputPhysicalTag x then 0 else 1 := by
  rcases x with x | x
  · by_cases h : x ∈ F.physicalChartUnion <;> simp [remotePhysicalFeature, inputPhysicalTag, h]
  · exact le_rfl

omit [DecidableEq C] in
theorem measurable_remotePhysicalFeature [MeasurableSpace C] : Measurable F.remotePhysicalFeature :=
  Measurable.sumElim (Measurable.ite F.measurableSet_physicalChartUnion measurable_const measurable_const) measurable_const

set_option maxHeartbeats 850000 in
private theorem remotePhysicalFeature_destination (y : Point) (k : Option C)
    (hk : coefficient F k y ≠ 0) : F.remotePhysicalFeature (forgetRoute (destination F k y)) = F.outputRemotePhysicalFeature y := by
  cases k with
  | none => rfl
  | some c =>
    rcases y with x | ⟨e, d, x⟩
    · have hA : physicalAngle F c x ≠ 0 := by
        intro h
        apply hk
        simp [coefficient, sineCoefficient, h]
      have hMem : x ∈ F.physicalChartUnion := mem_iUnion.mpr ⟨c,
        localExchangeInset_subset (F.margin_pos c) (F.support_angle c hA)⟩
      simp [outputRemotePhysicalFeature, remotePhysicalFeature, forgetRoute, destination, partner, hMem]
    · cases d
      · have he : e = c := by
          by_contra h
          apply hk
          simp [coefficient, sineCoefficient, h]
        subst c
        have hA : auxiliaryAngle F e x ≠ 0 := by
          intro h
          apply hk
          simp [coefficient, sineCoefficient, h]
        have hMem : localExchangeTransport M L (F.auxiliaryOrigin e) (F.physicalOrigin e) x ∈ F.physicalChartUnion :=
          mem_iUnion.mpr ⟨e, localExchangeTransport_mem M L _ _ (F.physicalFits e)
            (localExchangeInset_subset (F.margin_pos e) (F.support_angle e hA))⟩
        simp [outputRemotePhysicalFeature, remotePhysicalFeature, forgetRoute, destination, partner, hMem]
      · exact (hk (by simp [coefficient, sineCoefficient])).elim

variable [MeasurableSpace C] [MeasurableSingletonClass C] {m : ℕ}

local notation "Label" => Fin (m + 1)
local notation "ν" => Measure.pi (fun _ : Label ↦ inputVolume C L M)
local notation "μ" => Measure.pi (fun _ : Label ↦ pointVolume C L M)

/-- The native upper joint wave preserves every test of all remote
physical indicators, going back through both exchange stages. -/
theorem lintegral_upperJoint_remotePhysicalFeature (K r : ℝ)
    (U : (Label → InputPoint) → ℂ) (hU : Measurable U)
    (G : (Label → ℕ) → ℝ) (hG : Measurable G) (hG₀ : ∀ z, 0 ≤ G z) :
    (∫⁻ z, ENNReal.ofReal (‖F.jointValue (F.upperScreenAngle K r) U z‖ ^ 2) *
      ENNReal.ofReal (G (fun a ↦ F.outputRemotePhysicalFeature (z a))) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2) * ENNReal.ofReal (G (fun a ↦ F.remotePhysicalFeature (z a))) ∂ν :=
  F.lintegral_jointValue_feature F.remotePhysicalFeature F.outputRemotePhysicalFeature F.measurable_remotePhysicalFeature
    F.remotePhysicalFeature_destination (F.upperScreenAngle K r) (F.measurable_upperScreenAngle K r)
    (fun x i y hy ↦ by rw [upperScreenAngle, hy]) U hU G hG hG₀

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
