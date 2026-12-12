import BoseEinstein.WarmTransportSigmaEndpointMargin

/-! # Restoring the original reserved endpoint contribution -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {Y : Type*} [MeasurableSpace Y]

/-- The full canonical law adds the positive reserved contribution to its
moving law. Its marginal variation pays the actual reserved mass once. -/
theorem warmTransportMargin_totalVariation_le_add_reserved
    (P H Q reserve : Measure Y) [IsFiniteMeasure P] [IsFiniteMeasure H] [IsFiniteMeasure Q]
    (hP : P = H + reserve) {loss margin : ℝ}
    (hLoss : 0 ≤ loss) (hMargin : 0 ≤ margin)
    (hReserve : reserve univ ≤ ENNReal.ofReal loss)
    (hTV : (H.toSignedMeasure - Q.toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal margin) :
    (P.toSignedMeasure - Q.toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal (loss + margin) := by
  let _ : IsFiniteMeasure reserve := ⟨hReserve.trans_lt ENNReal.ofReal_lt_top⟩
  have hSigned : P.toSignedMeasure = H.toSignedMeasure + reserve.toSignedMeasure := by
    rw [← Measure.toSignedMeasure_add]
    ext U hU
    rw [Measure.toSignedMeasure_apply_measurable hU, Measure.toSignedMeasure_apply_measurable hU, hP]
  have hDiff : P.toSignedMeasure - Q.toSignedMeasure =
      reserve.toSignedMeasure + (H.toSignedMeasure - Q.toSignedMeasure) := by
    rw [hSigned]
    abel
  rw [hDiff, SignedMeasure.totalVariation_eq_variation, ENNReal.ofReal_add hLoss hMargin]
  refine (VectorMeasure.variation_add_le univ).trans ?_
  rw [Measure.add_apply, Measure.variation_toSignedMeasure, ← SignedMeasure.totalVariation_eq_variation]
  exact add_le_add hReserve hTV

end
end BoseEinstein
