import BoseEinstein.WarmTransportCrossedOrderedCanonicalTV

/-! The physical route estimate on a canonical fibre gives the same
variation bound for the canonical terminal rectangle. -/

namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere

open private signed_totalVariation_map_le from BoseEinstein.WarmTransportCrossedOrbitTV

noncomputable section

variable {b : Box} {T : Temperature} {k : ℕ}

/-- Reading the original canonical record tag with its fibre cannot
increase total variation, so the ordered route estimate is valid on
the full canonical remainder measure space. -/
theorem warmTransportCanonicalRemainderMap_totalVariation_le
    (i : WholePeriodCanonicalRecordTag b T k) (P Q : Measure (WholePeriodCanonicalRemainderFibre b T k i))
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    let f : WholePeriodCanonicalRemainderFibre b T k i → WholePeriodCanonicalRemainder b T k := Sigma.mk i
    ((P.map f).toSignedMeasure - (Q.map f).toSignedMeasure).totalVariation univ ≤
      (P.toSignedMeasure - Q.toSignedMeasure).totalVariation univ := by
  intro f
  have hf : Measurable f := (measurableEmbedding_deletionSigmaMk i).measurable
  rw [deletion_toSignedMeasure_map hf, deletion_toSignedMeasure_map hf]
  have hDiff := (VectorMeasure.mapGm f).map_sub P.toSignedMeasure Q.toSignedMeasure
  exact hDiff ▸ signed_totalVariation_map_le (P.toSignedMeasure - Q.toSignedMeasure) hf

end
end BoseEinstein
