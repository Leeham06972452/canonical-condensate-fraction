import BoseEinstein.WarmTransportCrossedHeldProbability

/-! # Finite canonical weights on the crossed held source -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal NNReal

noncomputable section

variable {b : Box} {T : Temperature} {k : ℕ}
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "Z" => interactionPartitionFunction b v T
local notation "Index" => WarmTransportCrossedHeldSourceIndex b T k
local notation "W" => warmTransportCrossedHeldSourceWeight (T := T) (k := k) v r reg clearance cap visitors
local notation "V" => warmTransportCrossedHeldSourceFibreMeasure (T := T) (k := k) v r reg clearance cap visitors

theorem warmTransportCrossedHeldSourceWeight_ne_top (hZ : 0 < Z) (α q : ℝ)
    (sites : Set (Torus b.side)) (z : Index) : W α q sites z ≠ ∞ := by
  cases z with
  | inl z =>
    exact ne_of_lt ((tsub_le_self : (1 : ℝ≥0∞) - _ ≤ 1).trans_lt ENNReal.one_lt_top)
  | inr z =>
    have hFac : (b.particles.factorial : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    change warmTransportCrossedHeldWeight v α z.1 ≠ ∞
    unfold warmTransportCrossedHeldWeight wholePeriodCanonicalNormalization
      WholePeriodCanonicalRawBranch.warmTransportCrossedTerminalNameCount
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top
          (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hZ).ne')
            (ENNReal.inv_ne_top.mpr hFac))
          (ENNReal.inv_ne_top.mpr hFac))
        ENNReal.ofReal_ne_top)
      (ENNReal.natCast_ne_top _)

theorem deletionSigmaEnvironment_warmTransportCrossedHeldSourceWeight_toNNReal (hZ : 0 < Z) (α q : ℝ)
    (sites : Set (Torus b.side)) :
    deletionSigmaEnvironment (fun z : Index ↦ ((W α q sites z).toNNReal : ℝ≥0∞)) (V q sites) =
      warmTransportCrossedHeldSourceMeasure (T := T) (k := k) v r reg clearance cap visitors α q sites := by
  simp only [ENNReal.coe_toNNReal (warmTransportCrossedHeldSourceWeight_ne_top
      v r reg clearance cap visitors hZ α q sites _)]
  rfl

theorem isFiniteMeasure_warmTransportCrossedHeldSourceFibreMeasure {q : ℝ}
    (hq : 0 < q) (hq₁ : q ≤ 1) (sites : Set (Torus b.side)) (z : Index) :
    IsFiniteMeasure (V q sites z) := by
  cases z with
  | inl z => exact inferInstanceAs (IsFiniteMeasure (Measure.dirac ()))
  | inr z =>
    exact (wholePeriodCanonicalRecordRepresentative b T k z.1).isFiniteMeasure_warmTransportCrossedHeldFibreMeasure
      z.2.1 v r reg clearance cap visitors hq hq₁ sites z.2.2

omit r reg clearance cap visitors in
/-- The original tag probability times inverse marking volume is the
original terminal weight, including the compatible name count. -/
theorem warmTransportCrossedHeldWeight_mul_inverseMarkVolume
    (i : WholePeriodCanonicalRecordTag b T k) {α : ℝ} (hα : 0 < α) {U : Set (Torus b.side)}
    (hU : 0 < (volume : Measure (Torus b.side)).real U) :
    let p := wholePeriodCanonicalRecordRepresentative b T k i
    warmTransportCrossedHeldWeight v α i *
        ENNReal.ofReal (α * (volume : Measure (Torus b.side)).real U)⁻¹ =
      ((volume : Measure (Torus b.side)) U)⁻¹ * wholePeriodCanonicalNormalization b v T *
        wholePeriodCanonicalMarkWeight b α p.2.2.1 *
          p.warmTransportCrossedTerminalNameCount p.warmTransportCrossedReservedAnchor := by
  intro p
  rw [warmTransportCrossedHeldWeight, wholePeriodCanonicalMarkWeight,
    ENNReal.ofReal_inv_of_pos (mul_pos hα hU), ENNReal.ofReal_mul hα.le,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.mul_inv]
  · ac_rfl
  · exact Or.inl (ENNReal.ofReal_pos.mpr hα).ne'
  · exact Or.inl ENNReal.ofReal_ne_top

end
end BoseEinstein
