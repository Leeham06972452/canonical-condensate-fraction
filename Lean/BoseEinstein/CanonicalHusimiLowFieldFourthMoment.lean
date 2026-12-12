import BoseEinstein.CanonicalSelectedHusimiFourthMoment
import BoseEinstein.CanonicalSelectedHusimiLowFieldMoment

/-!
# Fourth-moment integrability of the physical low-field sum
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal

noncomputable section

open private extendLowWeights SectorSpectralTrial.husimiLowFieldMeasure_eq_map
  from BoseEinstein.CanonicalSelectedHusimiLowFieldLaw

/-- The actual full low field has a finite fourth moment at every finite
box and cutoff, including when other modes are measured jointly. -/
theorem SectorSpectralTrial.integrable_husimiLowField_norm_four {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (S T : Finset Mode) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 4) (s.husimiLowFieldMeasure S T) := by
  let A : Finset Mode := S ∪ T
  let c := extendLowWeights S T ((Real.sqrt (b.side.val ^ 3))⁻¹ : ℝ)
  let F (z : A → ℂ) := ∑ j : A, c j * z j
  have hF : Continuous F := continuous_finsetSum _ (fun j _ ↦ continuous_const.mul (continuous_apply j))
  rw [SectorSpectralTrial.husimiLowFieldMeasure_eq_map s]
  apply (integrable_map_measure (continuous_norm.pow 4).measurable.aestronglyMeasurable hF.measurable.aemeasurable).mpr
  have hLp : MemLp F 4 (s.selectedHusimiMeasure A) := by
    apply memLp_finsetSum
    intro j _
    have hj : MemLp (fun z : A → ℂ ↦ z j) 4 (s.selectedHusimiMeasure A) := by
      apply (memLp_norm_rpow_iff (p := 4) (q := 4) (measurable_pi_apply j).aestronglyMeasurable
        (by norm_num) (by simp)).mp
      have h := memLp_one_iff_integrable.mpr (s.integrable_selectedHusimi_coordinate_norm_four A j)
      norm_num [Real.rpow_natCast] at *
      rw [ENNReal.div_self (by norm_num) (by simp)]
      exact h
    exact hj.const_mul _
  exact hLp.integrable_norm_pow (by decide : (4 : ℕ) ≠ 0)

end
end BoseEinstein


