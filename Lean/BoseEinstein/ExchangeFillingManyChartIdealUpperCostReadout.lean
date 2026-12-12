import BoseEinstein.ExchangeFillingManyChartIdealHardSpherePureBudget
import BoseEinstein.ExchangeFillingManyChartUpperIdealScreen

/-! Exact rescaling of the paid upper Gibbs cost and its quantitative positive charge. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory
open scoped Classical ENNReal BigOperators

noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {b : Box} {M : SideLength} {v : Interaction} (F : ExchangeFillingNativeChartFamily C b.side M)
variable (s : SectorSpectralTrial b v)

local notation "I" => ManyChartIdealInputLabel s C

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The added real energy in the exact Gibbs balance is the rescaled
positive charge already bounded by the spatial screen and angular estimates. -/
theorem ofReal_tsum_manyChartIdealUpperPureCost_eq {K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalUpper K) (hrL : 6 * r < b.side.val) (hrM : 6 * r < M.val) (hSmall : 3 * r ≤ K / 16)
    (w : BoundedRepulsion) (hb : 0 < b.particles) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    let P := manyChartIdealInputWeight (C := C) s M β u
    let cost := manyChartIdealUpperPureCost F K r s w hb
    Summable (fun j : I ↦ P j * cost j) ∧
    ENNReal.ofReal (∑' j : I, P j * cost j) =
      ENNReal.ofReal rescaledKineticCoefficient * ∑' j : I, ENNReal.ofReal (P j) * manyChartIdealUpperKineticCharge s F K r w hb j := by
  intro P cost
  let N (j : I) := manyChartIdealInputLastLabel (b := b) j.2 + 1
  have hCost₀ (j : I) : 0 ≤ cost j := mul_nonneg rescaledKineticCoefficient_pos.le
    (Finset.sum_nonneg (fun _ _ ↦ integral_nonneg (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))))
  have hP₀ : ∀ j, 0 ≤ P j := manyChartIdealInputWeight_nonneg s M β u
  obtain ⟨D, _, hBudget⟩ := F.exists_sum_integral_upperKineticWeight_le_countSquared hK hF hr hrL hrM hSmall
  have hBound (j : I) : cost j ≤ rescaledKineticCoefficient * D * (N j : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_left (hBudget _ (manyChartIdealInputLabels hb j.2) (manyChartIdealInputJet s M w j)
      (manyChartIdealInputJet_isBosonic s M w j) (norm_manyChartIdealInputJet_wave s M w j)) rescaledKineticCoefficient_pos.le).trans_eq
      (mul_assoc _ _ _).symm
  have hN₂ : Summable (fun j ↦ P j * (N j : ℝ) ^ 2) :=
    (summable_manyChartIdealInput_totalNumber_sq (C := C) s M hβ hu).congr (fun j ↦ by
      rw [show N j = _ from manyChartIdealInputLastLabel_add_one hb j.2])
  have hCost : Summable (fun j ↦ P j * cost j) :=
    (hN₂.mul_left (rescaledKineticCoefficient * D)).of_nonneg_of_le (fun j ↦ mul_nonneg (hP₀ j) (hCost₀ j))
      (fun j ↦ (mul_le_mul_of_nonneg_left (hBound j) (hP₀ j)).trans_eq (by ring))
  refine ⟨hCost, ?_⟩
  rw [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (hP₀ j) (hCost₀ j)) hCost, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro j
  have h := manyChartIdealUpperKineticCharge_eq_ofReal s F hK hF hr hrL hrM w hb j
  rw [h, ENNReal.ofReal_mul (hP₀ j)]
  unfold cost manyChartIdealUpperPureCost
  rw [ENNReal.ofReal_mul rescaledKineticCoefficient_pos.le]
  ac_rfl

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
