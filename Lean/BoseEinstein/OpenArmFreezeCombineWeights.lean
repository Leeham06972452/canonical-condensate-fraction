import BoseEinstein.OpenArmFreezeAssembledLaw

/-! # Combining independent interaction factors on a freezing branch -/
namespace BoseEinstein.OpenArmFreezeContext.FreezeSliceWeights

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {I A X P V Ω : Type*} [Fintype I] [DecidableEq I] [DecidableEq P] [DecidableEq V]
  [MeasurableSpace A] [MeasurableSpace Ω]
  {C : Ω → OpenArmFreezeContext I A X P V} {S F : Finset I} {ends : Ω → I → Fin 2 → X}
  {fill : A} {W₁ W₂ : (Ω × ((I × Fin 2) → A)) → ℝ≥0∞}

/-- Two physical half-periods may contribute separately to each of the
record, individual and pair weights while using the same freezing event. -/
def mul (a : FreezeSliceWeights C S F ends fill W₁) (b : FreezeSliceWeights C S F ends fill W₂) :
    FreezeSliceWeights C S F ends fill (W₁ * W₂) where
  record := a.record * b.record
  arm j := a.arm j * b.arm j
  pairWeight := a.pairWeight * b.pairWeight
  record_measurable := a.record_measurable.mul b.record_measurable
  arm_measurable j := (a.arm_measurable j).mul (b.arm_measurable j)
  arm_le_one j q := mul_le_one' (a.arm_le_one j q) (b.arm_le_one j q)
  pair_measurable := a.pair_measurable.mul b.pair_measurable
  valid_measurable := a.valid_measurable
  allowed_measurable := a.allowed_measurable
  factorization p hp := by
    change W₁ p * W₂ p = _
    rw [a.factorization p hp, b.factorization p hp]
    simp only [Pi.mul_apply, Finset.prod_mul_distrib]
    ac_rfl

/-- The exterior action is measurable in the original parameter and can
be included exactly in the frozen-record factor. -/
def withExterior (a : FreezeSliceWeights C S F ends fill W₁) (D : Ω → ℝ≥0∞) (hD : Measurable D) :
    FreezeSliceWeights C S F ends fill (fun p ↦ D p.1 * W₁ p) where
  record z := D z.1 * a.record z
  arm := a.arm
  pairWeight := a.pairWeight
  record_measurable := (hD.comp measurable_fst).mul a.record_measurable
  arm_measurable := a.arm_measurable
  arm_le_one := a.arm_le_one
  pair_measurable := a.pair_measurable
  valid_measurable := a.valid_measurable
  allowed_measurable := a.allowed_measurable
  factorization p hp := by
    rw [a.factorization p hp]
    change D p.1 * (_ * (_ * _)) = _ * ((D p.1 * _) * _)
    ac_rfl

end
end BoseEinstein.OpenArmFreezeContext.FreezeSliceWeights
