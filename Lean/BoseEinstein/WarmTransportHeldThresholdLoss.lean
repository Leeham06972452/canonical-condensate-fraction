import BoseEinstein.WarmTransportAcceptedTerminalVariation

/-! Loss from imposing both physical terminal intensity thresholds. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {E : Type*} [MeasurableSpace E]

/-- Both terminal sites must have enough intensity to use their normalized
label law. The absolute errors pay for failed thresholds and for the
discarded mass of either terminal law. -/
theorem warmTransportTerminalThresholdLoss_le
    (ν : Measure E) [IsFiniteMeasure ν] {a c : E → ℝ}
    (ha : Measurable a) (hc : Measurable c) (haI : Integrable a ν) (hcI : Integrable c ν)
    {e gap errA errC : ℝ} (hgap : 0 < gap) (hgapE : gap < e)
    (hErrA : (∫ y, |a y - e| ∂ν) ≤ errA) (hErrC : (∫ y, |c y - e| ∂ν) ≤ errC) :
    let bad := {y | a y < e - gap ∨ c y < e - gap}
    let loss := (errA + errC) / gap
    MeasurableSet bad ∧ ν.real bad ≤ loss ∧
    (∫ y in bad, a y ∂ν) ≤ e * loss + errA ∧
    (∫ y in bad, c y ∂ν) ≤ e * loss + errC ∧
    (∀ y ∉ bad, e - gap ≤ a y ∧ e - gap ≤ c y ∧ 0 < a y ∧ 0 < c y) := by
  intro bad loss
  have hBad : MeasurableSet bad :=
    (measurableSet_lt ha measurable_const).union (measurableSet_lt hc measurable_const)
  let A (y : E) := |a y - e|
  let C (y : E) := |c y - e|
  have hAI : Integrable A ν := (haI.sub (integrable_const e)).abs
  have hCI : Integrable C ν := (hcI.sub (integrable_const e)).abs
  have hPoint (y : E) (hy : y ∈ bad) : gap ≤ A y + C y := by
    rcases hy with hy | hy
    · have h := neg_le_abs (a y - e)
      linarith only [hy, h, abs_nonneg (c y - e)]
    · have h := neg_le_abs (c y - e)
      linarith only [hy, h, abs_nonneg (a y - e)]
  have hSum := setIntegral_mono_on (integrable_const gap).integrableOn (hAI.add hCI).integrableOn hBad hPoint
  change (∫ y in bad, gap ∂ν) ≤ ∫ y in bad, A y + C y ∂ν at hSum
  rw [setIntegral_const, smul_eq_mul, mul_comm (ν.real bad), integral_add hAI.integrableOn hCI.integrableOn] at hSum
  have hA : (∫ y in bad, A y ∂ν) ≤ errA :=
    (setIntegral_le_integral hAI (Eventually.of_forall fun _ ↦ abs_nonneg _)).trans hErrA
  have hC : (∫ y in bad, C y ∂ν) ≤ errC :=
    (setIntegral_le_integral hCI (Eventually.of_forall fun _ ↦ abs_nonneg _)).trans hErrC
  have hMass : ν.real bad ≤ loss := (le_div_iff₀ hgap).mpr (by linarith only [hA, hC, hSum])
  have hWeighted {f : E → ℝ} (hf : Integrable f ν) {err : ℝ}
      (hErr : (∫ y in bad, |f y - e| ∂ν) ≤ err) : (∫ y in bad, f y ∂ν) ≤ e * loss + err := by
    have hInt : Integrable (fun y ↦ |f y - e|) ν := (hf.sub (integrable_const e)).abs
    have h := setIntegral_mono (s := bad) hf.integrableOn ((integrable_const e).add hInt).integrableOn
      (fun y ↦ by
        change f y ≤ e + |f y - e|
        linarith only [le_abs_self (f y - e)])
    change _ ≤ ∫ y in bad, e + |f y - e| ∂ν at h
    rw [integral_add (integrable_const e) hInt.integrableOn, setIntegral_const, smul_eq_mul, mul_comm (ν.real bad)] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hMass (hgap.le.trans hgapE.le)) hErr)
  refine ⟨hBad, hMass, hWeighted haI hA, hWeighted hcI hC, ?_⟩
  intro y hy
  change ¬ (a y < e - gap ∨ c y < e - gap) at hy
  obtain ⟨hy₁, hy₂⟩ := not_or.mp hy
  have h₁ := le_of_not_gt hy₁
  have h₂ := le_of_not_gt hy₂
  exact ⟨h₁, h₂, (sub_pos.mpr hgapE).trans_le h₁, (sub_pos.mpr hgapE).trans_le h₂⟩

end
end BoseEinstein
