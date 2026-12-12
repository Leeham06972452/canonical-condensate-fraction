import BoseEinstein.WarmTransportAcceptedReadoutTV
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub

/-! Total variation of the original deletion laws from the accepted projection. -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

variable {E Y : Type*} [MeasurableSpace E] [MeasurableSpace Y]

private theorem totalVariation_sub_of_measure_le {P Q : Measure Y} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : Q ≤ P) :
    (P.toSignedMeasure - Q.toSignedMeasure).totalVariation univ = ENNReal.ofReal (P.real univ - Q.real univ) := by
  have hZero : Q - P = 0 := Measure.sub_eq_zero_of_le h
  rw [SignedMeasure.totalVariation, Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart, Measure.jordanDecompositionOfToSignedMeasureSub_negPart,
    hZero, add_zero, Measure.sub_apply MeasurableSet.univ h]
  simp only [Measure.real_def]
  rw [ENNReal.ofReal_sub _ (ENNReal.toReal_nonneg (a := Q univ)), ENNReal.ofReal_toReal (measure_ne_top P univ),
    ENNReal.ofReal_toReal (measure_ne_top Q univ)]

private theorem deletionIntensity_projected_real_univ (ν : Measure E)
    (K : Kernel E Y) [IsMarkovKernel K] {a : E → ℝ}
    (ha : Integrable a ν) (h₀ : ∀ᵐ y ∂ν, 0 ≤ a y) :
    (K ∘ₘ ν.withDensity (fun y ↦ ENNReal.ofReal (a y))).real univ = ∫ y, a y ∂ν := by
  rw [Measure.real_def, Measure.bind_apply MeasurableSet.univ K.aemeasurable]
  simp only [measure_univ, lintegral_one, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal ha h₀, ENNReal.toReal_ofReal (integral_nonneg_of_ae h₀)]

private theorem integral_intensity_le_target_add_error (ν : Measure E) [IsProbabilityMeasure ν] {a : E → ℝ}
    (ha : Integrable a ν) {e error : ℝ} (hError : (∫ y, |a y - e| ∂ν) ≤ error) :
    (∫ y, a y ∂ν) ≤ e + error := by
  have h := integral_mono (ha.sub (integrable_const e)) (ha.sub (integrable_const e)).abs
    (fun y ↦ le_abs_self (a y - e))
  change (∫ y, a y - e ∂ν) ≤ ∫ y, |a y - e| ∂ν at h
  rw [integral_sub ha (integrable_const e), integral_const, probReal_univ, one_smul] at h
  linarith only [h,hError]

set_option maxHeartbeats 1500000 in
/-- The accepted comparison controls variation of the original deletion
laws after charging the two readout errors and the discarded mass. -/
theorem warmTransportTerminalVariation_le_of_acceptedLaws
    (P Q : Measure Y) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (K₁ K₂ : Kernel E Y) [IsMarkovKernel K₁] [IsMarkovKernel K₂]
    {a c accept : E → ℝ} (ha : Measurable a) (hc : Measurable c) (hAccept : Measurable accept)
    (haI : Integrable a ν) (hcI : Integrable c ν)
    (ha₀ : ∀ᵐ y ∂ν, 0 ≤ a y) (hc₀ : ∀ᵐ y ∂ν, 0 ≤ c y)
    (hProb : ∀ᵐ y ∂ν, accept y ∈ Icc (0 : ℝ) 1)
    {e δ errA errC reject εF εG εT : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e)
    (hεF : 0 ≤ εF) (hεG : 0 ≤ εG) (hεT : 0 ≤ εT)
    (hErrA : (∫ y, |a y - e| ∂ν) ≤ errA) (hErrC : (∫ y, |c y - e| ∂ν) ≤ errC)
    (hReject : (∫ y, 1 - accept y ∂ν) ≤ reject) :
    let ν₁ := ν.withDensity (fun y ↦ ENNReal.ofReal (a y))
    let ν₂ := ν.withDensity (fun y ↦ ENNReal.ofReal (c y))
    let _ : IsFiniteMeasure ν₁ := isFiniteMeasure_deletionIntensity ν haI ha₀
    let _ : IsFiniteMeasure ν₂ := isFiniteMeasure_deletionIntensity ν hcI hc₀
    let acc := deletionCommonAcceptedEnvironment ν e δ a c accept
    let _ : IsFiniteMeasure acc := isFiniteMeasure_deletionCommonAcceptedEnvironment ν hδ₀ hδ ha₀ hc₀ hProb
    ((K₁ ∘ₘ acc).toSignedMeasure - (K₂ ∘ₘ acc).toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal εT →
    (P.toSignedMeasure - (K₁ ∘ₘ ν₁).toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal εF →
    (Q.toSignedMeasure - (K₂ ∘ₘ ν₂).toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal εG →
    (P.toSignedMeasure - Q.toSignedMeasure).totalVariation univ ≤
      ENNReal.ofReal (εF + εG + εT + 5 * (errA + errC) + 2 * e * reject) := by
  intro ν₁ ν₂ hν₁ hν₂ acc hAcc hTV hF hG
  let P' := K₁ ∘ₘ ν₁
  let Q' := K₂ ∘ₘ ν₂
  let A := K₁ ∘ₘ acc
  let B := K₂ ∘ₘ acc
  obtain ⟨hSubA,hSubB,hEq,hMass⟩ :=
    deletionCommonAcceptedLaw_mass ν K₁ K₂ hδ₀ hδ ha hc haI hcI hAccept ha₀ hc₀ hProb hErrA hErrC hReject
  have hMassA : e - 2 * (errA + errC) - e * reject ≤ A.real univ := hMass
  have hMassB : e - 2 * (errA + errC) - e * reject ≤ B.real univ :=
    hMassA.trans_eq (congrArg ENNReal.toReal hEq)
  have hP' : P'.real univ ≤ e + errA :=
    (deletionIntensity_projected_real_univ ν K₁ haI ha₀).trans_le
      (integral_intensity_le_target_add_error ν haI hErrA)
  have hQ' : Q'.real univ ≤ e + errC :=
    (deletionIntensity_projected_real_univ ν K₂ hcI hc₀).trans_le
      (integral_intensity_le_target_add_error ν hcI hErrC)
  let loss₁ := errA + 2 * (errA + errC) + e * reject
  let loss₂ := errC + 2 * (errA + errC) + e * reject
  have hLoss₁ : P'.real univ - A.real univ ≤ loss₁ := by
    dsimp only [loss₁]
    linarith only [hP',hMassA]
  have hLoss₂ : Q'.real univ - B.real univ ≤ loss₂ := by
    dsimp only [loss₂]
    linarith only [hQ',hMassB]
  have hLoss₁₀ : 0 ≤ loss₁ := (sub_nonneg.mpr
    (ENNReal.toReal_mono (measure_ne_top P' univ) (hSubA univ))).trans hLoss₁
  have hLoss₂₀ : 0 ≤ loss₂ := (sub_nonneg.mpr
    (ENNReal.toReal_mono (measure_ne_top Q' univ) (hSubB univ))).trans hLoss₂
  have hTV₁ : (P'.toSignedMeasure - A.toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal loss₁ :=
    (totalVariation_sub_of_measure_le hSubA).trans_le (ENNReal.ofReal_le_ofReal hLoss₁)
  have hTV₂ : (B.toSignedMeasure - Q'.toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal loss₂ := by
    rw [← neg_sub, SignedMeasure.totalVariation_neg, totalVariation_sub_of_measure_le hSubB]
    exact ENNReal.ofReal_le_ofReal hLoss₂
  have hTVG : (Q'.toSignedMeasure - Q.toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal εG := by
    rw [← neg_sub, SignedMeasure.totalVariation_neg]
    exact hG
  have hMid := deletionTransport_totalVariation_le P'.toSignedMeasure Q'.toSignedMeasure
    A.toSignedMeasure B.toSignedMeasure hTV₁ hTV₂ hTV
  calc
    _ ≤ _ := deletionTransport_totalVariation_le P.toSignedMeasure Q.toSignedMeasure
      P'.toSignedMeasure Q'.toSignedMeasure hF hTVG hMid
    _ = _ := by
      rw [← ENNReal.ofReal_add hLoss₁₀ hεT,
        ← ENNReal.ofReal_add (add_nonneg hLoss₁₀ hεT) hLoss₂₀,
        ← ENNReal.ofReal_add hεF (by positivity), ← ENNReal.ofReal_add (by positivity) hεG]
      congr 1
      dsimp only [loss₁,loss₂]
      ring

end
end BoseEinstein
