import BoseEinstein.WarmTransportIntensityKernel
import BoseEinstein.WarmTransportHeldEndpointSampler

/-! # Changing the units of the terminal intensity -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

variable {E X Y I : Type*} [MeasurableSpace E] [MeasurableSpace X] [MeasurableSpace Y] [Fintype I]

/-- Dividing every label weight by the same nonzero denominator leaves its
normalized sampler unchanged, including its fallback at zero total weight. -/
theorem deletionEndpointSampler_div_const (K : I → Kernel E Y) (fallback : Kernel E Y)
    (w : I → E → ℝ) (hw : ∀ i, Measurable (w i)) {d : ℝ} (hd : d ≠ 0) :
    deletionEndpointSampler K fallback (fun i x ↦ w i x / d) (fun i ↦ (hw i).div_const d) =
      deletionEndpointSampler K fallback w hw := by
  ext x U hU
  have hSum : deletionLabelWeight (fun i x ↦ w i x / d) x = deletionLabelWeight w x / d := by
    unfold deletionLabelWeight
    rw [Finset.sum_div]
  unfold deletionEndpointSampler
  change (if deletionLabelWeight (fun i x ↦ w i x / d) x = 0 then fallback x else
      ∑ i, ENNReal.ofReal ((w i x / d) / deletionLabelWeight (fun i x ↦ w i x / d) x) • K i x) U =
    (if deletionLabelWeight w x = 0 then fallback x else
      ∑ i, ENNReal.ofReal (w i x / deletionLabelWeight w x) • K i x) U
  rw [hSum]
  simp only [div_eq_zero_iff, hd, or_false]
  by_cases h : deletionLabelWeight w x = 0
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have he : (w i x / d) / (deletionLabelWeight w x / d) = w i x / deletionLabelWeight w x := by
      field_simp
    rw [he]

theorem warmTransportHitEndpointSampler_eq_one (κ : Kernel E X) [IsMarkovKernel κ]
    (A : I → Set (E × X)) (hA : ∀ i, MeasurableSet (A i))
    (J : I → Kernel (E × X) Y) (fallback : Kernel E Y) {d : ℝ} (hd : d ≠ 0) :
    warmTransportHitEndpointSampler κ A hA J fallback d =
      warmTransportHitEndpointSampler κ A hA J fallback 1 := by
  unfold warmTransportHitEndpointSampler
  have h := deletionEndpointSampler_div_const
    (fun i ↦ warmTransportAcceptedReadout κ (A i) (J i)) fallback
    (fun i ↦ warmTransportRouteAcceptance κ (A i))
    (fun i ↦ measurable_warmTransportRouteAcceptance κ (A i) (hA i)) hd
  exact h.trans (by
    have he : warmTransportHitEndpointWeight κ A 1 = fun i ↦ warmTransportRouteAcceptance κ (A i) := by
      funext i x
      simp [warmTransportHitEndpointWeight]
    simp only [he])

theorem warmTransportIntensityKernel_div_comp (ν : Measure E)
    (K : Kernel E Y) {a : E → ℝ} (ha : Measurable a) {d : ℝ} (hd : 0 < d) :
    warmTransportIntensityKernel K (ha.div_const d) ∘ₘ ν =
      ENNReal.ofReal d⁻¹ • (K ∘ₘ ν.withDensity (fun x ↦ ENNReal.ofReal (a x))) := by
  rw [warmTransportIntensityKernel_comp, ← Measure.comp_smul, ← withDensity_smul _ ha.ennreal_ofReal]
  congr 1
  apply congrArg ν.withDensity
  funext x
  change ENNReal.ofReal (a x / d) = ENNReal.ofReal d⁻¹ * ENNReal.ofReal (a x)
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hd.le)]

end
end BoseEinstein
