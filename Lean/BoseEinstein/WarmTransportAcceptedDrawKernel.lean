import BoseEinstein.WarmTransportAcceptedMeasure
import BoseEinstein.DeletionTransportKernelMixture

/-! Actual common accepted route draws and their endpoint readout kernels. -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

noncomputable section

variable {E D Y : Type*} [MeasurableSpace E] [MeasurableSpace D] [MeasurableSpace Y]
  (R : Kernel E D) [IsMarkovKernel R] (A : Set (E × D))

private def warmAcceptedDrawMass (y : E) : ℝ≥0∞ := R y (Prod.mk y ⁻¹' A)
private def warmAcceptedDrawDensity (p : E × D) : ℝ≥0∞ :=
  if warmAcceptedDrawMass R A p.1 = 0 then 1
  else A.indicator (fun q ↦ (warmAcceptedDrawMass R A q.1)⁻¹) p

private theorem measurable_warmAcceptedDrawDensity (hA : MeasurableSet A) :
    Measurable (warmAcceptedDrawDensity R A) := by
  have hM : Measurable (warmAcceptedDrawMass R A) := Kernel.measurable_kernel_prodMk_left hA
  exact measurable_const.piecewise (measurableSet_eq_fun (hM.comp measurable_fst) measurable_const)
    ((measurable_inv.comp (hM.comp measurable_fst)).indicator hA)

/-- Draw the actual route conditionally on acceptance, using the original
draw at environments of zero acceptance mass. -/
def warmTransportAcceptedDrawKernel : Kernel E D :=
  R.withDensity (fun y d ↦ warmAcceptedDrawDensity R A (y, d))

theorem warmTransportAcceptedDrawKernel_apply (hA : MeasurableSet A) (y : E) :
    warmTransportAcceptedDrawKernel R A y =
      if R y (Prod.mk y ⁻¹' A) = 0 then R y
      else (R y (Prod.mk y ⁻¹' A))⁻¹ • (R y).restrict (Prod.mk y ⁻¹' A) := by
  let S := Prod.mk y ⁻¹' A
  let mass := R y S
  have hS : MeasurableSet S := measurable_prodMk_left hA
  have hw : Measurable (Function.uncurry (fun y d ↦ warmAcceptedDrawDensity R A (y, d))) :=
    measurable_warmAcceptedDrawDensity R A hA
  rw [warmTransportAcceptedDrawKernel, Kernel.withDensity_apply _ hw]
  change (R y).withDensity (fun d ↦ warmAcceptedDrawDensity R A (y, d)) =
    if mass = 0 then R y else mass⁻¹ • (R y).restrict S
  by_cases hM : mass = 0
  · rw [ite_eq_left hM, show (fun d ↦ warmAcceptedDrawDensity R A (y, d)) = 1 from
      funext fun d ↦ ite_eq_left hM, withDensity_one]
  · rw [ite_eq_right hM, show (fun d ↦ warmAcceptedDrawDensity R A (y, d)) = S.indicator (fun _ ↦ mass⁻¹) from
      funext fun d ↦ ite_eq_right hM]
    rw [withDensity_indicator hS, withDensity_const]

theorem isMarkovKernel_warmTransportAcceptedDrawKernel (hA : MeasurableSet A) :
    IsMarkovKernel (warmTransportAcceptedDrawKernel R A) := by
  refine ⟨fun y ↦ ⟨?_⟩⟩
  rw [warmTransportAcceptedDrawKernel_apply R A hA]
  split_ifs with h
  · exact measure_univ
  · rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel h (measure_ne_top _ _)]

/-- The measured accepted event is the accepted environment followed
by the actual conditional route draw. -/
theorem warmTransportAcceptedDrawKernel_joint (ν : Measure E) [IsFiniteMeasure ν]
    (hA : MeasurableSet A) (e δ : ℝ) {a c : E → ℝ} (ha : Measurable a) (hc : Measurable c) :
    let w := fun y ↦ ENNReal.ofReal (commonDeletionWeight e δ (a y) (c y))
    let acc := deletionCommonAcceptedEnvironment ν e δ a c (warmTransportRouteAcceptance R A)
    acc ⊗ₘ warmTransportAcceptedDrawKernel R A = (((ν.withDensity w) ⊗ₘ R).restrict A) := by
  intro w acc
  let _ := isMarkovKernel_warmTransportAcceptedDrawKernel R A hA
  have hw : Measurable w := (measurable_commonDeletionWeight ha hc).ennreal_ofReal
  have hAccept := measurable_warmTransportRouteAcceptance R A hA
  have hD : (fun y ↦ ENNReal.ofReal (commonDeletionWeight e δ (a y) (c y) *
      warmTransportRouteAcceptance R A y)) = fun y ↦ w y * warmAcceptedDrawMass R A y := by
    funext y
    rw [ENNReal.ofReal_mul' (warmTransportRouteAcceptance_mem_Icc R A y).1]
    exact congrArg (w y * ·) (ENNReal.ofReal_toReal (measure_ne_top _ _))
  have hMeas : Measurable (fun y ↦ ENNReal.ofReal (commonDeletionWeight e δ (a y) (c y) *
      warmTransportRouteAcceptance R A y)) :=
    ((measurable_commonDeletionWeight ha hc).mul hAccept).ennreal_ofReal
  ext S hS
  change (ν.withDensity _ ⊗ₘ warmTransportAcceptedDrawKernel R A) S =
    (((ν.withDensity w) ⊗ₘ R).restrict A) S
  rw [Measure.compProd_apply hS, lintegral_withDensity_eq_lintegral_mul _ hMeas
    (Kernel.measurable_kernel_prodMk_left hS), hD,
    Measure.restrict_apply hS, Measure.compProd_apply (hS.inter hA),
    lintegral_withDensity_eq_lintegral_mul _ hw (Kernel.measurable_kernel_prodMk_left (hS.inter hA))]
  apply lintegral_congr
  intro y
  let mass := R y (Prod.mk y ⁻¹' A)
  change w y * mass * warmTransportAcceptedDrawKernel R A y (Prod.mk y ⁻¹' S) =
    w y * R y (Prod.mk y ⁻¹' (S ∩ A))
  rw [warmTransportAcceptedDrawKernel_apply R A hA]
  by_cases h₀ : mass = 0
  · rw [ite_eq_left h₀, h₀, mul_zero, zero_mul]
    have hZero : R y (Prod.mk y ⁻¹' (S ∩ A)) = 0 := by
      apply le_antisymm _ bot_le
      exact (measure_mono (preimage_mono inter_subset_right)).trans_eq h₀
    rw [hZero, mul_zero]
  · rw [ite_eq_right h₀, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (measurable_prodMk_left hS),
      ← preimage_inter, mul_assoc, ← mul_assoc mass, ENNReal.mul_inv_cancel
        h₀ (measure_ne_top _ _), one_mul]

/-- Sample an accepted route and apply its endpoint readout at the
original recorded environment. -/
def warmTransportAcceptedReadout (J : Kernel (E × D) Y) : Kernel E Y :=
  J ∘ₖ (Kernel.id ×ₖ warmTransportAcceptedDrawKernel R A)

theorem isMarkovKernel_warmTransportAcceptedReadout (hA : MeasurableSet A)
    (J : Kernel (E × D) Y) [IsMarkovKernel J] :
    IsMarkovKernel (warmTransportAcceptedReadout R A J) := by
  let _ := isMarkovKernel_warmTransportAcceptedDrawKernel R A hA
  unfold warmTransportAcceptedReadout
  infer_instance

theorem warmTransportAcceptedReadout_apply (hA : MeasurableSet A)
    (J : Kernel (E × D) Y) [IsSFiniteKernel J] (y : E) {S : Set Y} (hS : MeasurableSet S) :
    warmTransportAcceptedReadout R A J y S =
      ∫⁻ d, J (y, d) S ∂warmTransportAcceptedDrawKernel R A y := by
  let _ := isMarkovKernel_warmTransportAcceptedDrawKernel R A hA
  rw [warmTransportAcceptedReadout, Kernel.comp_apply' _ _ _ hS,
    Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    lintegral_map (J.measurable_coe hS) measurable_prodMk_left]

/-- The conditional readout has the same law as applying the readout
to the entire joint accepted draw. -/
theorem warmTransportAcceptedReadout_comp (ν : Measure E) [IsFiniteMeasure ν]
    (hA : MeasurableSet A) (J : Kernel (E × D) Y) [IsSFiniteKernel J]
    (e δ : ℝ) {a c : E → ℝ} (ha : Measurable a) (hc : Measurable c) :
    let w := fun y ↦ ENNReal.ofReal (commonDeletionWeight e δ (a y) (c y))
    warmTransportAcceptedReadout R A J ∘ₘ
        deletionCommonAcceptedEnvironment ν e δ a c (warmTransportRouteAcceptance R A) =
      J ∘ₘ (((ν.withDensity w) ⊗ₘ R).restrict A) := by
  intro w
  let _ := isMarkovKernel_warmTransportAcceptedDrawKernel R A hA
  let _ : SFinite (deletionCommonAcceptedEnvironment ν e δ a c (warmTransportRouteAcceptance R A)) :=
    inferInstanceAs (SFinite (ν.withDensity _))
  rw [← warmTransportAcceptedDrawKernel_joint R A ν hA e δ ha hc]
  ext S hS
  rw [Measure.bind_apply hS (Kernel.aemeasurable _),
    Measure.bind_apply hS J.aemeasurable,
    Measure.lintegral_compProd (J.measurable_coe hS)]
  exact lintegral_congr fun y ↦ warmTransportAcceptedReadout_apply R A hA J y hS

end
end BoseEinstein
