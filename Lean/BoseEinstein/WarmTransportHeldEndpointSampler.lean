import BoseEinstein.WarmTransportAcceptedDrawKernel
import BoseEinstein.WarmTransportHeldTerminalMean

/-! Exact endpoint sampling from the held Gibbs law conditioned on a terminal hit. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

section HitSampler

variable {E X Y I : Type*} [MeasurableSpace E] [MeasurableSpace X] [MeasurableSpace Y]
  (κ : Kernel E X) [IsMarkovKernel κ] (A : I → Set (E × X))

/-- Each label has the exact Gibbs probability of its home and terminal hit,
in the units of the terminal intensity. -/
def warmTransportHitEndpointWeight (d : ℝ) (i : I) (a : E) : ℝ :=
  warmTransportRouteAcceptance κ (A i) a / d

theorem measurable_warmTransportHitEndpointWeight (hA : ∀ i, MeasurableSet (A i))
    (d : ℝ) (i : I) : Measurable (warmTransportHitEndpointWeight κ A d i) :=
  (measurable_warmTransportRouteAcceptance κ (A i) (hA i)).div_const d

theorem warmTransportHitEndpointWeight_nonneg {d : ℝ} (hd : 0 ≤ d) (i : I) (a : E) :
    0 ≤ warmTransportHitEndpointWeight κ A d i a :=
  div_nonneg (warmTransportRouteAcceptance_mem_Icc κ (A i) a).1 hd

/-- Choose a label by its exact Gibbs hit weight, draw the Gibbs coordinates
conditionally on that hit, and apply the corresponding deletion kernel. -/
def warmTransportHitEndpointSampler (hA : ∀ i, MeasurableSet (A i))
    [Fintype I] (J : I → Kernel (E × X) Y) (fallback : Kernel E Y) (d : ℝ) : Kernel E Y :=
  deletionEndpointSampler (fun i ↦ warmTransportAcceptedReadout κ (A i) (J i)) fallback
    (warmTransportHitEndpointWeight κ A d) (measurable_warmTransportHitEndpointWeight κ A hA d)

theorem isMarkovKernel_warmTransportHitEndpointSampler (hA : ∀ i, MeasurableSet (A i))
    [Fintype I] (J : I → Kernel (E × X) Y) (fallback : Kernel E Y)
    [∀ i, IsMarkovKernel (J i)] [IsMarkovKernel fallback] {d : ℝ} (hd : 0 ≤ d) :
    IsMarkovKernel (warmTransportHitEndpointSampler κ A hA J fallback d) := by
  let _ (i : I) : IsMarkovKernel (warmTransportAcceptedReadout κ (A i) (J i)) :=
    isMarkovKernel_warmTransportAcceptedReadout κ (A i) (hA i) (J i)
  exact isMarkovKernel_deletionEndpointSampler _ fallback _ _
    (warmTransportHitEndpointWeight_nonneg κ A hd)

set_option maxHeartbeats 1800000 in
/-- Multiplying a single conditional hit draw by its Gibbs hit probability
recovers the restriction of the original joint Gibbs law. -/
theorem warmTransportHitEndpointReadout_bind (ν : Measure E) [IsFiniteMeasure ν]
    (i : I) (hA : MeasurableSet (A i)) (J : Kernel (E × X) Y) [IsMarkovKernel J]
    {d : ℝ} (hd : 0 < d) :
    warmTransportAcceptedReadout κ (A i) J ∘ₘ
      ν.withDensity (fun a ↦ ENNReal.ofReal (warmTransportHitEndpointWeight κ A d i a)) =
    ENNReal.ofReal d⁻¹ • (J ∘ₘ (ν ⊗ₘ κ).restrict (A i)) := by
  let hit (a : E) := Prod.mk a ⁻¹' A i
  let mass (a : E) := κ a (hit a)
  have hWeight (a : E) :
      ENNReal.ofReal (warmTransportHitEndpointWeight κ A d i a) =
        ENNReal.ofReal d⁻¹ * mass a := by
    change ENNReal.ofReal ((mass a).toReal / d) = _
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hd.le), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  ext S hS
  have hMeas := J.measurable_coe hS
  have hW : Measurable (warmTransportHitEndpointWeight κ A d i) :=
    (measurable_warmTransportRouteAcceptance κ (A i) hA).div_const d
  let _ := isMarkovKernel_warmTransportAcceptedReadout κ (A i) hA J
  rw [Measure.bind_apply hS (Kernel.aemeasurable _), Measure.smul_apply, smul_eq_mul,
    Measure.bind_apply hS J.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hW.ennreal_ofReal
      ((warmTransportAcceptedReadout κ (A i) J).measurable_coe hS),
    ← lintegral_indicator hA, Measure.lintegral_compProd (hMeas.indicator hA),
    ← lintegral_const_mul' _ _ (by simp)]
  apply lintegral_congr
  intro a
  change ENNReal.ofReal (warmTransportHitEndpointWeight κ A d i a) *
    warmTransportAcceptedReadout κ (A i) J a S =
      ENNReal.ofReal d⁻¹ * ∫⁻ x, (A i).indicator (fun z ↦ J z S) (a, x) ∂κ a
  rw [hWeight, warmTransportAcceptedReadout_apply κ (A i) hA J a hS,
    warmTransportAcceptedDrawKernel_apply κ (A i) hA, mul_assoc]
  have hInd : (fun x ↦ (A i).indicator (fun z ↦ J z S) (a, x)) =
      (hit a).indicator (fun x ↦ J (a, x) S) := rfl
  rw [hInd, lintegral_indicator (measurable_prodMk_left hA)]
  change _ * (mass a * ∫⁻ x, J (a, x) S ∂(if mass a = 0 then κ a else (mass a)⁻¹ • (κ a).restrict (hit a))) =
    _ * ∫⁻ x in hit a, J (a, x) S ∂κ a
  by_cases hz : mass a = 0
  · have hZero : (κ a).restrict (hit a) = 0 := Measure.restrict_eq_zero.mpr hz
    rw [hz, zero_mul, hZero, lintegral_zero_measure, mul_zero]
  · rw [ite_eq_right hz, lintegral_smul_measure, smul_eq_mul, ← mul_assoc (mass a),
      ENNReal.mul_inv_cancel hz (measure_ne_top _ _), one_mul]

/-- The intensity-weighted endpoint sampler gives the sum of the exact
label-restricted and deleted laws. -/
theorem warmTransportHitEndpointSampler_bind (ν : Measure E) [IsFiniteMeasure ν]
    (hA : ∀ i, MeasurableSet (A i)) [Fintype I] (J : I → Kernel (E × X) Y) [∀ i, IsMarkovKernel (J i)]
    (fallback : Kernel E Y) {d : ℝ} (hd : 0 < d) :
    warmTransportHitEndpointSampler κ A hA J fallback d ∘ₘ
      ν.withDensity (fun a ↦ ENNReal.ofReal (deletionLabelWeight (warmTransportHitEndpointWeight κ A d) a)) =
    ∑ i, ENNReal.ofReal d⁻¹ • (J i ∘ₘ (ν ⊗ₘ κ).restrict (A i)) := by
  unfold warmTransportHitEndpointSampler
  rw [deletionEndpointSampler_comp_withDensity ν _ _ _ _ (warmTransportHitEndpointWeight_nonneg κ A hd.le)]
  exact Finset.sum_congr rfl fun i _ ↦ warmTransportHitEndpointReadout_bind κ A ν i (hA i) (J i) hd

end HitSampler

namespace OpenArmWholePeriodStitch

set_option quotPrecheck false

variable {b : Box} {k m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (mark : Fin (m + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport mark)
  (hFrozen : Disjoint (deletionOrderedRouteSupport mark) t.frozen)

local notation "X" => Torus b.side
local notation "Held" => s.WarmTransportOrderedHeld t mark hRoot
local notation "Pos" => Fin (m + 1) → X
local notation "labels" => s.warmTransportOrderedHomeLabels t mark hRoot hFrozen

/-- The measured joint hit event for an ordered label. -/
def warmTransportHeldEndpointHit (home U : Set X) (i : Fin (m + 1)) : Set (Held × Pos) :=
  {a | i ∈ labels home a} ×ˢ {u | u i ∈ U}

theorem measurableSet_warmTransportHeldEndpointHit {home U : Set X}
    (hHome : MeasurableSet home) (hU : MeasurableSet U) (i : Fin (m + 1)) :
    MeasurableSet (s.warmTransportHeldEndpointHit t mark hRoot hFrozen home U i) :=
  (s.measurableSet_mem_warmTransportOrderedHomeLabels t mark hRoot hFrozen home hHome i).prod
    (measurable_pi_apply i hU)

/-- The sampler uses precisely the terminal mean on the actual held Gibbs law. -/
theorem deletionLabelWeight_warmTransportHeldEndpointHit (κ : Kernel Held Pos) [IsMarkovKernel κ]
    (home U : Set X) (d : ℝ) (a : Held) :
    deletionLabelWeight
      (warmTransportHitEndpointWeight κ (s.warmTransportHeldEndpointHit t mark hRoot hFrozen home U) d) a =
      (∑ i ∈ labels home a, (κ a).real {u | u i ∈ U}) / d := by
  unfold deletionLabelWeight
  rw [Finset.sum_div, warmTransportOrderedHomeLabels, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  let A := s.warmTransportHeldEndpointHit t mark hRoot hFrozen home U i
  have hSect : Prod.mk a ⁻¹' A = if i ∈ labels home a then {u | u i ∈ U} else ∅ := by
    ext u
    by_cases hi : i ∈ labels home a <;> simp [A, warmTransportHeldEndpointHit, hi]
  change (κ a).real (Prod.mk a ⁻¹' A) / d = _
  rw [hSect]
  by_cases hi : i ∈ labels home a
  · have hh : s.warmTransportOrderedIncomingAnchor t mark hRoot hFrozen a i ∈ home := by
      simpa [warmTransportOrderedHomeLabels] using hi
    simp [hi, hh]
  · have hh : s.warmTransportOrderedIncomingAnchor t mark hRoot hFrozen a i ∉ home := by
      simpa [warmTransportOrderedHomeLabels] using hi
    simp [hi, hh]

end OpenArmWholePeriodStitch
end
end BoseEinstein
