import BoseEinstein.LoopSplit
import OAI.Analysis.HardSphere.Bridges.NormalizedPrefix

/-!
# Splitting a scalar pinned bridge at an interior time

The two centered pieces have independent normalized bridge laws.
The cut position is Gaussian with the bridge variance and independent
of both pieces.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal NNReal

noncomputable section

/-- Remove the linear interpolation from zero to the end of the path. -/
def centerAtEndpoint (w : C(Time, ℝ)) : C(Time, ℝ) := w - w 1 • linearPath

@[simp] theorem centerAtEndpoint_apply (w : C(Time, ℝ)) (s : Time) :
    centerAtEndpoint w s = w s - (s : ℝ) * w 1 := by
  simp only [centerAtEndpoint, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    smul_eq_mul, linearPath, ContinuousMap.coe_mk, mul_comm (w 1)]

theorem measurable_centerAtEndpoint : Measurable centerAtEndpoint := by
  unfold centerAtEndpoint
  fun_prop

private def wienerEndpointAndBridge (w : C(Time, ℝ)) := (w 1, centerAtEndpoint w)

private theorem wienerEndpointAndBridge_preserving :
    MeasurePreserving wienerEndpointAndBridge wiener ((gaussianReal 0 1).prod bridgeLaw) := by
  let μ := (gaussianReal 0 1).prod bridgeLaw
  let J (p : ℝ × C(Time, ℝ)) := p.1 • linearPath + p.2
  have hJ : Measurable J := by unfold J; fun_prop
  have hF : Measurable wienerEndpointAndBridge :=
    (continuous_eval_const (1 : Time)).measurable.prodMk measurable_centerAtEndpoint
  refine ⟨hF, ?_⟩
  have hμ : wiener = μ.map J := wiener_disintegration
  rw [hμ, Measure.map_map hF hJ]
  have hS : MeasurePreserving Prod.snd μ bridgeLaw := measurePreserving_snd
  have hOne : ∀ᵐ w : C(Time, ℝ) ∂bridgeLaw, w (1 : Time) = 0 :=
    bridge_endpoints.mono (fun _ h ↦ h.2)
  have hEnd : ∀ᵐ p ∂μ, p.2 (1 : Time) = 0 := hS.quasiMeasurePreserving.ae hOne
  have hId : wienerEndpointAndBridge ∘ J =ᵐ[μ] id := by
    filter_upwards [hEnd] with p hp
    have h₁ : J p 1 = p.1 := by
      simp [J, hp, linearPath]
    apply Prod.ext h₁
    change centerAtEndpoint (J p) = p.2
    rw [centerAtEndpoint, h₁]
    exact add_sub_cancel_left (p.1 • linearPath) p.2
  rw [Measure.map_congr hId, Measure.map_id]

theorem centerAtEndpoint_preserving :
    MeasurePreserving centerAtEndpoint wiener bridgeLaw := by
  have hS : MeasurePreserving Prod.snd ((gaussianReal 0 1).prod bridgeLaw) bridgeLaw :=
    measurePreserving_snd
  exact hS.comp wienerEndpointAndBridge_preserving

/-- The cut position and the two centered and normalized parts of a pinned path. -/
def splitPinnedBridge (u : Time) (w : C(Time, ℝ)) : ℝ × (C(Time, ℝ) × C(Time, ℝ)) :=
  (w u, (centerAtEndpoint (normalizedPrefix u w), centerAtEndpoint (normalizedSuffix u w)))

theorem measurable_splitPinnedBridge (u : Time) : Measurable (splitPinnedBridge u) :=
  (continuous_eval_const u).measurable.prodMk
    ((measurable_centerAtEndpoint.comp (normalizedPrefix u).continuous.measurable).prodMk
      (measurable_centerAtEndpoint.comp (normalizedSuffix u).continuous.measurable))

private def bridgeCutFromEndpoints (u : Time) (p : ℝ × ℝ) : ℝ :=
  ((1 - (u : ℝ)) * Real.sqrt (u : ℝ)) * p.1 + (-(u : ℝ) * Real.sqrt (1 - (u : ℝ))) * p.2

private theorem bridgeCutFromEndpoints_preserving (u : Time) :
    MeasurePreserving (bridgeCutFromEndpoints u) ((gaussianReal 0 1).prod (gaussianReal 0 1))
      (gaussianReal 0 (((u : ℝ) * (1 - (u : ℝ))).toNNReal)) := by
  let μ := gaussianReal 0 1
  let a := (1 - (u : ℝ)) * Real.sqrt (u : ℝ)
  let b := -(u : ℝ) * Real.sqrt (1 - (u : ℝ))
  have hF : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
  have hS : MeasurePreserving Prod.snd (μ.prod μ) μ := measurePreserving_snd
  have h₁ : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 1) (μ.prod μ) :=
    ⟨hF.measurable.aemeasurable, hF.map_eq⟩
  have h₂ : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 1) (μ.prod μ) :=
    ⟨hS.measurable.aemeasurable, hS.map_eq⟩
  have hA : Measurable (fun x : ℝ ↦ a * x) := measurable_id.const_mul a
  have hB : Measurable (fun x : ℝ ↦ b * x) := measurable_id.const_mul b
  have hI : IndepFun (fun p : ℝ × ℝ ↦ a * p.1) (fun p : ℝ × ℝ ↦ b * p.2) (μ.prod μ) :=
    indepFun_prod hA hB
  refine ⟨(hA.comp measurable_fst).add (hB.comp measurable_snd), ?_⟩
  have h := gaussianReal_add_gaussianReal_of_indepFun hI (gaussianReal_const_mul h₁ a)
    (gaussianReal_const_mul h₂ b)
  have hv : NNReal.mk (a ^ 2) (sq_nonneg _) + NNReal.mk (b ^ 2) (sq_nonneg _) =
      ((u : ℝ) * (1 - (u : ℝ))).toNNReal := by
    apply Subtype.ext
    change a ^ 2 + b ^ 2 = (((u : ℝ) * (1 - (u : ℝ))).toNNReal : ℝ)
    have hu : 0 ≤ (u : ℝ) := u.property.1
    have hu' : 0 ≤ 1 - (u : ℝ) := sub_nonneg.mpr u.property.2
    rw [Real.coe_toNNReal _ (mul_nonneg hu hu')]
    dsimp only [a, b]
    rw [mul_pow, mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hu']
    ring
  change (μ.prod μ).map (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) = _ at h
  change (μ.prod μ).map (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) = _
  simpa only [mul_zero, add_zero, mul_one, hv] using h

private theorem splitPinnedBridge_center (u : Time) (hu : 0 < (u : ℝ)) (hu' : (u : ℝ) < 1)
    (w : C(Time, ℝ)) :
    splitPinnedBridge u (centerAtEndpoint w) =
      (bridgeCutFromEndpoints u (normalizedPrefix u w 1, normalizedSuffix u w 1),
        (centerAtEndpoint (normalizedPrefix u w), centerAtEndpoint (normalizedSuffix u w))) := by
  have hPre (s : Time) : (prefixTime u s : ℝ) = (u : ℝ) * (s : ℝ) := rfl
  have hPost (s : Time) : (suffixTime u s : ℝ) = (u : ℝ) + (1 - (u : ℝ)) * (s : ℝ) := rfl
  apply Prod.ext
  · simp only [splitPinnedBridge, bridgeCutFromEndpoints, normalizedPrefix, normalizedSuffix,
      smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
      prefixMap_apply, suffixMap_apply, prefixTime_one, suffixTime_one, centerAtEndpoint_apply]
    field_simp [(Real.sqrt_pos.mpr hu).ne', (Real.sqrt_pos.mpr (sub_pos.mpr hu')).ne']; ring
  · apply Prod.ext
    · ext s
      simp only [splitPinnedBridge, centerAtEndpoint_apply, normalizedPrefix, smul_apply,
        ContinuousMap.smul_apply, smul_eq_mul, prefixMap_apply, prefixTime_one, hPre]
      ring
    · ext s
      simp only [splitPinnedBridge, centerAtEndpoint_apply, normalizedSuffix, smul_apply,
        ContinuousMap.smul_apply, smul_eq_mul, suffixMap_apply, suffixTime_one, hPost,
        show ((1 : Time) : ℝ) = 1 from rfl]
      ring

/-- The two centered bridge pieces and the interior position have independent laws. -/
theorem splitPinnedBridge_preserving (u : Time) (hu : 0 < (u : ℝ)) (hu' : (u : ℝ) < 1) :
    MeasurePreserving (splitPinnedBridge u) bridgeLaw
      ((gaussianReal 0 (((u : ℝ) * (1 - (u : ℝ))).toNNReal)).prod (bridgeLaw.prod bridgeLaw)) := by
  let μ := gaussianReal 0 1
  let ν := bridgeLaw
  let E (p : C(Time, ℝ) × C(Time, ℝ)) := interleaveProducts
    (wienerEndpointAndBridge p.1, wienerEndpointAndBridge p.2)
  have hE : MeasurePreserving E (wiener.prod wiener) ((μ.prod μ).prod (ν.prod ν)) :=
    (measurePreserving_interleaveProducts μ ν μ ν).comp
      (wienerEndpointAndBridge_preserving.prod wienerEndpointAndBridge_preserving)
  let G (p : C(Time, ℝ) × C(Time, ℝ)) :=
    (bridgeCutFromEndpoints u (E p).1, (E p).2)
  have hG : MeasurePreserving G (wiener.prod wiener)
      ((gaussianReal 0 (((u : ℝ) * (1 - (u : ℝ))).toNNReal)).prod (ν.prod ν)) :=
    ((bridgeCutFromEndpoints_preserving u).prod (MeasurePreserving.id (ν.prod ν))).comp hE
  refine ⟨measurable_splitPinnedBridge u, ?_⟩
  let R (w : C(Time, ℝ)) := (normalizedPrefix u w, normalizedSuffix u w)
  have hR : MeasurePreserving R wiener (wiener.prod wiener) := normalized_split_preserving u hu hu'
  have hEq : splitPinnedBridge u ∘ centerAtEndpoint = G ∘ R :=
    funext (splitPinnedBridge_center u hu hu')
  conv_lhs => rw [← centerAtEndpoint_preserving.map_eq]
  rw [Measure.map_map (measurable_splitPinnedBridge u) measurable_centerAtEndpoint,
    hEq, ← Measure.map_map hG.measurable hR.measurable, hR.map_eq, hG.map_eq]

end
end BoseEinstein
