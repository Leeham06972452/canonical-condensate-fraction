import BoseEinstein.SparseProbeBridgeSingleBinRegression
import BoseEinstein.SparseProbeSameArmBinMoment

/-! Exact interior path factorization in a normalized pinned bridge bin. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OAI.HardSphere.Wiener

noncomputable section

open private sparseProbeBridgeBinPath_eq_incrementMap from BoseEinstein.SparseProbeSameArmBinMoment

/-- The internal path after subtracting the line through the two bin pins. -/
def sparseProbeBridgeBinShape (s t : Time) (hst : s ≤ t) (ω : Noise) : C(Time, ℝ) :=
  centerMap (sparseProbeBridgeBinPath s t hst ω)

theorem measurable_sparseProbeBridgeBinShape (s t : Time) (hst : s ≤ t) :
    Measurable (sparseProbeBridgeBinShape s t hst) :=
  centerMap.continuous.measurable.comp (measurable_sparseProbeBridgeBinPath s t hst)

private theorem sparseProbeBridgeBinTime_one (s t : Time) (hst : s ≤ t) :
    sparseProbeBridgeBinTime s t hst 1 = t := by
  apply Subtype.ext
  change (1 - (1 : ℝ)) * (s : ℝ) + (1 : ℝ) * (t : ℝ) = (t : ℝ)
  ring

theorem sparseProbeBridgeBinShape_apply (s t : Time) (hst : s ≤ t) (ω : Noise) (q : Time) :
    sparseProbeBridgeBinShape s t hst ω q =
      sparseProbeScalarBridgeBinFluctuation s (sparseProbeBridgeBinTime s t hst q) t q ω := by
  simp only [sparseProbeBridgeBinShape, centerMap_apply, sparseProbeBridgeBinPath, ContinuousMap.sub_apply,
    ContinuousMap.comp_apply, ContinuousMap.const_apply, sparseProbeBridgeBinTime_one,
    sparseProbeScalarBridgeBinFluctuation]
  ring

private theorem sparseProbeBridgeBinShape_jointGaussian (s t : Time) (hst : s ≤ t) :
    IsGaussianProcess (Sum.elim (fun i : Bool ↦ fun ω ↦ bridge ω (if i then s else t))
      (fun q : Time ↦ fun ω ↦ sparseProbeBridgeBinShape s t hst ω q)) law := by
  classical
  constructor
  intro I
  let loc : Bool ⊕ I → Time := Sum.elim (fun i ↦ if i then s else t) fun j ↦
    j.val.elim (fun i ↦ if i then s else t) (sparseProbeBridgeBinTime s t hst)
  let ev (j : Bool ⊕ I) : (Bool ⊕ I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let L : (Bool ⊕ I → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun j ↦
    match j.val with
    | .inl i => ev (.inl i)
    | .inr q => ev (.inr j) - (1 - (q : ℝ)) • ev (.inl true) - (q : ℝ) • ev (.inl false)
  convert (finite_bridge_gaussian loc).map_fun L using 1
  funext ω j
  rcases hj : j.val with c | q
  · simp [Finset.restrict, L, loc, ev, hj]
  · simp [Finset.restrict, L, loc, ev, hj, sparseProbeBridgeBinShape_apply,
      sparseProbeScalarBridgeBinFluctuation]

/-- The full continuous centered shape is independent of both bin pins
under the true scalar bridge source law. -/
theorem sparseProbeBridgeBinShape_indepFun_pins (s t : Time) (hst : s ≤ t) :
    IndepFun (fun ω (i : Bool) ↦ bridge ω (if i then s else t))
      (sparseProbeBridgeBinShape s t hst) law := by
  let read (q : Time → ℝ) (n : ℕ) := q (TopologicalSpace.denseSeq Time n)
  have hread : Measurable read := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have h := (sparseProbeBridgeBinShape_jointGaussian s t hst).indepFun_of_covariance_eq_zero
    (fun i ↦ ((continuous_eval_const (if i then s else t)).measurable.comp measurable_bridge).aemeasurable)
    (fun q ↦ ((continuous_eval_const q).measurable.comp
      (measurable_sparseProbeBridgeBinShape s t hst)).aemeasurable) (fun i q ↦ by
        let v := sparseProbeBridgeBinTime s t hst q
        have h₀ : s ≤ v := by
          change (s : ℝ) ≤ (1 - (q : ℝ)) * (s : ℝ) + (q : ℝ) * (t : ℝ)
          have h : (s : ℝ) ≤ (t : ℝ) := hst
          nlinarith only [mul_nonneg (sub_nonneg.mpr h) q.property.1]
        have h₁ : v ≤ t := by
          change (1 - (q : ℝ)) * (s : ℝ) + (q : ℝ) * (t : ℝ) ≤ (t : ℝ)
          have h : (s : ℝ) ≤ (t : ℝ) := hst
          nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr q.property.2)]
        have hOut : (if i then s else t) ≤ s ∨ t ≤ (if i then s else t) := by
          cases i <;> simp
        have hZ := sparseProbe_bridgeBinFluctuation_covariance_eval_eq_zero s v t
          (if i then s else t) h₀ h₁ q rfl hOut
        rw [covariance_comm]
        simpa only [sparseProbeBridgeBinShape_apply] using hZ)
  have h' := h.comp measurable_id hread
  have h'' := h'.comp measurable_id denseEval_embedding.measurable_invFun
  convert h'' using 1
  · rfl
  · funext ω
    exact (denseEval_embedding.leftInverse_invFun _).symm

/-- The internal shape has the fixed unit bridge law scaled by the exact
square root of the physical normalized bin width. -/
theorem sparseProbeBridgeBinShape_law (s t : Time) (hst : s ≤ t) (hs : (s : ℝ) < 1) :
    law.map (sparseProbeBridgeBinShape s t hst) =
      bridgeLaw.map (fun β ↦ Real.sqrt ((t : ℝ) - (s : ℝ)) • β) := by
  obtain ⟨η, hη, _⟩ := sparseProbeBridgeBinPath_eq_incrementMap s t hst hs
  let U : C(Time, ℝ) →L[ℝ] C(Time, ℝ) := (centerMap.comp (prefixMap η)).comp (suffixMap s)
  have hU (ω : Noise) : sparseProbeBridgeBinShape s t hst ω = U (path ω) := by
    have hClock (q : Time) : sparseProbeBridgeBinTime s t hst q = suffixTime s (prefixTime η q) := by
      apply Subtype.ext
      change (1 - (q : ℝ)) * (s : ℝ) + (q : ℝ) * (t : ℝ) =
        (s : ℝ) + (1 - (s : ℝ)) * ((η : ℝ) * (q : ℝ))
      rw [← mul_assoc, hη]
      ring
    ext q
    rw [sparseProbeBridgeBinShape_apply]
    change sparseProbeScalarBridgeBinFluctuation s (sparseProbeBridgeBinTime s t hst q) t q ω =
      centerMap (incrementMap s η (path ω)) q
    simp only [sparseProbeScalarBridgeBinFluctuation, bridge_apply, centerMap_apply, incrementMap_apply, hClock]
    have hOne := hClock 1
    rw [sparseProbeBridgeBinTime_one] at hOne
    rw [← hOne]
    change path ω (suffixTime s (prefixTime η q)) -
      ((s : ℝ) + (1 - (s : ℝ)) * ((η : ℝ) * (q : ℝ))) * path ω 1 -
      (1 - (q : ℝ)) * (path ω s - (s : ℝ) * path ω 1) -
      (q : ℝ) * (path ω t - (t : ℝ) * path ω 1) = _
    rw [← mul_assoc, hη]
    ring
  let F (f : C(Time, ℝ)) := Real.sqrt (1 - (s : ℝ)) • f
  let G (f : C(Time, ℝ)) := Real.sqrt (η : ℝ) • f
  have hF : Measurable F := (show Continuous F by unfold F; fun_prop).measurable
  have hG : Measurable G := (show Continuous G by unfold G; fun_prop).measurable
  have hScale : Real.sqrt (1 - (s : ℝ)) * Real.sqrt (η : ℝ) = Real.sqrt ((t : ℝ) - (s : ℝ)) := by
    rw [← Real.sqrt_mul (sub_nonneg.mpr s.property.2), hη]
  rw [funext hU]
  calc
    _ = wiener.map U := by
      rw [wiener, Measure.map_map U.continuous.measurable measurable_path]
      rfl
    _ = ((wiener.map (suffixMap s)).map (prefixMap η)).map centerMap := by
      rw [Measure.map_map (prefixMap η).continuous.measurable (suffixMap s).continuous.measurable,
        Measure.map_map centerMap.continuous.measurable
          ((prefixMap η).continuous.measurable.comp (suffixMap s).continuous.measurable)]
      rfl
    _ = ((wiener.map (prefixMap η)).map F).map centerMap := by
      rw [suffix_wiener_law, Measure.map_map (prefixMap η).continuous.measurable hF,
        Measure.map_map hF (prefixMap η).continuous.measurable]
      congr 2
    _ = _ := by
      rw [prefix_wiener_law, Measure.map_map hF hG, Measure.map_map centerMap.continuous.measurable (hF.comp hG),
        bridgeLaw_center, Measure.map_map (by fun_prop) centerMap.continuous.measurable]
      congr 1
      funext f
      change centerMap (Real.sqrt (1 - (s : ℝ)) • (Real.sqrt (η : ℝ) • f)) = _
      rw [smul_smul, hScale, map_smul]
      rfl

end
end BoseEinstein
