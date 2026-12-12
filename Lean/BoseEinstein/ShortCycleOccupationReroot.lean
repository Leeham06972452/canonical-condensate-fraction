import OAI.Analysis.HardSphere.Bridges.BridgeResidual

/-!
# Changing the root of a Brownian bridge

The centered displacement from a new origin on the time circle has the
same normalized Brownian bridge law. The proof computes the covariance
of the displacement across the wrap and uses the Gaussian path law.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open OAI.HardSphere.Wiener

noncomputable section

private def cappedTime (r : Time) : C(Time, Time) :=
  ⟨fun s ↦ ⟨min ((r : ℝ) + s) 1, le_min (add_nonneg r.property.1 s.property.1) zero_le_one,
      min_le_right _ _⟩,
    ((continuous_const.add continuous_subtype_val).min continuous_const).subtype_mk _⟩

private def wrappedTailTime (r : Time) : C(Time, Time) :=
  ⟨fun s ↦ ⟨max ((r : ℝ) + s - 1) 0, le_max_right _ _,
      max_le (by linarith [r.property.2, s.property.2]) zero_le_one⟩,
    (((continuous_const.add continuous_subtype_val).sub continuous_const).max
      continuous_const).subtype_mk _⟩

/-- The increment after the cut, with the original endpoint increment
added when crossing the cut at time one. -/
def cyclicBridgeIncrement (r : Time) : C(Time, ℝ) →L[ℝ] C(Time, ℝ) :=
  ContinuousMap.compCLM ℝ ℝ (cappedTime r) + ContinuousMap.compCLM ℝ ℝ (wrappedTailTime r) -
    (ContinuousLinearMap.const ℝ Time).comp (ContinuousMap.evalCLM ℝ r + ContinuousMap.evalCLM ℝ 0)

/-- Addition in normalized time with one wrap at the original endpoint. -/
def cyclicBridgeTime (r s : Time) : Time :=
  if h : (r : ℝ) + s ≤ 1 then
    ⟨(r : ℝ) + s, add_nonneg r.property.1 s.property.1, h⟩
  else
    ⟨(r : ℝ) + s - 1, by linarith, by linarith [r.property.2, s.property.2]⟩

theorem cyclicBridgeIncrement_apply (r s : Time) (f : C(Time, ℝ)) (h : f 1 = f 0) :
    cyclicBridgeIncrement r f s = f (cyclicBridgeTime r s) - f r := by
  change f (cappedTime r s) + f (wrappedTailTime r s) - (f r + f 0) = _
  by_cases hCut : (r : ℝ) + s ≤ 1
  · have h₁ : cappedTime r s = cyclicBridgeTime r s := by
      apply Subtype.ext
      simp [cappedTime, cyclicBridgeTime, hCut]
    have h₂ : wrappedTailTime r s = 0 := by
      apply Subtype.ext
      change max ((r : ℝ) + s - 1) 0 = 0
      exact max_eq_right (by linarith)
    rw [h₁, h₂]
    ring
  · have h₁ : cappedTime r s = 1 := by
      apply Subtype.ext
      change min ((r : ℝ) + s) 1 = 1
      exact min_eq_right (by linarith)
    have h₂ : wrappedTailTime r s = cyclicBridgeTime r s := by
      apply Subtype.ext
      simp [wrappedTailTime, cyclicBridgeTime, hCut, max_eq_left (by linarith : 0 ≤ (r : ℝ) + s - 1)]
    rw [h₁, h₂, h]
    ring

private def bridgeCovariance (s t : Time) : ℝ :=
  min (s : ℝ) (t : ℝ) - (s : ℝ) * t

private theorem bridgeCovariance_comm (s t : Time) :
    bridgeCovariance s t = bridgeCovariance t s := by
  simp [bridgeCovariance, min_comm, mul_comm]

private theorem bridgeCovariance_reroot_ordered (r s t : Time) (hst : (s : ℝ) ≤ t) :
    bridgeCovariance (cyclicBridgeTime r s) (cyclicBridgeTime r t) -
      bridgeCovariance r (cyclicBridgeTime r t) -
      bridgeCovariance (cyclicBridgeTime r s) r + bridgeCovariance r r =
      bridgeCovariance s t := by
  have hr := r.property.2
  have hs₀ := s.property.1
  have hs₁ := s.property.2
  have ht₀ := t.property.1
  have ht₁ := t.property.2
  by_cases hs : (r : ℝ) + s ≤ 1 <;> by_cases ht : (r : ℝ) + t ≤ 1
  · simp only [bridgeCovariance, cyclicBridgeTime, dite_eq_left hs, dite_eq_left ht,
      min_self, min_eq_left hst]
    rw [min_eq_left (by linarith : (r : ℝ) + s ≤ r + t),
      min_eq_left (by linarith : (r : ℝ) ≤ r + t),
      min_eq_right (by linarith : (r : ℝ) ≤ r + s)]
    ring
  · simp only [bridgeCovariance, cyclicBridgeTime, dite_eq_left hs, dite_eq_right ht,
      min_self, min_eq_left hst]
    rw [min_eq_right (by linarith : (r : ℝ) + t - 1 ≤ r + s),
      min_eq_right (by linarith : (r : ℝ) + t - 1 ≤ r),
      min_eq_right (by linarith : (r : ℝ) ≤ r + s)]
    ring
  · linarith
  · simp only [bridgeCovariance, cyclicBridgeTime, dite_eq_right hs, dite_eq_right ht,
      min_self, min_eq_left hst]
    rw [min_eq_left (by linarith : (r : ℝ) + s - 1 ≤ r + t - 1),
      min_eq_right (by linarith : (r : ℝ) + t - 1 ≤ r),
      min_eq_left (by linarith : (r : ℝ) + s - 1 ≤ r)]
    ring

private theorem bridgeCovariance_reroot (r s t : Time) :
    bridgeCovariance (cyclicBridgeTime r s) (cyclicBridgeTime r t) -
      bridgeCovariance r (cyclicBridgeTime r t) -
      bridgeCovariance (cyclicBridgeTime r s) r + bridgeCovariance r r =
      bridgeCovariance s t := by
  rcases le_total (s : ℝ) (t : ℝ) with h | h
  · exact bridgeCovariance_reroot_ordered r s t h
  · have h' := bridgeCovariance_reroot_ordered r t s h
    rw [bridgeCovariance_comm (cyclicBridgeTime r t) (cyclicBridgeTime r s),
      bridgeCovariance_comm r (cyclicBridgeTime r s),
      bridgeCovariance_comm (cyclicBridgeTime r t) r, bridgeCovariance_comm t s] at h'
    linarith

private theorem cyclicBridgeProjectionVariance {ι : Type} [Fintype ι] (r : Time)
    (c : ι → ℝ) (t : ι → Time) :
    let a : Option ι → ℝ := fun i ↦ i.elim (-∑ i, c i) c
    let u : Option ι → Time := fun i ↦ i.elim r (fun i ↦ cyclicBridgeTime r (t i))
    (∑ i, ∑ j, a i * a j * bridgeCovariance (u i) (u j)) =
      ∑ i, ∑ j, c i * c j * bridgeCovariance (t i) (t j) := by
  classical
  let v (i : ι) := cyclicBridgeTime r (t i)
  let B (i j : ι) := c i * c j * bridgeCovariance r r
  let C (i j : ι) := c i * c j * bridgeCovariance r (v j)
  let D (i j : ι) := c i * c j * bridgeCovariance (v i) r
  let E (i j : ι) := c i * c j * bridgeCovariance (v i) (v j)
  let A := ∑ i, c i
  have hB : (-A) * (-A) * bridgeCovariance r r = ∑ i, ∑ j, B i j := by
    rw [neg_mul_neg]
    dsimp only [A, B]
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_mul ..)
  have hC : (∑ j, (-A) * c j * bridgeCovariance r (v j)) = -(∑ i, ∑ j, C i j) := by
    rw [Finset.sum_comm (f := C)]
    conv_rhs => rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [C]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    change (-A) * c j * _ = -(A * c j * _)
    ring
  have hD : (∑ i, c i * (-A) * bridgeCovariance (v i) r) = -(∑ i, ∑ j, D i j) := by
    conv_rhs => rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [D]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    change c i * (-A) * _ = -(c i * A * _)
    ring
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, Finset.sum_add_distrib]
  change (-A) * (-A) * _ + (∑ i, c i * (-A) * bridgeCovariance (v i) r) +
    ((∑ j, (-A) * c j * bridgeCovariance r (v j)) + (∑ i, ∑ j, E i j)) = _
  rw [hB, hC, hD]
  calc
    _ = ∑ i, ∑ j, (E i j - C i j - D i j + B i j) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [E, C, D, B, v]
      rw [← mul_sub, ← mul_sub, ← mul_add, bridgeCovariance_reroot]

/-- A cyclic change of root preserves the centered scalar bridge law. -/
theorem cyclicBridgeIncrement_preserving (r : Time) :
    MeasurePreserving (cyclicBridgeIncrement r) bridgeLaw bridgeLaw := by
  let P := cyclicBridgeIncrement r
  refine ⟨P.continuous.measurable, ?_⟩
  change (law.map bridge).map P = law.map bridge
  rw [Measure.map_map P.continuous.measurable measurable_bridge]
  apply continuous_path_law_ext (P.continuous.measurable.comp measurable_bridge) measurable_bridge
  intro ι _ c t
  let a : Option ι → ℝ := fun i ↦ i.elim (-∑ i, c i) c
  let u : Option ι → Time := fun i ↦ i.elim r (fun j ↦ cyclicBridgeTime r (t j))
  have h := (bridge_projection_law a u).map_eq
  change law.map (fun ω ↦ ∑ i, a i * bridge ω (u i)) =
    gaussianReal 0 (Real.toNNReal (∑ i, ∑ j, a i * a j * bridgeCovariance (u i) (u j))) at h
  rw [cyclicBridgeProjectionVariance r c t] at h
  have heq : (fun ω ↦ ∑ i, c i * (P ∘ bridge) ω (t i)) =
      fun ω ↦ ∑ i, a i * bridge ω (u i) := by
    funext ω
    have hEnd : bridge ω 1 = bridge ω 0 := (bridge_at_one ω).trans (bridge_at_zero ω).symm
    simp only [P, Function.comp_apply, cyclicBridgeIncrement_apply r _ _ hEnd,
      Fintype.sum_option, Option.elim_none, Option.elim_some, a, u, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, neg_mul]
    ring
  rw [heq, h, (bridge_projection_law c t).map_eq]
  rfl

end
end BoseEinstein
