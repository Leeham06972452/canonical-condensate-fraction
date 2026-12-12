import BoseEinstein.CanonicalPinnedLoopTests

/-!
# Lifting uniform pinned bounds to canonical event probabilities
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1350000 in
/-- An event with a uniform bound relative to the pinned mass has the
same probability bound in the normalized canonical loop law. -/
theorem measure_canonicalLoopCutPaths_le_of_pinnedBound
    (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T)
    {S : Set (LabelledEndpoints b × (ConfigurationPath b.particles b.side ×
      ConfigurationPath b.particles b.side))} (hS : MeasurableSet S)
    {k : ℝ≥0∞} (hk : k ≠ ∞)
    (h : ∀ (σ : Equiv.Perm (Fin b.particles)) (e : LabelledEndpoints b),
      let t := T.val⁻¹ / 2
      let e' := (e.1, relabelConfiguration b σ e.2)
      let ν := (interactionPinnedBranchMeasure b v t e).prod (interactionPinnedBranchMeasure b v t e')
      ν (Prod.mk e ⁻¹' S) ≤ k * ν univ) :
    canonicalLoopMeasure b v T (canonicalLoopCutPaths b T ⁻¹' S) ≤ k := by
  let Ω := ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side
  let E := LabelledEndpoints b
  let ν := canonicalLoopMeasure b v T
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let F := canonicalLoopCutPaths b T
  let f := S.indicator (fun _ : E × Ω ↦ (1 : ℝ≥0∞))
  let g : E × Ω → ℝ≥0∞ := fun _ ↦ 1
  have hf : Measurable f := measurable_const.indicator hS
  have hg : Measurable g := measurable_const
  have hFP : MeasurableSet (F ⁻¹' S) := hS.preimage (measurable_canonicalLoopCutPaths b T)
  have hI : (fun p ↦ f (F p)) = (F ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    classical
    funext p
    by_cases hp : F p ∈ S <;> simp [f, hp]
  have hG : (∫⁻ p, g (F p) ∂ν) = 1 := by simp [g]
  suffices hBound : (∫⁻ p, f (F p) ∂ν) ≤ k * (∫⁻ p, g (F p) ∂ν) by
    rw [hI, lintegral_indicator_const hFP, one_mul, hG, mul_one] at hBound
    exact hBound
  let t := T.val⁻¹ / 2
  let Key (σ : Equiv.Perm (Fin b.particles)) (e : E) : ℝ≥0∞ :=
    bridgeEndpointKernel b t (fun _ ↦ 1) e *
      bridgeEndpointKernel b t (fun _ ↦ 1) (e.1, relabelConfiguration b σ e.2)
  let W (σ : Equiv.Perm (Fin b.particles)) (e : E) : Measure Ω :=
    (interactionPinnedBranchMeasure b v t e).prod
      (interactionPinnedBranchMeasure b v t (e.1, relabelConfiguration b σ e.2))
  let A := (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹
  let B := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
  rw [lintegral_canonicalLoopMeasure_pinnedBranches b v T hf,
    lintegral_canonicalLoopMeasure_pinnedBranches b v T hg]
  change A * (B * ∑ σ, ∫⁻ e, Key σ e * (∫⁻ ω, f (e, ω) ∂W σ e) ∂EndpointVolume b) ≤
    k * (A * (B * ∑ σ, ∫⁻ e, Key σ e * (∫⁻ ω, g (e, ω) ∂W σ e) ∂EndpointVolume b))
  have hMul : k * (A * (B * ∑ σ, ∫⁻ e, Key σ e * (∫⁻ ω, g (e, ω) ∂W σ e) ∂EndpointVolume b)) =
      A * (B * (k * ∑ σ, ∫⁻ e, Key σ e * (∫⁻ ω, g (e, ω) ∂W σ e) ∂EndpointVolume b)) := by ac_rfl
  have hSum : k * (∑ σ, ∫⁻ e, Key σ e * (∫⁻ ω, g (e, ω) ∂W σ e) ∂EndpointVolume b) =
      ∑ σ, k * (∫⁻ e, Key σ e * (∫⁻ ω, g (e, ω) ∂W σ e) ∂EndpointVolume b) := by
    rw [Finset.mul_sum]
  rw [hMul, hSum]
  refine mul_le_mul_right (mul_le_mul_right (Finset.sum_le_sum (fun σ _ ↦ ?_)) B) A
  rw [← lintegral_const_mul' _ _ hk]
  apply lintegral_mono
  intro e
  change Key σ e * (∫⁻ ω, f (e, ω) ∂W σ e) ≤
    k * (Key σ e * (∫⁻ ω, g (e, ω) ∂W σ e))
  rw [mul_left_comm k (Key σ e)]
  refine mul_le_mul_right ?_ (Key σ e)
  let S₀ := Prod.mk e ⁻¹' S
  have hS₀ : MeasurableSet S₀ := hS.preimage (measurable_const.prodMk measurable_id)
  have hf₀ : (fun ω ↦ f (e, ω)) = S₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    classical
    funext ω
    by_cases hω : (e, ω) ∈ S <;> simp [f, S₀, hω]
  rw [hf₀, lintegral_indicator_const hS₀, one_mul]
  change W σ e S₀ ≤ k * (∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂W σ e)
  rw [lintegral_const, one_mul]
  exact h σ e

end
end BoseEinstein
