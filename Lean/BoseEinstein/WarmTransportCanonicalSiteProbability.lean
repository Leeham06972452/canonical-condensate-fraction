import BoseEinstein.WarmTransportCanonicalSiteHalfPaths
import BoseEinstein.WarmTransportCanonicalCandidateMean
import BoseEinstein.SparseFieldWeightedSector

/-! Canonical one-site failure probabilities and the phase anchor cap. -/

namespace BoseEinstein

open MeasureTheory Filter Set MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical Topology ENNReal

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature)

local notation "μ" => canonicalLoopMeasure b v T
local notation "I" => Fin b.particles
local notation "X" => Torus b.side
local notation "Ω" => CanonicalLoopSample b

/-- The canonical one-site failure probability is bounded by the four
canonical half-path exception probabilities. -/
theorem warmTransportCanonicalSiteFailure_le_halfPathEvents
    (hZ : 0 < interactionPartitionFunction b v T) (k : ℕ)
    (r reg clearance : ℝ) (cap visitors : ℕ) (x : X) :
    warmTransportCanonicalSiteFailure b v T k r reg clearance cap visitors x ≤
      (μ).real {p | WarmTransportHalfAnchorFail b T r cap x p} +
      ((μ).real {p | WarmTransportHalfVisitorFail b T r visitors x p} +
      ((μ).real {p | WarmTransportHalfRegularFail b T r reg x p} +
        (μ).real {p | WarmTransportHalfSeparationFail b T r clearance x p})) := by
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let A : Set Ω := {p | WarmTransportHalfAnchorFail b T r cap x p}
  let V : Set Ω := {p | WarmTransportHalfVisitorFail b T r visitors x p}
  let U : Set Ω := {p | WarmTransportHalfRegularFail b T r reg x p}
  let S : Set Ω := {p | WarmTransportHalfSeparationFail b T r clearance x p}
  let E : Set Ω := {p | ¬WarmTransportCanonicalLoopSitePass b T k r reg clearance cap visitors x p}
  have hEq : E =ᵐ[μ] A ∪ (V ∪ (U ∪ S)) := by
    filter_upwards [ae_warmTransportCanonicalLoopSiteFailure_iff_halfPaths
      b v T k r reg clearance cap visitors x] with p hp
    exact propext hp
  have hMass : (μ).real E = (μ).real (A ∪ (V ∪ (U ∪ S))) :=
    congrArg ENNReal.toReal (measure_congr hEq)
  change (μ).real E ≤ (μ).real A + ((μ).real V + ((μ).real U + (μ).real S))
  rw [hMass]
  exact (measureReal_union_le A (V ∪ (U ∪ S))).trans
    (add_le_add le_rfl ((measureReal_union_le V (U ∪ S)).trans
      (add_le_add le_rfl (measureReal_union_le U S))))

private theorem measurableSet_warmTransportOpenSiteBall (r : ℝ) (x : X) :
    MeasurableSet (warmTransportOpenSiteBall b r x) := by
  have hd : Measurable (fun y : X ↦ torusDistance b.side x y) :=
    ((continuous_torusDistance b.side).comp (continuous_const.prodMk continuous_id)).measurable
  change MeasurableSet {y : X | torusDistance b.side x y < 200 * r}
  exact measurableSet_lt hd (measurable_const : Measurable (fun _ : X ↦ 200 * r))

set_option maxHeartbeats 1500000 in
/-- The exact phase anchor cap has the first-moment bound for the true
canonical midpoint population. -/
theorem canonicalLoopMeasure_real_warmTransportHalfAnchorFail_le
    (hZ : 0 < interactionPartitionFunction b v T) {r : ℝ} (hr : 0 ≤ r) (cap : ℕ) (x : X) :
    (μ).real {p | WarmTransportHalfAnchorFail b T r cap x p} ≤
      b.density * (4 * Real.pi * (200 * r) ^ 3) / ((cap : ℝ) + 1) := by
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let B := warmTransportOpenSiteBall b r x
  let E : Set Ω := {p | WarmTransportHalfAnchorFail b T r cap x p}
  let f (i : I) (p : Ω) := canonicalLoopHalfPath b T false p 0 i
  let F (i : I) := f i ⁻¹' B
  let count (p : Ω) : ℝ := (canonicalHalfTestedLabels b {ω | ω 0 0 ∈ B}
    (canonicalLoopHalfPath b T false p)).card
  let M := (cap : ℝ) + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  have hB : MeasurableSet B := measurableSet_warmTransportOpenSiteBall b r x
  have hf (i : I) : Measurable (f i) :=
    ((measurable_pi_apply i).comp (continuous_eval_const (0 : Time)).measurable).comp
      (measurable_canonicalLoopHalfPath b T false)
  have hF (i : I) : MeasurableSet (F i) := hf i hB
  have hCount₀ (p : Ω) : count p = ∑ i : I, (F i).indicator 1 p := by
    unfold count canonicalHalfTestedLabels
    rw [← Finset.sum_boole (R := ℝ)]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Set.indicator, F, mem_preimage, mem_ofPred_eq, Pi.one_apply]; rfl
  have hIntEach (i : I) : Integrable ((F i).indicator 1) μ :=
    (integrable_const (1 : ℝ)).indicator (hF i)
  have hCountMeas : Measurable count := by
    have hEq : count = fun p ↦ ∑ i : I, (F i).indicator 1 p := funext hCount₀
    rw [hEq]
    exact Finset.measurable_fun_sum _ fun i _ ↦ measurable_const.indicator (hF i)
  have hCountInt : Integrable count μ := by
    simp_rw [show count = fun p ↦ ∑ i : I, (F i).indicator 1 p from funext hCount₀]
    exact integrable_finsetSum _ fun i _ ↦ hIntEach i
  have hE₀ : E = {p | M ≤ count p} := by
    ext p
    change cap < (canonicalHalfTestedLabels b {ω | ω 0 0 ∈ B}
      (canonicalLoopHalfPath b T false p)).card ↔
      (cap : ℝ) + 1 ≤ ((canonicalHalfTestedLabels b {ω | ω 0 0 ∈ B}
        (canonicalLoopHalfPath b T false p)).card : ℝ)
    exact Nat.succ_le_iff.symm.trans (by norm_cast)
  have hE : MeasurableSet E := by rw [hE₀]; exact measurableSet_le measurable_const hCountMeas
  have hInt : (∫ p, count p ∂μ) = b.density * (volume : Measure X).real B := by
    simp_rw [hCount₀]
    rw [integral_finsetSum Finset.univ (fun i _ ↦ hIntEach i)]
    have hEach (i : I) : (∫ p, (F i).indicator 1 p ∂μ) =
        b.volume⁻¹ * (volume : Measure X).real B := by
      have h := integral_canonicalLoopHalfPath_coordinate b v T hZ
        (measurable_const.indicator hB : Measurable (B.indicator (1 : X → ℝ))) false 0 i
      change (∫ p, (F i).indicator 1 p ∂μ) = b.volume⁻¹ * (∫ x, B.indicator (1 : X → ℝ) x) at h
      rwa [integral_indicator_one hB] at h
    simp_rw [hEach]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Box.density, div_eq_mul_inv]
    ring
  have hDom (p : Ω) : E.indicator (fun _ ↦ M) p ≤ count p := by
    by_cases h : p ∈ E
    · rw [indicator_of_mem h]
      rwa [hE₀] at h
    · rw [indicator_of_notMem h]
      exact Nat.cast_nonneg _
  have hMark := integral_mono ((integrable_const M).indicator hE) hCountInt hDom
  rw [integral_indicator hE, setIntegral_const, smul_eq_mul, hInt] at hMark
  have hVol : (volume : Measure X).real B ≤ 4 * Real.pi * (200 * r) ^ 3 := by
    have hSub : B ⊆ deletionTorusExclusionBall b.side x (200 * r) := by
      intro y hy
      change torusDistance b.side x y ≤ 200 * r
      exact (show torusDistance b.side x y < 200 * r from hy).le
    exact (measureReal_mono hSub).trans (volume_deletionTorusExclusionBall_le b.side x (by positivity))
  change (μ).real E ≤ _
  refine (le_div_iff₀ hM).mpr ?_
  exact hMark.trans (mul_le_mul_of_nonneg_left hVol (div_nonneg (Nat.cast_nonneg _) b.volume_pos.le))

end
end BoseEinstein
