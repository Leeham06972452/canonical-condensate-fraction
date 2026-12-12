import BoseEinstein.ColdCutPreparationNormalization
import BoseEinstein.ColdNativeBoundedCutColumns
import BoseEinstein.ColdNativeBoundedCutDensity

/-! # The positive tilt inequality for the physical canonical bounded-repulsion cut -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace
open private countable_boundedEigenIndex from BoseEinstein.CanonicalTerminalBoundedPosition
open private coldCutFieldSum_mem_Icc from BoseEinstein.ColdCutProbeEnergy

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

set_option maxHeartbeats 2600000 in
/-- The actual positively tilted bounded-repulsion state pays the log normalization, its classical
preparation entropy, and the local gradient cost of the cut multiplier. -/
theorem coldBoundedPositiveCutGibbsTrial_excessFreeEnergy_le
    (b : Box) (v : BoundedRepulsion) (T : Temperature) {η : Torus b.side → ℝ}
    (hm : Measurable η) (hη : ContDiff ℝ smoothOrder (coldProbeLift b.side η))
    (hrange : ∀ x, η x ∈ Icc (0 : ℝ) 1) {K : ℝ} (hK₀ : 0 ≤ K)
    (hK : ∀ x, (∑ j, coldProbePartial b.side η j x ^ 2) ≤ K) {t : ℝ} (ht : 0 ≤ t)
    (hZ : 0 < interactionPartitionFunction b (.bounded v) T) :
    let s := coldBoundedPositiveCutGibbsTrial b v T hm hη hrange hK₀ hK ht hZ
    let S := cutFieldSum b (fun x ↦ η x ^ 2)
    let μ := canonicalCutLaw b (.bounded v) T
    s.energy - T.val * s.entropy - canonicalFreeEnergy b (.bounded v) T ≤
      -(T.val * Real.log (staticFieldPartitionRatio μ S t)) +
        (T.val * t + t ^ 2 * K) * staticFieldTiltedMean μ S t := by
  classical
  intro s S μ
  let I := BoundedEigenIndex b v
  let H := lp (fun _ : I ↦ ℂ) 2
  let vol := (volume : Measure (Configuration b))
  let U := coldBoundedPositiveCutGibbsColumn b v T hm hη hrange hK₀ hK ht
  let R := scatteringTrialSectorMass U
  let Z := interactionPartitionFunction b (.bounded v) T
  let Z' := staticFieldPartitionRatio μ S t
  let g := cutFieldMultiplier b (fun x ↦ η x ^ 2) t
  let w := coldBoundedReferenceWave b v T
  let W := coldBoundedPositiveWave b v T hm hη hrange hK₀ hK ht
  let _ : Countable I := countable_boundedEigenIndex b v
  let _ : IsProbabilityMeasure (canonicalLoopMeasure b (.bounded v) T) :=
    isProbabilityMeasure_canonicalLoopMeasure b (.bounded v) T hZ
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (measurable_canonicalCutConfiguration b).aemeasurable).2 inferInstance
  obtain ⟨φ, hφ, hφCoord, hφSq, _⟩ :=
    exists_coldCutCoefficientColumn w (summable_coldBoundedReferenceWave b v T)
  obtain ⟨u, hu, huCoord, huSq, huMass⟩ :=
    exists_coldCutCoefficientColumn W (summable_coldBoundedPositiveWave b v T hm hη hrange hK₀ hK ht)
  have hCut : μ = vol.withDensity (fun X ↦ ENNReal.ofReal (‖φ X‖ ^ 2 / Z)) :=
    canonicalCutLaw_eq_coldBoundedReferenceColumn b v T hZ φ hφCoord
  have hWave : ∀ᵐ X ∂vol, ∀ i : I, W i X = (g X : ℂ) * w i X :=
    coldBoundedPositiveWave_ae_referenceWave b v T hm hη hrange hK₀ hK ht
  have hUeq : u =ᵐ[vol] fun X ↦ (g X : ℂ) • φ X := by
    filter_upwards [huCoord, hφCoord, hWave] with X hUX hφX hWX
    apply Subtype.ext
    funext i
    change u X i = ((g X : ℂ) • φ X) i
    rw [hUX, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hφX, hWX, map_mul, Complex.conj_ofReal]
  have hS : Measurable S := measurable_cutFieldSum b (hm.pow_const 2)
  have hBound (X : Configuration b) : |S X| ≤ (b.particles : ℝ) := by
    rw [abs_of_nonneg (coldCutFieldSum_mem_Icc b hrange X).1]
    exact (coldCutFieldSum_mem_Icc b hrange X).2
  have hZ' : 0 < Z' := staticFieldPartitionRatio_pos μ hS hBound t
  have hSq : Integrable (fun X ↦ ‖(Real.exp (t * S X / 2) : ℂ) • φ X‖ ^ 2) vol :=
    huSq.congr (hUeq.fun_comp (fun x : H ↦ ‖x‖ ^ 2))
  have hMass : (∫ X, ‖u X‖ ^ 2 ∂vol) = R := huMass
  have hMassCut : R = Z * Z' := coldBoundedPositiveCutGibbsColumn_mass_eq b v T hm hη hrange hK₀ hK ht hZ
  have hNormalize := coldCut_normalizedColumn_trace_changeOfDensity vol φ hφ hφSq S hS t hZ hSq
  dsimp only at hNormalize
  rw [← hCut] at hNormalize
  obtain ⟨Φ, hΦ, hΦNorm, hTrace⟩ := hNormalize hZ'
  apply coldBoundedPositiveCutGibbsTrial_excessFreeEnergy_of_trace b v T hm hη hrange hK₀ hK ht hZ Φ hΦ hΦNorm
  · intro V
    obtain ⟨hInt, hP, _, _⟩ := hTrace V
    refine ⟨hInt, hP.trans ?_⟩
    have hRaw := coldBoundedPositiveColumn_trace b v T hm hη hrange hK₀ hK ht hZ u hu huSq hMass huCoord V
    have hIntEq : (∫ X, (⟪u X, V (u X)⟫_ℂ).re ∂vol) =
        ∫ X, (⟪(Real.exp (t * S X / 2) : ℂ) • φ X, V ((Real.exp (t * S X / 2) : ℂ) • φ X)⟫_ℂ).re ∂vol :=
      integral_congr_ae (hUeq.fun_comp (fun x : H ↦ (⟪x, V x⟫_ℂ).re))
    rw [← hIntEq, hRaw.2]
    change (R * _) / (Z * Z') = _
    rw [hMassCut, mul_div_cancel_left₀ _ (mul_ne_zero hZ.ne' hZ'.ne')]
  · intro V
    obtain ⟨_, _, hInt, hQ⟩ := hTrace V
    refine ⟨hInt, hQ.trans ?_⟩
    rw [(coldBoundedReferenceColumn_trace b v T φ hφ hφSq hφCoord V).2, ← tsum_div_const]
    exact tsum_congr (fun j ↦ by ring)

end
end BoseEinstein
