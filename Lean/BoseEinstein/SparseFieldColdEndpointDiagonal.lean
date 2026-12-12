import BoseEinstein.SparseFieldColdPhysicalAffine
import BoseEinstein.PositionWeightedMass

/-! One-body cut observations in the attractive thermal basis. -/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

set_option maxHeartbeats 2100000 in
/-- The unnormalized one-body cut integral is the exact diagonal sum for the attractive
thermal basis used in the mixed bridge. -/
theorem lintegral_staticProbeAttractiveCutField_eq_trace (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    {g : Torus b.side → ℝ} (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x) {M : ℝ} (hgM : ∀ x, g x ≤ M) :
    let S := staticProbeAttractiveThermalBasis b a T hf hfc hf₀ hfC
    let W := boltzmannWeight (fun j ↦ S.energy j - C * b.particles) T
    (∫⁻ p, ENNReal.ofReal (cutFieldSum b g p.2.1.1) ∂canonicalStaticFieldLoopMeasure b (.hardSphere a) T f 1) =
      ∑' j, ENNReal.ofReal (W j) * ∫⁻ X : Configuration b,
        ENNReal.ofReal (cutFieldSum b g X) * ENNReal.ofReal (‖(S.basis j).val.val X‖ ^ 2) := by
  intro S W
  let G := cutFieldSum b g
  have hG : Measurable G := measurable_cutFieldSum b hg
  have hG₀ (X : Configuration b) : 0 ≤ G X := Finset.sum_nonneg (fun i _ ↦ hg₀ (X i))
  have hGM (X : Configuration b) : G X ≤ (b.particles : ℝ) * M := by
    calc
      _ ≤ ∑ i : Fin b.particles, M := Finset.sum_le_sum fun i _ ↦ hgM (X i)
      _ = _ := by simp
  let q (X : Configuration b) := Real.sqrt (G X)
  have hq : Measurable q := Real.continuous_sqrt.measurable.comp hG
  have hq₀ (X : Configuration b) : 0 ≤ q X := Real.sqrt_nonneg _
  have hqM (X : Configuration b) : q X ≤ Real.sqrt ((b.particles : ℝ) * M) := Real.sqrt_le_sqrt (hGM X)
  have hQlp : MemLp (fun X ↦ (q X : ℂ)) ∞ volume := by
    apply memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp hq).aestronglyMeasurable
      (Real.sqrt ((b.particles : ℝ) * M))
    refine Eventually.of_forall fun X ↦ ?_
    change ‖(q X : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (hq₀ X)]
    exact hqM X
  have hDiag := lintegral_staticProbeAttractiveCut_eq_weightedSpectralTrace b a T hf hfc hf₀ hfC hq hq₀ hqM hQlp
    (fun σ X ↦ congrArg Real.sqrt (cutFieldSum_relabel b g σ X))
  have hSq (X : Configuration b) : q X ^ 2 = G X := Real.sq_sqrt (hG₀ X)
  dsimp only at hDiag
  simp_rw [hSq] at hDiag
  change _ = ∑' j : S.Index, ENNReal.ofReal (W j * ∫ X, G X * ‖(S.basis j).val.val X‖ ^ 2) at hDiag
  rw [hDiag]
  apply tsum_congr
  intro j
  have hI := integrable_weighted_norm_sq G hG hG₀ hGM (S.basis j).val.val
  have hW₀ : 0 ≤ W j := (boltzmannWeight_pos _ T j).le
  rw [ENNReal.ofReal_mul hW₀,
    ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun X ↦ mul_nonneg (hG₀ X) (sq_nonneg _)))]
  exact congrArg (ENNReal.ofReal (W j) * ·) (lintegral_congr (fun X ↦ ENNReal.ofReal_mul (hG₀ X)))

end
end BoseEinstein
