import BoseEinstein.CanonicalColdNormalHeat
import BoseEinstein.MarkedSegmentCanonicalDominationCut

/-! # Summing the physical normal heat contributions -/

namespace BoseEinstein

open MeasureTheory OAI.HardSphere
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 2000000 in
/-- The normal part of the physical affine moment, summed over all
unordered cardinalities, is controlled by the canonical cut Laplace
transform of the localized heat row profile. -/
theorem sum_coldSmearedProductNormalMoment_le_canonicalCutLaplace
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    (g : Torus b.side → ColdTorusL2 b.side)
    (hg : ∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ))
    {q : ℝ} (hq : 0 ≤ q) :
    (∑ k ∈ Finset.range (b.particles + 1), (k.factorial : ℝ≥0∞)⁻¹ * (ENNReal.ofReal q) ^ k *
      ∫⁻ z : Configuration (b.withParticles k),
        ENNReal.ofReal (coldSmearedProductNormalMoment b (b.particles - k) k a T (fun i ↦ g (z i)))) ≤
      ∫⁻ X, ENNReal.ofReal (Real.exp (q * cutFieldSum b (fun x ↦ Real.sqrt (ψ x)) X))
        ∂canonicalCutLaw b (.hardSphere a) T := by
  let μ := canonicalCutLaw b (.hardSphere a) T
  let θ (x : Torus b.side) := Real.sqrt (ψ x)
  let W (X : Configuration b) (i : Fin b.particles) := ENNReal.ofReal (q * θ (X i))
  let U (k : ℕ) (X : Configuration b) :=
    ∑ S ∈ (Finset.univ : Finset (Fin b.particles)).powersetCard k, ∏ i ∈ S, W X i
  have hW (i : Fin b.particles) : Measurable (fun X : Configuration b ↦ W X i) :=
    (((Real.continuous_sqrt.measurable.comp hψ).comp (measurable_pi_apply i)).const_mul q).ennreal_ofReal
  have hU (k : ℕ) : Measurable (U k) :=
    Finset.measurable_fun_sum _ fun S _ ↦ Finset.measurable_fun_prod _ fun i _ ↦ hW i
  have hG (k : ℕ) : Measurable (fun X : Configuration b ↦ ENNReal.ofReal (coldOrderedPositionWeight b k θ X)) :=
    (Finset.measurable_fun_sum _ fun e _ ↦ Finset.measurable_fun_prod _ fun i _ ↦
      (Real.continuous_sqrt.measurable.comp hψ).comp (measurable_pi_apply (e i))).ennreal_ofReal
  have hCoeff (k : ℕ) (hk : k ∈ Finset.range (b.particles + 1)) :
      (k.factorial : ℝ≥0∞)⁻¹ * (ENNReal.ofReal q) ^ k *
        (∫⁻ z : Configuration (b.withParticles k), ENNReal.ofReal
          (coldSmearedProductNormalMoment b (b.particles - k) k a T (fun i ↦ g (z i)))) ≤
        ∫⁻ X, U k X ∂μ := by
    have hk' : k ≤ b.particles := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hPart : 0 < interactionPartitionFunction (b.withParticles (b.particles - k + k)) (.hardSphere a) T :=
      by simpa only [Nat.sub_add_cancel hk'] using hZ
    have hNormal :
        (∫⁻ z : Configuration (b.withParticles k), ENNReal.ofReal
          (coldSmearedProductNormalMoment b (b.particles - k) k a T (fun i ↦ g (z i)))) ≤
          ∫⁻ X, ENNReal.ofReal (coldOrderedPositionWeight b k θ X) ∂μ := by
      refine (lintegral_coldSmearedProductNormalMoment_le_canonicalCut b (b.particles - k) k a T
        hPart hh hψ hψB g hg).trans_eq ?_
      let Q (n : ℕ) := ∫⁻ X : Configuration (b.withParticles n),
        ENNReal.ofReal (coldOrderedPositionWeight (b.withParticles n) k θ X)
        ∂canonicalCutLaw (b.withParticles n) (.hardSphere a) T
      exact congrArg Q (Nat.sub_add_cancel hk')
    refine (mul_le_mul' le_rfl hNormal).trans_eq ?_
    rw [← lintegral_const_mul _ (hG k)]
    apply lintegral_congr
    intro X
    have hProd (e : Fin k ↪ Fin b.particles) :
        (∏ i, W X (e i)) = (ENNReal.ofReal q) ^ k * ENNReal.ofReal (∏ i, θ (X (e i))) := by
      simp only [W, ENNReal.ofReal_mul hq, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ Real.sqrt_nonneg (ψ (X (e i))))]
    rw [show U k X = _ from MarkedSegment.sum_unorderedWeight_eq_factorial (W X) k]
    simp only [hProd, ← Finset.mul_sum, ← mul_assoc]
    rw [coldOrderedPositionWeight, ENNReal.ofReal_sum_of_nonneg
      (fun e _ ↦ Finset.prod_nonneg (fun i _ ↦ Real.sqrt_nonneg (ψ (X (e i)))))]
  refine (Finset.sum_le_sum hCoeff).trans ?_
  rw [← lintegral_finsetSum _ (fun k _ ↦ hU k)]
  apply lintegral_mono
  intro X
  have hAll := MarkedSegment.sum_unorderedWeight_eq_prod (W X)
  rw [Fintype.card_fin] at hAll
  change (∑ k ∈ Finset.range (b.particles + 1), U k X) ≤
    ENNReal.ofReal (Real.exp (q * cutFieldSum b θ X))
  rw [hAll]
  simpa only [W, cutFieldSum, Finset.mul_sum] using
    MarkedSegment.prod_one_add_ofReal_le_exp_sum (fun i ↦ q * θ (X i)) (fun i ↦ mul_nonneg hq (Real.sqrt_nonneg _))

end
end BoseEinstein
