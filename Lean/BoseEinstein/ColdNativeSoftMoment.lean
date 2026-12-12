import BoseEinstein.ColdGraphBoundedInteraction
import BoseEinstein.CanonicalSubperiodColdScoreMoments

/-! # Physical short-arc factorial moments for repulsive interactions -/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical ComplexConjugate InnerProductSpace

open private measure_exp_score_ge_le from BoseEinstein.CanonicalColdEligibleSupply

noncomputable section

/-- On either side of the physical terminal lift, a permutation-invariant
test has the same integral under the native short-arc density. -/
theorem lintegral_canonicalSubperiodLiftedMeasure_outwardArmPath_eq_nativeColdArcDensity
    (b : Box) (v : Interaction) (T : Temperature)
    {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2) (s : Fin 2)
    {f : ConfigurationPath b.particles b.side → ℝ≥0∞} (hf : Measurable f)
    (hSym : ∀ σ ω, f (relabelPath b σ ω) = f ω) :
    (∫⁻ p, f (canonicalSubperiodOutwardArmPath b r s p) ∂canonicalSubperiodLiftedMeasure b v T l hr) =
      ∫⁻ ω, f ω ∂(freePathLaw b.particles b.side r).withDensity (canonicalSubperiodArcDensity b v T r) := by
  have hShort : r < T.val⁻¹ / 2 := by linarith
  have hP := (configurationPrefix_continuous b.particles b.side (canonicalColdArmClock T r hr hShort)).measurable
  rw [lintegral_canonicalSubperiodLiftedMeasure_outwardArmPath b v T hl hr ht s hf hSym,
    ← lintegral_map hf hP, map_canonicalHalfPathMeasure_subperiodPrefix_eq_withDensity]


/-- The short-arc integral expressed in the marked loop sample used by
the unordered endpoint and heat-affine coefficient bounds. -/
theorem lintegral_canonicalSubperiodArcDensity_eq_marked (b : Box) (v : Interaction)
    (T : Temperature) (α : Icc (0 : ℝ) 1) (r : ℝ) (hr : 0 < r) (hShort : r < T.val⁻¹ / 2)
    {f : ConfigurationPath b.particles b.side → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, f ω ∂(freePathLaw b.particles b.side r).withDensity (canonicalSubperiodArcDensity b v T r)) =
      ∫⁻ p, f (canonicalMarkedColdArm b T r hr hShort false p)
        ∂canonicalMarkedLoopMeasure b v T α := by
  let P := configurationPrefix b.particles b.side (canonicalColdArmClock T r hr hShort)
  have hP : Measurable P := (configurationPrefix_continuous b.particles b.side _).measurable
  rw [← map_canonicalHalfPathMeasure_subperiodPrefix_eq_withDensity b v T r hr hShort,
    lintegral_map hf hP, ← map_canonicalMarkedLoopMeasure_firstHalf b v T α]
  have hFP : Measurable (fun ω ↦ f (P ω)) := hf.comp hP
  rw [lintegral_map hFP (measurable_canonicalMarkedFirstHalf b T)]
  rfl

/-- The physical degree-`k` coefficient in the positive Laplace expansion. -/
def canonicalNativeColdUnorderedScoreCoefficient (b : Box) (v : Interaction) (T : Temperature)
    (α : Icc (0 : ℝ) 1) (r : ℝ) (hr : 0 < r) (hShort : r < T.val⁻¹ / 2) (k : ℕ)
    (F : ConfigurationPath 1 b.side → ℝ) : ℝ≥0∞ :=
  ∫⁻ p, ∑ J ∈ (Finset.univ : Finset (Fin b.particles)).powersetCard k,
    ∏ i ∈ J, ENNReal.ofReal (Real.exp (F (MarkedSegment.singleSegment (canonicalMarkedColdArm b T r hr hShort false p) i)) - 1)
    ∂canonicalMarkedLoopMeasure b v T α

set_option maxHeartbeats 1500000 in
/-- The cold one-side Laplace moment is exactly the finite sum of the
nonnegative unordered physical short-arc coefficients. -/
theorem lintegral_canonicalSubperiodArcDensity_expScore_eq_coefficients (b : Box) (v : Interaction)
    (T : Temperature) (α : Icc (0 : ℝ) 1) (r : ℝ) (hr : 0 < r) (hShort : r < T.val⁻¹ / 2)
    {F : ConfigurationPath 1 b.side → ℝ} (hF : Measurable F) (hF₀ : ∀ ω, 0 ≤ F ω) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b F ω))
      ∂(freePathLaw b.particles b.side r).withDensity (canonicalSubperiodArcDensity b v T r)) =
      ∑ k ∈ Finset.range (b.particles + 1), canonicalNativeColdUnorderedScoreCoefficient b v T α r hr hShort k F := by
  let W := fun ω : ConfigurationPath 1 b.side ↦ ENNReal.ofReal (Real.exp (F ω) - 1)
  have hW : Measurable W := (hF.exp.sub_const 1).ennreal_ofReal
  have hA := measurable_canonicalMarkedColdArm b T r hr hShort false
  have hM := (measurable_canonicalColdArcTotalScore b hF).exp.ennreal_ofReal
  rw [lintegral_canonicalSubperiodArcDensity_eq_marked b v T α r hr hShort hM]
  have hEq (ω : ConfigurationPath b.particles b.side) :
      ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b F ω)) =
      ∑ k ∈ Finset.range (b.particles + 1),
        ∑ s ∈ (Finset.univ : Finset (Fin b.particles)).powersetCard k,
          ∏ i ∈ s, W (MarkedSegment.singleSegment ω i) := by
    unfold canonicalColdArcTotalScore
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)]
    calc
      _ = ∏ i, (1 + W (MarkedSegment.singleSegment ω i)) := by
        apply Finset.prod_congr rfl
        intro i _
        dsimp only [W]
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr (Real.one_le_exp (hF₀ _)))]
        congr 1
        ring
      _ = _ := by
        simpa only [Fintype.card_fin] using
          (MarkedSegment.sum_unorderedWeight_eq_prod (fun i : Fin b.particles ↦ W (MarkedSegment.singleSegment ω i))).symm
  simp_rw [hEq]
  rw [lintegral_finsetSum]
  · rfl
  · intro k hk
    refine Finset.measurable_fun_sum _ (fun J _ ↦ Finset.measurable_fun_prod _ (fun i _ ↦ ?_))
    exact hW.comp ((continuous_restrictConfigurationPath b (fun _ : Fin 1 ↦ i)).measurable.comp hA)

/-- The geometric degree bound gives the Laplace exponent plus `log 2`. -/
theorem lintegral_canonicalSubperiodArcDensity_expScore_le_of_geometricCoefficients (b : Box) (v : Interaction)
    (T : Temperature) (α : Icc (0 : ℝ) 1) (r : ℝ) (hr : 0 < r) (hShort : r < T.val⁻¹ / 2)
    {F : ConfigurationPath 1 b.side → ℝ} (hF : Measurable F) (hF₀ : ∀ ω, 0 ≤ F ω) (Y : ℝ)
    (hCoeff : ∀ k ≤ b.particles, canonicalNativeColdUnorderedScoreCoefficient b v T α r hr hShort k F ≤
      ((2 : ℝ≥0∞)⁻¹) ^ k * ENNReal.ofReal (Real.exp Y)) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b F ω))
      ∂(freePathLaw b.particles b.side r).withDensity (canonicalSubperiodArcDensity b v T r)) ≤
        ENNReal.ofReal (Real.exp (Y + Real.log 2)) := by
  rw [lintegral_canonicalSubperiodArcDensity_expScore_eq_coefficients b v T α r hr hShort hF hF₀]
  calc
    _ ≤ ∑ k ∈ Finset.range (b.particles + 1), ((2 : ℝ≥0∞)⁻¹) ^ k * ENNReal.ofReal (Real.exp Y) :=
      Finset.sum_le_sum (fun k hk ↦ hCoeff k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    _ ≤ ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ k * ENNReal.ofReal (Real.exp Y) := ENNReal.sum_le_tsum _
    _ = _ := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_mul (Real.exp_nonneg _)]
      rw [show (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ = ENNReal.ofReal 2 by norm_num, mul_comm]


/-- A singleton bridge majorant controls each nonnegative score
coefficient after dropping interactions with the selected labels during
the observation interval. -/
theorem canonicalNativeColdUnorderedScoreCoefficient_le_endpointMajorant
    (b : Box) (m k : ℕ) (v : Interaction) (T : Temperature) (α : Icc (0 : ℝ) 1)
    (r : ℝ) (hr : 0 < r) (hShort : r < T.val⁻¹ / 2)
    {F : ConfigurationPath 1 b.side → ℝ} (hF : Measurable F)
    (U : LabelledEndpoints (b.withParticles 1) → ℝ≥0∞)
    (hU : ∀ p, bridgeEndpointKernel (b.withParticles 1) r
      (fun ω ↦ ENNReal.ofReal (Real.exp (F ω) - 1)) p ≤ U p) :
    let B := b.withParticles (m + k)
    let z := (ENNReal.ofReal (interactionPartitionFunction B v T))⁻¹
    canonicalNativeColdUnorderedScoreCoefficient B v T α r hr hShort k F ≤
      (k.factorial : ℝ≥0∞)⁻¹ * (((B.particles.descFactorial k : ℝ≥0∞) * z) * ∫⁻ p,
        canonicalSubperiodRemovedArcKernel b m k v r (T.val⁻¹ - r) p *
          (∏ i, U (coldSingletonEndpoint (b.withParticles k) p i)) ∂EndpointVolume (b.withParticles k)) :=
  lintegral_canonicalMarkedSubperiodUnorderedWeight_le_endpointMajorant b m k v T α r hr hShort
    (hF.exp.sub_const 1).ennreal_ofReal U hU

/-- The interaction's own short-arc Laplace estimate controls the
selected side of the actual terminal lift. -/
theorem measure_canonicalNativeSubperiodOutwardScore_ge_le
    (b : Box) (v : Interaction) (T : Temperature) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2) (s : Fin 2)
    {F : ConfigurationPath 1 b.side → ℝ} (hF : Measurable F) {x Y : ℝ}
    (hMoment : (∫⁻ ω, ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b F ω))
      ∂(freePathLaw b.particles b.side r).withDensity (canonicalSubperiodArcDensity b v T r)) ≤
        ENNReal.ofReal (Real.exp Y)) :
    canonicalSubperiodLiftedMeasure b v T l hr
      {p | x ≤ canonicalColdArcTotalScore b F (canonicalSubperiodOutwardArmPath b r s p)} ≤
        ENNReal.ofReal (Real.exp (Y - x)) := by
  let W : ConfigurationPath b.particles b.side → ℝ≥0∞ :=
    fun ω ↦ ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b F ω))
  have hW : Measurable W := (measurable_canonicalColdArcTotalScore b hF).exp.ennreal_ofReal
  have hSym (σ : Equiv.Perm (Fin b.particles)) (ω : ConfigurationPath b.particles b.side) :
      W (relabelPath b σ ω) = W ω := by simp only [W, canonicalColdArcTotalScore_relabel]
  apply measure_exp_score_ge_le _
    ((measurable_canonicalColdArcTotalScore b hF).comp (measurable_canonicalSubperiodOutwardArmPath b r s))
  exact (lintegral_canonicalSubperiodLiftedMeasure_outwardArmPath_eq_nativeColdArcDensity
    b v T hl hr ht s hW hSym).le.trans hMoment

end
end BoseEinstein
