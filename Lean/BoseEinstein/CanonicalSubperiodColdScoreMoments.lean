import BoseEinstein.CanonicalSubperiodColdSiteTails
import BoseEinstein.CanonicalMarkedColdHeatAffine

/-! # Exact factorial input to the cold site Laplace bound -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

noncomputable section

/-- The short-arc integral expressed in the marked loop sample used by
the unordered endpoint and heat-affine coefficient bounds. -/
theorem lintegral_canonicalColdArcDensity_eq_marked (b : Box) (a : {a : ℝ // 0 < a})
    (T : Temperature) (α : Icc (0 : ℝ) 1) (r : ℝ) (hr : 0 < r) (hShort : r < T.val⁻¹ / 2)
    {f : ConfigurationPath b.particles b.side → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, f ω ∂(freePathLaw b.particles b.side r).withDensity (canonicalColdArcDensity b a T r)) =
      ∫⁻ p, f (canonicalMarkedColdArm b T r hr hShort false p)
        ∂canonicalMarkedLoopMeasure b (.hardSphere a) T α := by
  let P := configurationPrefix b.particles b.side (canonicalColdArmClock T r hr hShort)
  have hP : Measurable P := (configurationPrefix_continuous b.particles b.side _).measurable
  rw [← map_canonicalHalfPathMeasure_coldPrefix_eq_withDensity b a T r hr hShort,
    lintegral_map hf hP, ← map_canonicalMarkedLoopMeasure_firstHalf b (.hardSphere a) T α]
  have hFP : Measurable (fun ω ↦ f (P ω)) := hf.comp hP
  rw [lintegral_map hFP (measurable_canonicalMarkedFirstHalf b T)]
  rfl

/-- The physical degree-`k` coefficient in the positive Laplace expansion. -/
def canonicalColdUnorderedScoreCoefficient (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)
    (α : Icc (0 : ℝ) 1) (r : ℝ) (hr : 0 < r) (hShort : r < T.val⁻¹ / 2) (k : ℕ)
    (F : ConfigurationPath 1 b.side → ℝ) : ℝ≥0∞ :=
  ∫⁻ p, ∑ J ∈ (Finset.univ : Finset (Fin b.particles)).powersetCard k,
    ∏ i ∈ J, ENNReal.ofReal (Real.exp (F (MarkedSegment.singleSegment (canonicalMarkedColdArm b T r hr hShort false p) i)) - 1)
    ∂canonicalMarkedLoopMeasure b (.hardSphere a) T α

set_option maxHeartbeats 1500000 in
/-- The cold one-side Laplace moment is exactly the finite sum of the
nonnegative unordered physical short-arc coefficients. -/
theorem lintegral_canonicalColdArcDensity_expScore_eq_coefficients (b : Box) (a : {a : ℝ // 0 < a})
    (T : Temperature) (α : Icc (0 : ℝ) 1) (r : ℝ) (hr : 0 < r) (hShort : r < T.val⁻¹ / 2)
    {F : ConfigurationPath 1 b.side → ℝ} (hF : Measurable F) (hF₀ : ∀ ω, 0 ≤ F ω) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b F ω))
      ∂(freePathLaw b.particles b.side r).withDensity (canonicalColdArcDensity b a T r)) =
      ∑ k ∈ Finset.range (b.particles + 1), canonicalColdUnorderedScoreCoefficient b a T α r hr hShort k F := by
  let W := fun ω : ConfigurationPath 1 b.side ↦ ENNReal.ofReal (Real.exp (F ω) - 1)
  have hW : Measurable W := (hF.exp.sub_const 1).ennreal_ofReal
  have hA := measurable_canonicalMarkedColdArm b T r hr hShort false
  have hM := (measurable_canonicalColdArcTotalScore b hF).exp.ennreal_ofReal
  rw [lintegral_canonicalColdArcDensity_eq_marked b a T α r hr hShort hM]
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

/-- The precise degree in the physical Laplace expansion is bounded by
the normal and compressed anti-normal Gibbs heat moments. -/
theorem exists_canonicalColdUnorderedScoreCoefficient_le_affineHeatMoment
    (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a}) (T : Temperature) (α : Icc (0 : ℝ) 1)
    (r : ℝ) (hr : 0 < r) (hShort : r < T.val⁻¹ / 2)
    {F : ConfigurationPath 1 b.side → ℝ} (hF : Measurable F) (q : ℝ≥0∞)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    (hU : ∀ p, bridgeEndpointKernel (b.withParticles 1) r (fun ω ↦ ENNReal.ofReal (Real.exp (F ω) - 1)) p ≤
      q * coldSingletonLocalizedHeatTest b h ψ p)
    (hA : 0 < partitionFunction (hardSphereEigenenergy (b.withParticles m) a) T)
    (hB : 0 < partitionFunction (hardSphereEigenenergy (b.withParticles (m + k)) a) T) :
    ∃ g : Torus b.side → ColdTorusL2 b.side,
      (∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ)) ∧
      canonicalColdUnorderedScoreCoefficient (b.withParticles (m + k)) a T α r hr hShort k F ≤
        (k.factorial : ℝ≥0∞)⁻¹ * q ^ k *
          ∫⁻ z : Configuration (b.withParticles k),
            ENNReal.ofReal (coldSmearedProductAffineMoment b m k a T r (fun i ↦ g (z i))) :=
  exists_lintegral_canonicalMarkedColdUnorderedWeight_le_affineHeatMoment b m k a T α r hr hShort
    (hF.exp.sub_const 1).ennreal_ofReal q hh hψ hψB hU hA hB

/-- The geometric degree bound gives the Laplace exponent plus `log 2`. -/
theorem lintegral_canonicalColdArcDensity_expScore_le_of_geometricCoefficients (b : Box) (a : {a : ℝ // 0 < a})
    (T : Temperature) (α : Icc (0 : ℝ) 1) (r : ℝ) (hr : 0 < r) (hShort : r < T.val⁻¹ / 2)
    {F : ConfigurationPath 1 b.side → ℝ} (hF : Measurable F) (hF₀ : ∀ ω, 0 ≤ F ω) (Y : ℝ)
    (hCoeff : ∀ k ≤ b.particles, canonicalColdUnorderedScoreCoefficient b a T α r hr hShort k F ≤
      ((2 : ℝ≥0∞)⁻¹) ^ k * ENNReal.ofReal (Real.exp Y)) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b F ω))
      ∂(freePathLaw b.particles b.side r).withDensity (canonicalColdArcDensity b a T r)) ≤
        ENNReal.ofReal (Real.exp (Y + Real.log 2)) := by
  rw [lintegral_canonicalColdArcDensity_expScore_eq_coefficients b a T α r hr hShort hF hF₀]
  calc
    _ ≤ ∑ k ∈ Finset.range (b.particles + 1), ((2 : ℝ≥0∞)⁻¹) ^ k * ENNReal.ofReal (Real.exp Y) :=
      Finset.sum_le_sum (fun k hk ↦ hCoeff k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    _ ≤ ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ k * ENNReal.ofReal (Real.exp Y) := ENNReal.sum_le_tsum _
    _ = _ := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_mul (Real.exp_nonneg _)]
      rw [show (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ = ENNReal.ofReal 2 by norm_num, mul_comm]

set_option maxHeartbeats 2000000 in
/-- At fixed temperature the established half-path factorial bound
discharges the physical cold Laplace premise. The free expectation is
at the physical short-arm duration. -/
theorem lintegral_canonicalColdArcDensity_expScore_le_of_halfDomination
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) (α : Icc (0 : ℝ) 1)
    (r : ℝ) (hr : 0 < r) (hShort : r < T.val⁻¹ / 2) (C : ℝ≥0∞)
    {F : ConfigurationPath 1 b.side → ℝ} (hF : Measurable F) (hF₀ : ∀ ω, 0 ≤ F ω)
    (hDom : ∀ k, canonicalHalfFactorialPathMeasure b (.hardSphere a) T k ≤
      C ^ k • freePathLaw k b.side (T.val⁻¹ / 2)) {Y : ℝ} (hY : 0 ≤ Y)
    (hBound : C * (∫⁻ ω, ENNReal.ofReal (Real.exp (F ω) - 1) ∂freePathLaw 1 b.side r) ≤ ENNReal.ofReal Y) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b F ω))
      ∂(freePathLaw b.particles b.side r).withDensity (canonicalColdArcDensity b a T r)) ≤
        ENNReal.ofReal (Real.exp Y) := by
  let P := configurationPrefix 1 b.side (canonicalColdArmClock T r hr hShort)
  let A := C * ∫⁻ ω, ENNReal.ofReal (Real.exp (F ω) - 1) ∂freePathLaw 1 b.side r
  have hP := measurePreserving_canonicalColdPrefix_freePathLaw 1 b.side T r hr hShort
  have hEq : (∫⁻ ω, ENNReal.ofReal (Real.exp ((F ∘ P) ω) - 1) ∂freePathLaw 1 b.side (T.val⁻¹ / 2)) =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (F ω) - 1) ∂freePathLaw 1 b.side r :=
    hP.lintegral_comp ((hF.exp.sub_const 1).ennreal_ofReal)
  have hFin : C * (∫⁻ ω, ENNReal.ofReal (Real.exp ((F ∘ P) ω) - 1)
      ∂freePathLaw 1 b.side (T.val⁻¹ / 2)) ≠ ∞ := by
    rw [hEq]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBound
  have h := lintegral_canonicalMarkedHalfPath_expSum_le b (.hardSphere a) T α C (hF.comp hP.measurable)
    (fun ω ↦ hF₀ _) hDom hFin
  rw [hEq] at h
  have hL : (∫⁻ p, ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b F (canonicalMarkedColdArm b T r hr hShort false p)))
      ∂canonicalMarkedLoopMeasure b (.hardSphere a) T α) ≤ ENNReal.ofReal (Real.exp A.toReal) := h
  rw [lintegral_canonicalColdArcDensity_eq_marked b a T α r hr hShort
    (measurable_canonicalColdArcTotalScore b hF).exp.ennreal_ofReal]
  exact hL.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (ENNReal.toReal_le_of_le_ofReal hY hBound)))

end
end BoseEinstein
