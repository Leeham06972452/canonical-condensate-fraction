import BoseEinstein.MarkedSegmentCanonicalDominationCombinatorics
import BoseEinstein.HardSphereFactorialDomination

/-!
# Integrating disjoint half-period segments in the canonical law

The half-period factorial domination applies to an arbitrary nonnegative
measurable weight on a segment. The product of the selected weights is
integrated against an independent free path for each of its distinct
labels. This supplies both the individual unordered coefficients and their
generating bound at dilute hard-sphere density.
-/

namespace BoseEinstein.MarkedSegment

open MeasureTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The single-particle segment as a one-label configuration path. -/
abbrev singleSegment {n : ℕ} {L : Length} (ω : ConfigurationPath n L) (i : Fin n) :
    ConfigurationPath 1 L :=
  restrictConfigurationPath (⟨n, L⟩ : Box) (fun _ ↦ i) ω

private theorem measurable_singleSegment {n : ℕ} {L : Length} (i : Fin n) :
    Measurable (fun ω : ConfigurationPath n L ↦ singleSegment ω i) :=
  (continuous_restrictConfigurationPath (⟨n, L⟩ : Box) (fun _ : Fin 1 ↦ i)).measurable

private theorem singleSegment_restrict {n k : ℕ} {L : Length}
    (ω : ConfigurationPath n L) (e : Fin k → Fin n) (j : Fin k) :
    singleSegment (restrictConfigurationPath (⟨n, L⟩ : Box) e ω) j =
      singleSegment ω (e j) := rfl

private theorem measurable_segmentWeightProduct {n : ℕ} {L : Length}
    {w : ConfigurationPath 1 L → ℝ≥0∞} (hw : Measurable w) :
    Measurable (fun ω : ConfigurationPath n L ↦ ∏ j, w (singleSegment ω j)) :=
  Finset.measurable_fun_prod _ fun j _ ↦ hw.comp (measurable_singleSegment j)

private theorem lintegral_free_segmentWeightProduct {L : Length} (t : ℝ)
    {w : ConfigurationPath 1 L → ℝ≥0∞} (hw : Measurable w) (k : ℕ) :
    (∫⁻ ω, ∏ j, w (singleSegment ω j) ∂freePathLaw k L t) =
      (∫⁻ ω, w ω ∂freePathLaw 1 L t) ^ k := by
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, lintegral_const,
      freePathLaw, Measure.map_apply (freeTrajectory_continuous 0 L t).measurable MeasurableSet.univ,
      Set.preimage_univ, one_mul]
    rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul, volume_pi,
      Measure.pi_empty_univ]
  | succ k ih =>
    have hP := joinConfigurationPath_preserving k 1 L t
    have hL (p : ConfigurationPath k L × ConfigurationPath 1 L) (j : Fin k) :
        singleSegment (joinConfigurationPath k 1 L p) j.castSucc = singleSegment p.1 j := by
      apply ContinuousMap.ext
      intro s
      funext i
      change joinConfiguration k 1 L (p.1 s, p.2 s) (Fin.castAdd 1 j) = p.1 s j
      simp [joinConfiguration]
    have hR (p : ConfigurationPath k L × ConfigurationPath 1 L) :
        singleSegment (joinConfigurationPath k 1 L p) (Fin.last k) = p.2 := by
      apply ContinuousMap.ext
      intro s
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change joinConfiguration k 1 L (p.1 s, p.2 s) (Fin.natAdd k 0) = p.2 s 0
      simp [joinConfiguration]
    calc
      _ = ∫⁻ p, (∏ j, w (singleSegment p.1 j)) * w p.2
          ∂(freePathLaw k L t).prod (freePathLaw 1 L t) := by
        rw [← hP.map_eq, lintegral_map (measurable_segmentWeightProduct hw) hP.measurable]
        apply lintegral_congr
        intro p
        rw [Fin.prod_univ_castSucc, hR]
        simp only [hL]
      _ = _ := by
        rw [lintegral_prod_mul (measurable_segmentWeightProduct hw).aemeasurable hw.aemeasurable,
          ih, pow_succ]

/-- Factorial integration is exactly the expectation of the ordered
products tested on tuples of distinct particle labels. -/
theorem lintegral_canonicalHalfFactorialPathMeasure_segmentWeightProduct
    (b : Box) (v : Interaction) (T : Temperature) (k : ℕ)
    {w : ConfigurationPath 1 b.side → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ ω, (∏ j, w (singleSegment ω j)) ∂canonicalHalfFactorialPathMeasure b v T k) =
      ∫⁻ ω, (∑ e : Fin k ↪ Fin b.particles, ∏ j, w (singleSegment ω (e j)))
        ∂canonicalHalfPathMeasure b v T := by
  rw [canonicalHalfFactorialPathMeasure, lintegral_finsetSum_measure]
  have hG (e : Fin k ↪ Fin b.particles) : Measurable (fun ω : ConfigurationPath b.particles b.side ↦
      ∏ j, w (singleSegment ω (e j))) := Finset.measurable_fun_prod _
    (fun j _ ↦ hw.comp (measurable_singleSegment (e j)))
  rw [lintegral_finsetSum _ (fun e _ ↦ hG e)]
  apply Finset.sum_congr rfl
  intro e _
  rw [lintegral_map (measurable_segmentWeightProduct hw)
    (continuous_restrictConfigurationPath b e).measurable]
  apply lintegral_congr
  intro ω
  exact Finset.prod_congr rfl fun j _ ↦ congrArg w (singleSegment_restrict ω e j)

/-- If the canonical factorial law costs at most `C` times a free path
per selected label, the unordered coefficient is bounded by the free
one-segment mass to the `k`th power, divided by `k!`. -/
theorem lintegral_unorderedCanonicalHalfSegmentWeight_le
    (b : Box) (v : Interaction) (T : Temperature) {C : ℝ≥0∞} (k : ℕ)
    {w : ConfigurationPath 1 b.side → ℝ≥0∞} (hw : Measurable w)
    (hDom : canonicalHalfFactorialPathMeasure b v T k ≤
      C ^ k • freePathLaw k b.side (T.val⁻¹ / 2)) :
    (∫⁻ ω, (∑ s ∈ (Finset.univ : Finset (Fin b.particles)).powersetCard k,
      ∏ i ∈ s, w (singleSegment ω i)) ∂canonicalHalfPathMeasure b v T) ≤
      (C * ∫⁻ ω, w ω ∂freePathLaw 1 b.side (T.val⁻¹ / 2)) ^ k / (k.factorial : ℝ≥0∞) := by
  simp_rw [sum_unorderedWeight_eq_factorial]
  have hM : Measurable (fun ω : ConfigurationPath b.particles b.side ↦
      ∑ e : Fin k ↪ Fin b.particles, ∏ j, w (singleSegment ω (e j))) :=
    Finset.measurable_fun_sum _ fun e _ ↦ Finset.measurable_fun_prod _
      fun j _ ↦ hw.comp (measurable_singleSegment (e j))
  rw [lintegral_const_mul _ hM, ← lintegral_canonicalHalfFactorialPathMeasure_segmentWeightProduct b v T k hw]
  calc
    _ ≤ (k.factorial : ℝ≥0∞)⁻¹ * ∫⁻ ω, (∏ j, w (singleSegment ω j))
        ∂(C ^ k • freePathLaw k b.side (T.val⁻¹ / 2)) :=
      mul_le_mul' le_rfl (lintegral_mono' hDom le_rfl)
    _ = _ := by
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_free_segmentWeightProduct _ hw, ← mul_pow]
      exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm

/-- The quantitative unordered coefficient estimate, with one common
constant for every box, every collection size and every measurable
single-particle weight in the dilute hard-sphere law. -/
theorem exists_uniform_unorderedCanonicalHardSphereHalfSegmentWeight_le
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D : ℝ}
    (hD : 0 < D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Box), 20 * a.val ≤ b.side.val → 1 ≤ b.side.val →
      (b.particles : ℝ) ≤ D * b.volume → ∀ (k : ℕ)
      (w : ConfigurationPath 1 b.side → ℝ≥0∞), Measurable w →
      (∫⁻ ω, (∑ s ∈ (Finset.univ : Finset (Fin b.particles)).powersetCard k,
        ∏ i ∈ s, w (singleSegment ω i)) ∂canonicalHalfPathMeasure b (.hardSphere a) T) ≤
        (ENNReal.ofReal C * ∫⁻ ω, w ω ∂freePathLaw 1 b.side (T.val⁻¹ / 2)) ^ k /
          (k.factorial : ℝ≥0∞) := by
  obtain ⟨C, hC, hDom⟩ := exists_uniform_hardSphereHalfFactorialDomination a T hD hDilute
  exact ⟨C, hC, fun b hSide hL hN k w hw ↦
    lintegral_unorderedCanonicalHalfSegmentWeight_le b (.hardSphere a) T k hw
      (hDom b hSide hL hN k)⟩

private theorem tsum_segmentWeightFactorial (A : ℝ≥0∞) (hA : A ≠ ∞) :
    (∑' k : ℕ, A ^ k / (k.factorial : ℝ≥0∞)) = ENNReal.ofReal (Real.exp A.toReal) := by
  have hterm (k : ℕ) : A ^ k / (k.factorial : ℝ≥0∞) =
      ENNReal.ofReal (A.toReal ^ k / (k.factorial : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hA, ENNReal.ofReal_natCast]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    (Real.summable_pow_div_factorial A.toReal), Real.exp_eq_exp_ℝ]
  exact congrArg ENNReal.ofReal (NormedSpace.expSeries_div_hasSum_exp A.toReal).tsum_eq

/-- If `U` majorizes the weighted bridge and includes twice the cost per
retained label, its total endpoint mass supplies the common exponent in
the unordered estimate, with a factor `2⁻¹` per marked path. -/
theorem lintegral_unorderedCanonicalHalfSegmentWeight_le_bridgeMajorant
    (b : Box) (v : Interaction) (T : Temperature) {C : ℝ≥0∞} (k : ℕ)
    {w : ConfigurationPath 1 b.side → ℝ≥0∞} (hw : Measurable w)
    (hDom : canonicalHalfFactorialPathMeasure b v T k ≤
      C ^ k • freePathLaw k b.side (T.val⁻¹ / 2))
    {U : LabelledEndpoints (b.withParticles 1) → ℝ≥0∞}
    (hU : (∫⁻ p, U p ∂EndpointVolume (b.withParticles 1)) ≠ ∞)
    (hMajorant : ∀ p, 2 * C * bridgeEndpointKernel (b.withParticles 1) (T.val⁻¹ / 2) w p ≤ U p) :
    (∫⁻ ω, (∑ s ∈ (Finset.univ : Finset (Fin b.particles)).powersetCard k,
      ∏ i ∈ s, w (singleSegment ω i)) ∂canonicalHalfPathMeasure b v T) ≤
      (2 : ℝ≥0∞)⁻¹ ^ k * ENNReal.ofReal (Real.exp
        (∫⁻ p, U p ∂EndpointVolume (b.withParticles 1)).toReal) := by
  let t := T.val⁻¹ / 2
  let A := ∫⁻ p, U p ∂EndpointVolume (b.withParticles 1)
  let M := C * ∫⁻ ω, w ω ∂freePathLaw 1 b.side t
  have hMass : M ≤ (2 : ℝ≥0∞)⁻¹ * A := by
    have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
    have hEndpoints : (∫⁻ ω, w ω ∂freePathLaw 1 b.side t) =
        ∫⁻ p, bridgeEndpointKernel (b.withParticles 1) t w p ∂EndpointVolume (b.withParticles 1) := by
      simpa only [mul_one] using lintegral_freePath_weightedEndpoints (b.withParticles 1) ht hw
        (f := fun _ ↦ 1) measurable_const
    have hIntegral : 2 * M ≤ A := by
      change 2 * (C * ∫⁻ ω, w ω ∂freePathLaw 1 b.side t) ≤ A
      rw [hEndpoints, ← mul_assoc, ← lintegral_const_mul _ (measurable_bridgeEndpointKernel _ _ hw)]
      exact lintegral_mono hMajorant
    calc
      M = (2 : ℝ≥0∞)⁻¹ * (2 * M) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ _ := mul_le_mul' le_rfl hIntegral
  have hTerm : A ^ k / (k.factorial : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp A.toReal) := by
    rw [← tsum_segmentWeightFactorial A hU]
    exact ENNReal.le_tsum (f := fun j : ℕ ↦ A ^ j / (j.factorial : ℝ≥0∞)) k
  calc
    _ ≤ M ^ k / (k.factorial : ℝ≥0∞) :=
      lintegral_unorderedCanonicalHalfSegmentWeight_le b v T k hw hDom
    _ ≤ ((2 : ℝ≥0∞)⁻¹ * A) ^ k / (k.factorial : ℝ≥0∞) :=
      ENNReal.div_le_div (pow_le_pow_left' hMass k) le_rfl
    _ = (2 : ℝ≥0∞)⁻¹ ^ k * (A ^ k / (k.factorial : ℝ≥0∞)) := by
      rw [mul_pow]
      exact mul_div_assoc _ _ _
    _ ≤ _ := mul_le_mul' le_rfl hTerm

end
end BoseEinstein.MarkedSegment
