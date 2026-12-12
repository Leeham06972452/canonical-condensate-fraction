import BoseEinstein.ColdGraphBoundedInteraction
import BoseEinstein.ColdNativeUpperSiteAssembly

/-! The physical warm half-period coefficients in the native removed-arc kernel. -/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private measurable_segmentWeightProduct from BoseEinstein.MarkedSegmentCanonicalDomination

noncomputable section

private theorem canonicalWarmHalfPathDensity_eq (b : Box) (v : Interaction) (T : Temperature) :
    let t := T.val⁻¹ / 2
    (freePathLaw b.particles b.side t).withDensity (canonicalHalfPathDensity b v T) =
      (freePathLaw b.particles b.side t).withDensity (canonicalSubperiodArcDensity b v T t) := by
  intro t
  let μ := freePathLaw b.particles b.side t
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hEnd : μ.map (pathEndpoints b) ≪ EndpointVolume b := by
    have h := weightedEndpointLaw_eq_withDensity b ht (w := fun _ ↦ 1) measurable_const
    rw [withDensity_const, one_smul] at h
    change (freePathLaw b.particles b.side t).map (pathEndpoints b) ≪ _
    rw [h]
    exact withDensity_absolutelyContinuous _ _
  have hSym := ae_of_ae_map (measurable_pathEndpoints b).aemeasurable
    (hEnd.ae_le (symmetrizedHeatKernel_symmetric_ae b v ht))
  apply withDensity_congr_ae
  filter_upwards [hSym] with ω hω
  have hTime : T.val⁻¹ - t = t := by dsimp only [t]; ring
  simp only [canonicalHalfPathDensity, canonicalSubperiodArcDensity, hTime]
  rw [hω]
  rfl

/-- The normalized ordered factorial moment of physical short arcs is
bounded by the free observed paths tested against the explicit removed-arc
kernel with complementary duration `β-s`. -/
theorem lintegral_canonicalWarmHalfFactorialPathMeasure_le_removedArcKernel
    (b : Box) (m k : ℕ) (v : Interaction) (T : Temperature)
    {f : ConfigurationPath k b.side → ℝ≥0∞} (hf : Measurable f) :
    let s := T.val⁻¹ / 2
    let B := b.withParticles (m + k)
    let z := (ENNReal.ofReal (interactionPartitionFunction B v T))⁻¹
    (∫⁻ η, f η ∂canonicalHalfFactorialPathMeasure B v T k) ≤
      ((B.particles.descFactorial k : ℝ≥0∞) * z) * ∫⁻ η,
        canonicalSubperiodRemovedArcKernel b m k v s (T.val⁻¹ - s) (pathEndpoints (b.withParticles k) η) * f η
          ∂freePathLaw k b.side s := by
  intro s B z
  have hs : 0 < s := div_pos (inv_pos.mpr T.property) (by norm_num)
  let A := b.withParticles m
  let C := b.withParticles k

  let rest := T.val⁻¹ - s
  let I : Fin m ↪ Fin B.particles := ⟨Fin.castAdd k, fun _ _ h ↦ Fin.ext (congrArg (fun i : Fin (m + k) ↦ i.val) h)⟩
  let J : Fin k ↪ Fin B.particles := ⟨Fin.natAdd m, Fin.natAdd_injective k m⟩
  let F := joinConfigurationPath m k b.side
  let E (p : LabelledEndpoints A) (q : LabelledEndpoints C) : LabelledEndpoints B :=
    (joinConfiguration m k b.side (p.2, q.2), joinConfiguration m k b.side (p.1, q.1))
  let H (p : LabelledEndpoints B) := ENNReal.ofReal (symmetrizedHeatKernel B v rest p)
  let g (ω : ConfigurationPath B.particles B.side) := f (restrictConfigurationPath B J ω)
  let μ := freePathLaw m b.side s
  let ν := freePathLaw k b.side s
  let μB := freePathLaw B.particles B.side s
  let n := (B.particles.descFactorial k : ℝ≥0∞)
  let w (ω : ConfigurationPath B.particles B.side) :=
    (interactionPathWeight A v s (restrictConfigurationPath B I ω) * H (ω 1, ω 0)) * g ω
  have hH : Measurable H := (measurable_symmetrizedHeatKernel B v rest).ennreal_ofReal
  have hR := (continuous_restrictConfigurationPath B J).measurable
  have hg : Measurable g := hf.comp hR
  have hW : Measurable w := ((((measurable_interactionPathWeight A v s).comp
    (continuous_restrictConfigurationPath B I).measurable).mul (hH.comp
      ((continuous_eval_const (1 : Time)).measurable.prodMk (continuous_eval_const (0 : Time)).measurable))).mul hg)
  have hPhysical : canonicalHalfFactorialPathMeasure B v T k =
      n • (μB.withDensity (canonicalSubperiodArcDensity B v T s)).map (restrictConfigurationPath B J) := by
    rw [canonicalHalfFactorialPathMeasure_eq_descFactorial_smul B v T J,
      canonicalHalfPathMeasure_eq_withDensity, canonicalWarmHalfPathDensity_eq]
  have hJoined : MeasurePreserving F (μ.prod ν) μB := joinConfigurationPath_preserving m k b.side s
  have hLeft (p : ConfigurationPath m b.side × ConfigurationPath k b.side) :
      restrictConfigurationPath B I (F p) = p.1 := by
    apply ContinuousMap.ext
    intro t
    funext i
    change Fin.addCases (p.1 t) (p.2 t) (Fin.castAdd k i) = p.1 t i
    exact Fin.addCases_left i
  have hRight (p : ConfigurationPath m b.side × ConfigurationPath k b.side) :
      restrictConfigurationPath B J (F p) = p.2 := by
    apply ContinuousMap.ext
    intro t
    funext i
    change Fin.addCases (p.1 t) (p.2 t) (Fin.natAdd m i) = p.2 t i
    exact Fin.addCases_right i
  have hSplitWeight (p : ConfigurationPath m b.side × ConfigurationPath k b.side) :
      w (F p) = (interactionPathWeight A v s p.1 * H (E (pathEndpoints A p.1) (pathEndpoints C p.2))) * f p.2 := by
    unfold w g
    rw [hLeft, hRight]
    rfl
  rw [hPhysical, lintegral_smul_measure, lintegral_map hf hR]
  change n * (∫⁻ ω, g ω ∂μB.withDensity (canonicalSubperiodArcDensity B v T s)) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_canonicalSubperiodArcDensity B v T s) hg]
  calc
    _ ≤ n * ∫⁻ ω, z * w ω ∂μB := by
      apply mul_le_mul' le_rfl
      apply lintegral_mono
      intro ω
      have hDrop := interactionPathWeight_le_restrict B v hs.le I ω
      simpa only [Pi.mul_apply, canonicalSubperiodArcDensity, w, z, H, mul_assoc] using
        (mul_le_mul' (le_rfl (a := z)) (mul_le_mul' hDrop (le_rfl (a := H (ω 1, ω 0) * g ω))))
    _ = (n * z) * ∫⁻ p, w (F p) ∂μ.prod ν := by
      rw [lintegral_const_mul _ hW, hJoined.lintegral_comp hW, mul_assoc]
    _ = _ := by
      congr 1
      have hProd := lintegral_prod_symm' (μ := μ) (ν := ν) (fun p ↦ w (F p))
        (show Measurable (fun p ↦ w (F p)) from hW.comp hJoined.measurable)
      rw [hProd]
      apply lintegral_congr
      intro η
      let h (p : LabelledEndpoints A) := H (E p (pathEndpoints C η))
      have hJoin := (joinConfiguration_continuous m k b.side).measurable
      have hMeas : Measurable h := hH.comp
        ((hJoin.comp (measurable_snd.prodMk measurable_const)).prodMk
          (hJoin.comp (measurable_fst.prodMk measurable_const)))
      have hWeight : Measurable (fun ω : ConfigurationPath m b.side ↦ interactionPathWeight A v s ω * h (pathEndpoints A ω)) :=
        (measurable_interactionPathWeight A v s).mul (hMeas.comp (measurable_pathEndpoints A))
      simp only [hSplitWeight]
      rw [lintegral_mul_const _ hWeight]
      congr 1
      exact lintegral_freePath_weightedEndpoints A hs (measurable_interactionPathWeight A v s) hMeas

/-- After arc removal, any pointwise majorant of the actual weighted
singleton bridge majorizes the full selected endpoint test, with the
canonical normalization and arbitrary unused bath preserved. -/
theorem lintegral_canonicalWarmHalfFactorialPathMeasure_segmentWeight_le_endpointMajorant
    (b : Box) (m k : ℕ) (v : Interaction) (T : Temperature) {w : ConfigurationPath 1 b.side → ℝ≥0∞} (hw : Measurable w)
    (U : LabelledEndpoints (b.withParticles 1) → ℝ≥0∞)
    (hU : ∀ p, bridgeEndpointKernel (b.withParticles 1) (T.val⁻¹ / 2) w p ≤ U p) :
    let s := T.val⁻¹ / 2
    let B := b.withParticles (m + k)
    let z := (ENNReal.ofReal (interactionPartitionFunction B v T))⁻¹
    (∫⁻ η, (∏ i, w (MarkedSegment.singleSegment η i)) ∂canonicalHalfFactorialPathMeasure B v T k) ≤
      ((B.particles.descFactorial k : ℝ≥0∞) * z) * ∫⁻ p,
        canonicalSubperiodRemovedArcKernel b m k v s (T.val⁻¹ - s) p *
          (∏ i, U (coldSingletonEndpoint (b.withParticles k) p i)) ∂EndpointVolume (b.withParticles k) := by
  intro s B z
  have hs : 0 < s := div_pos (inv_pos.mpr T.property) (by norm_num)
  let f := fun η : ConfigurationPath k b.side ↦ ∏ i, w (MarkedSegment.singleSegment η i)
  let K := canonicalSubperiodRemovedArcKernel b m k v s (T.val⁻¹ - s)
  have hK : Measurable K := measurable_canonicalSubperiodRemovedArcKernel b m k v s _
  have hf : Measurable f := measurable_segmentWeightProduct hw
  refine (lintegral_canonicalWarmHalfFactorialPathMeasure_le_removedArcKernel b m k v T hf).trans ?_
  apply mul_le_mul' le_rfl
  calc
    _ = ∫⁻ p, bridgeEndpointKernel (b.withParticles k) s f p * K p ∂EndpointVolume (b.withParticles k) := by
      rw [← lintegral_freePath_weightedEndpoints (b.withParticles k) hs hf hK]
      exact lintegral_congr (fun η ↦ mul_comm _ _)
    _ ≤ _ := by
      apply lintegral_mono
      intro p
      change bridgeEndpointKernel (b.withParticles k) s f p * K p ≤
        K p * (∏ i, U (coldSingletonEndpoint (b.withParticles k) p i))
      rw [mul_comm (K p)]
      apply mul_le_mul' _ le_rfl
      change bridgeEndpointKernel (⟨k, b.side⟩ : Box) s f p ≤ _
      have h := bridgeEndpointKernel_segmentWeightProduct b.side s k hw p
      change bridgeEndpointKernel (⟨k, b.side⟩ : Box) s f p = _ at h
      rw [h]
      exact Finset.prod_le_prod (fun i _ ↦ hU (coldSingletonEndpoint (b.withParticles k) p i))

/-- Unordered selections of physical half paths retain the factor `1/k!`
in the positive endpoint representation. -/
theorem lintegral_canonicalMarkedWarmHalfUnorderedWeight_le_endpointMajorant
    (b : Box) (m k : ℕ) (v : Interaction) (T : Temperature) (α : Icc (0 : ℝ) 1)
    {w : ConfigurationPath 1 b.side → ℝ≥0∞} (hw : Measurable w)
    (U : LabelledEndpoints (b.withParticles 1) → ℝ≥0∞)
    (hU : ∀ p, bridgeEndpointKernel (b.withParticles 1) (T.val⁻¹ / 2) w p ≤ U p) :
    let s := T.val⁻¹ / 2
    let B := b.withParticles (m + k)
    let z := (ENNReal.ofReal (interactionPartitionFunction B v T))⁻¹
    (∫⁻ p, ∑ J ∈ (Finset.univ : Finset (Fin B.particles)).powersetCard k,
        ∏ i ∈ J, w (MarkedSegment.singleSegment (canonicalMarkedFirstHalf B T p) i)
      ∂canonicalMarkedLoopMeasure B v T α) ≤
      (k.factorial : ℝ≥0∞)⁻¹ * (((B.particles.descFactorial k : ℝ≥0∞) * z) * ∫⁻ p,
        canonicalSubperiodRemovedArcKernel b m k v s (T.val⁻¹ - s) p *
          (∏ i, U (coldSingletonEndpoint (b.withParticles k) p i)) ∂EndpointVolume (b.withParticles k)) := by
  intro s B z

  have hM := measurable_canonicalMarkedFirstHalf B T
  have hSplit := MarkedSegment.lintegral_canonicalHalfFactorialPathMeasure_segmentWeightProduct B v T k hw
  have hUnordered (p : CanonicalLoopSample B × (Fin B.particles → Bool)) :
      (∑ J ∈ (Finset.univ : Finset (Fin B.particles)).powersetCard k,
        ∏ i ∈ J, w (MarkedSegment.singleSegment (canonicalMarkedFirstHalf B T p) i)) =
      (k.factorial : ℝ≥0∞)⁻¹ * ∑ e : Fin k ↪ Fin B.particles,
        ∏ j, w (MarkedSegment.singleSegment (canonicalMarkedFirstHalf B T p) (e j)) :=
    MarkedSegment.sum_unorderedWeight_eq_factorial _ k
  have hFun : Measurable (fun ω : ConfigurationPath B.particles b.side ↦
      ∑ e : Fin k ↪ Fin B.particles, ∏ j, w (MarkedSegment.singleSegment ω (e j))) :=
    Finset.measurable_fun_sum _ fun e _ ↦ Finset.measurable_fun_prod _ fun j _ ↦
      hw.comp (continuous_restrictConfigurationPath B (fun _ : Fin 1 ↦ e j)).measurable
  calc
    _ = (k.factorial : ℝ≥0∞)⁻¹ * ∫⁻ p, ∑ e : Fin k ↪ Fin B.particles,
        ∏ j, w (MarkedSegment.singleSegment (canonicalMarkedFirstHalf B T p) (e j))
        ∂canonicalMarkedLoopMeasure B v T α := by
      simp only [hUnordered]
      have hComp : Measurable (fun p ↦ ∑ e : Fin k ↪ Fin B.particles,
          ∏ j, w (MarkedSegment.singleSegment (canonicalMarkedFirstHalf B T p) (e j))) := hFun.comp hM
      exact lintegral_const_mul _ hComp
    _ = (k.factorial : ℝ≥0∞)⁻¹ * ∫⁻ ω, ∑ e : Fin k ↪ Fin B.particles,
        ∏ j, w (MarkedSegment.singleSegment ω (e j)) ∂canonicalHalfPathMeasure B v T := by
      rw [← map_canonicalMarkedLoopMeasure_firstHalf B v T α]
      congr 1
      exact (lintegral_map hFun hM).symm
    _ = (k.factorial : ℝ≥0∞)⁻¹ * ∫⁻ ω, (∏ j, w (MarkedSegment.singleSegment ω j))
        ∂canonicalHalfFactorialPathMeasure B v T k := congrArg (fun r ↦ _ * r) hSplit.symm
    _ ≤ _ := mul_le_mul' le_rfl
      (lintegral_canonicalWarmHalfFactorialPathMeasure_segmentWeight_le_endpointMajorant b m k v T hw U hU)

/-- The physical degree-`k` coefficient in the positive Laplace expansion. -/
def canonicalWarmHalfUnorderedScoreCoefficient (b : Box) (v : Interaction) (T : Temperature)
    (α : Icc (0 : ℝ) 1)  (k : ℕ)
    (F : ConfigurationPath 1 b.side → ℝ) : ℝ≥0∞ :=
  ∫⁻ p, ∑ J ∈ (Finset.univ : Finset (Fin b.particles)).powersetCard k,
    ∏ i ∈ J, ENNReal.ofReal (Real.exp (F (MarkedSegment.singleSegment (canonicalMarkedFirstHalf b T p) i)) - 1)
    ∂canonicalMarkedLoopMeasure b v T α

set_option maxHeartbeats 1500000 in
/-- The one-half Laplace moment is exactly the finite sum of the
nonnegative unordered physical half-path coefficients. -/
theorem lintegral_canonicalMarkedWarmHalf_expScore_eq_coefficients (b : Box) (v : Interaction)
    (T : Temperature) (α : Icc (0 : ℝ) 1) 
    {F : ConfigurationPath 1 b.side → ℝ} (hF : Measurable F) (hF₀ : ∀ ω, 0 ≤ F ω) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b F (canonicalMarkedFirstHalf b T p)))
      ∂canonicalMarkedLoopMeasure b v T α) =
      ∑ k ∈ Finset.range (b.particles + 1), canonicalWarmHalfUnorderedScoreCoefficient b v T α k F := by
  let W := fun ω : ConfigurationPath 1 b.side ↦ ENNReal.ofReal (Real.exp (F ω) - 1)
  have hW : Measurable W := (hF.exp.sub_const 1).ennreal_ofReal
  have hA := measurable_canonicalMarkedFirstHalf b T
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
theorem lintegral_canonicalMarkedWarmHalf_expScore_le_of_geometricCoefficients (b : Box) (v : Interaction)
    (T : Temperature) (α : Icc (0 : ℝ) 1) 
    {F : ConfigurationPath 1 b.side → ℝ} (hF : Measurable F) (hF₀ : ∀ ω, 0 ≤ F ω) (Y : ℝ)
    (hCoeff : ∀ k ≤ b.particles, canonicalWarmHalfUnorderedScoreCoefficient b v T α k F ≤
      ((2 : ℝ≥0∞)⁻¹) ^ k * ENNReal.ofReal (Real.exp Y)) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b F (canonicalMarkedFirstHalf b T p)))
      ∂canonicalMarkedLoopMeasure b v T α) ≤
        ENNReal.ofReal (Real.exp (Y + Real.log 2)) := by
  rw [lintegral_canonicalMarkedWarmHalf_expScore_eq_coefficients b v T α hF hF₀]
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
theorem canonicalWarmHalfUnorderedScoreCoefficient_le_endpointMajorant
    (b : Box) (m k : ℕ) (v : Interaction) (T : Temperature) (α : Icc (0 : ℝ) 1)
    
    {F : ConfigurationPath 1 b.side → ℝ} (hF : Measurable F)
    (U : LabelledEndpoints (b.withParticles 1) → ℝ≥0∞)
    (hU : ∀ p, bridgeEndpointKernel (b.withParticles 1) (T.val⁻¹ / 2)
      (fun ω ↦ ENNReal.ofReal (Real.exp (F ω) - 1)) p ≤ U p) :
    let r := T.val⁻¹ / 2
    let B := b.withParticles (m + k)
    let z := (ENNReal.ofReal (interactionPartitionFunction B v T))⁻¹
    canonicalWarmHalfUnorderedScoreCoefficient B v T α k F ≤
      (k.factorial : ℝ≥0∞)⁻¹ * (((B.particles.descFactorial k : ℝ≥0∞) * z) * ∫⁻ p,
        canonicalSubperiodRemovedArcKernel b m k v r (T.val⁻¹ - r) p *
          (∏ i, U (coldSingletonEndpoint (b.withParticles k) p i)) ∂EndpointVolume (b.withParticles k)) :=
  lintegral_canonicalMarkedWarmHalfUnorderedWeight_le_endpointMajorant b m k v T α
    (hF.exp.sub_const 1).ennreal_ofReal U hU

/-- A normalized localized kernel bounds any nonnegative native arc score
with the corresponding singleton bridge majorant. -/
theorem lintegral_canonicalMarkedWarmHalf_expScore_le_of_localizedKernel
    (b : Box) (v : Interaction) (T : Temperature) (α : Icc (0 : ℝ) 1)
    {F : ConfigurationPath 1 b.side → ℝ} (hF : Measurable F) (hF₀ : ∀ ω, 0 ≤ F ω)
    (h : ℝ) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (q : ℝ≥0∞) (Y : ℝ)
    (hMajor : ∀ e, bridgeEndpointKernel (b.withParticles 1) (T.val⁻¹ / 2)
      (fun ω ↦ ENNReal.ofReal (Real.exp (F ω) - 1)) e ≤ q * coldSingletonLocalizedHeatTest b h ψ e)
    (hCoeff : ∀ j ≤ b.particles, canonicalColdCloseKernelCoefficient b v T (T.val⁻¹ / 2) h ψ q j ≤
      ((2 : ℝ≥0∞)⁻¹) ^ j * ENNReal.ofReal (Real.exp Y)) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b F (canonicalMarkedFirstHalf b T p)))
      ∂canonicalMarkedLoopMeasure b v T α) ≤
        ENNReal.ofReal (Real.exp (Y + Real.log 2)) := by
  let U := coldSingletonLocalizedHeatTest b h ψ
  let r := T.val⁻¹ / 2
  have hDeg (j : ℕ) (hj : j ≤ b.particles) :
      canonicalWarmHalfUnorderedScoreCoefficient b v T α j F ≤
        canonicalColdCloseKernelCoefficient b v T r h ψ q j := by
    have hN := Nat.sub_add_cancel hj
    have hBound := canonicalWarmHalfUnorderedScoreCoefficient_le_endpointMajorant b (b.particles - j) j
      v T α hF (fun e ↦ q * U e) hMajor
    dsimp only at hBound
    rw [hN] at hBound
    refine hBound.trans_eq ?_
    congr 2
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
    dsimp only [r] at *
    simp_rw [show ∀ e : LabelledEndpoints (b.withParticles j),
      canonicalSubperiodRemovedArcKernel b (b.particles - j) j v (T.val⁻¹ / 2) (T.val⁻¹ - T.val⁻¹ / 2) e * q ^ j *
        (∏ i, U (coldSingletonEndpoint (b.withParticles j) e i)) =
        q ^ j * (canonicalSubperiodRemovedArcKernel b (b.particles - j) j v (T.val⁻¹ / 2) (T.val⁻¹ - T.val⁻¹ / 2) e *
          (∏ i, U (coldSingletonEndpoint (b.withParticles j) e i))) from fun _ ↦ by ac_rfl]
    have hEnd (i : Fin j) : Measurable (fun e : LabelledEndpoints (b.withParticles j) ↦
        coldSingletonEndpoint (b.withParticles j) e i) :=
      (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply i).comp measurable_fst).prodMk
        (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply i).comp measurable_snd)
    have hIntegrand := (measurable_canonicalSubperiodRemovedArcKernel b (b.particles - j) j v (T.val⁻¹ / 2) (T.val⁻¹ - T.val⁻¹ / 2)).mul
      (Finset.measurable_fun_prod (Finset.univ : Finset (Fin j)) fun i _ ↦
        (measurable_coldSingletonLocalizedHeatTest b h hψ).comp (hEnd i))
    exact lintegral_const_mul _ hIntegrand
  exact lintegral_canonicalMarkedWarmHalf_expScore_le_of_geometricCoefficients b v T α
    hF hF₀ Y (fun j hj ↦ (hDeg j hj).trans (hCoeff j hj))

end
end BoseEinstein





