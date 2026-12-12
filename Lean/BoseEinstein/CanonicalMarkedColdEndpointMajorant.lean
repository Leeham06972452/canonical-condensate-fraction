import BoseEinstein.CanonicalMarkedColdArcRemoval
import BoseEinstein.BridgePartition

/-! # Product endpoint tests after physical short-arc removal -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

open private measurable_segmentWeightProduct singleSegment_restrict from BoseEinstein.MarkedSegmentCanonicalDomination

noncomputable section

/-- Read the pair of endpoints belonging to one label as singleton configurations. -/
def coldSingletonEndpoint (b : Box) (p : LabelledEndpoints b) (i : Fin b.particles) :
    LabelledEndpoints (b.withParticles 1) := (fun _ ↦ p.1 i, fun _ ↦ p.2 i)

/-- The weighted pinned bridge density of a product of labelwise tests
is exactly the product of their singleton endpoint densities. -/
theorem bridgeEndpointKernel_segmentWeightProduct (L : SideLength) (t : ℝ) (k : ℕ)
    {w : ConfigurationPath 1 L → ℝ≥0∞} (hw : Measurable w) (p : LabelledEndpoints ⟨k, L⟩) :
    bridgeEndpointKernel ⟨k, L⟩ t (fun ω ↦ ∏ i, w (MarkedSegment.singleSegment ω i)) p =
      ∏ i, bridgeEndpointKernel ⟨1, L⟩ t w (coldSingletonEndpoint ⟨k, L⟩ p i) := by
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [bridgeEndpointKernel_const_one_eq_prod, Finset.univ_eq_empty, Finset.prod_empty]
  | succ k ih =>
    let B : Box := ⟨k + 1, L⟩
    let e : Fin k ⊕ Fin 1 ≃ Fin B.particles := finSumFinEquiv
    let f (ω : ConfigurationPath k L) := ∏ i, w (MarkedSegment.singleSegment ω i)
    let J (i : Fin k) := e (.inl i)
    let K (i : Fin 1) := e (.inr i)
    have hKFun : K = fun _ ↦ Fin.last k := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    have hEq (ω : ConfigurationPath (k + 1) L) :
        (∏ i, w (MarkedSegment.singleSegment ω i)) =
          f (restrictConfigurationPath B J ω) * w (restrictConfigurationPath B K ω) := by
      rw [Fin.prod_univ_castSucc]
      apply congrArg₂ (· * ·)
      · exact Finset.prod_congr rfl (fun j _ ↦ congrArg w (singleSegment_restrict ω J j).symm)
      · rw [hKFun]
    simp_rw [hEq]
    have hSplit := bridgeEndpointKernel_split B e t p (measurable_segmentWeightProduct hw) hw
    rw [show (fun i : Fin k ↦ e (.inl i)) = J from rfl, show (fun i : Fin 1 ↦ e (.inr i)) = K from rfl] at hSplit
    change bridgeEndpointKernel B t
        (fun ω ↦ f (restrictConfigurationPath B J ω) * w (restrictConfigurationPath B K ω)) p = _
    rw [hSplit]
    change bridgeEndpointKernel ⟨k, L⟩ t f (restrictEndpoints B J p) *
      bridgeEndpointKernel ⟨1, L⟩ t w (restrictEndpoints B K p) = _
    rw [show f = (fun ω ↦ ∏ i, w (MarkedSegment.singleSegment ω i)) from rfl, ih, Fin.prod_univ_castSucc]
    rw [hKFun]
    rfl

/-- After arc removal, any pointwise majorant of the actual weighted
singleton bridge majorizes the full selected endpoint test, with the
canonical normalization and arbitrary unused bath preserved. -/
theorem lintegral_canonicalColdArmFactorialPathMeasure_segmentWeight_le_endpointMajorant
    (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a}) (T : Temperature) (s : ℝ)
    (hs : 0 < s) (hShort : s < T.val⁻¹ / 2) {w : ConfigurationPath 1 b.side → ℝ≥0∞} (hw : Measurable w)
    (U : LabelledEndpoints (b.withParticles 1) → ℝ≥0∞)
    (hU : ∀ p, bridgeEndpointKernel (b.withParticles 1) s w p ≤ U p) :
    let B := b.withParticles (m + k)
    let z := (ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T))⁻¹
    (∫⁻ η, (∏ i, w (MarkedSegment.singleSegment η i)) ∂canonicalColdArmFactorialPathMeasure B (.hardSphere a) T s hs hShort k) ≤
      ((B.particles.descFactorial k : ℝ≥0∞) * z) * ∫⁻ p,
        canonicalColdRemovedArcKernel b m k a s (T.val⁻¹ - s) p *
          (∏ i, U (coldSingletonEndpoint (b.withParticles k) p i)) ∂EndpointVolume (b.withParticles k) := by
  intro B z
  let f := fun η : ConfigurationPath k b.side ↦ ∏ i, w (MarkedSegment.singleSegment η i)
  let K := canonicalColdRemovedArcKernel b m k a s (T.val⁻¹ - s)
  have hK : Measurable K := measurable_canonicalColdRemovedArcKernel b m k a s _
  have hf : Measurable f := measurable_segmentWeightProduct hw
  refine (lintegral_canonicalColdArmFactorialPathMeasure_le_removedArcKernel b m k a T s hs hShort hf).trans ?_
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

/-- Unordered selections of physical short paths retain the factor `1/k!`
in the positive endpoint representation. -/
theorem lintegral_canonicalMarkedColdUnorderedWeight_le_endpointMajorant
    (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a}) (T : Temperature) (α : Icc (0 : ℝ) 1)
    (s : ℝ) (hs : 0 < s) (hShort : s < T.val⁻¹ / 2)
    {w : ConfigurationPath 1 b.side → ℝ≥0∞} (hw : Measurable w)
    (U : LabelledEndpoints (b.withParticles 1) → ℝ≥0∞)
    (hU : ∀ p, bridgeEndpointKernel (b.withParticles 1) s w p ≤ U p) :
    let B := b.withParticles (m + k)
    let z := (ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T))⁻¹
    (∫⁻ p, ∑ J ∈ (Finset.univ : Finset (Fin B.particles)).powersetCard k,
        ∏ i ∈ J, w (MarkedSegment.singleSegment (canonicalMarkedColdArm B T s hs hShort false p) i)
      ∂canonicalMarkedLoopMeasure B (.hardSphere a) T α) ≤
      (k.factorial : ℝ≥0∞)⁻¹ * (((B.particles.descFactorial k : ℝ≥0∞) * z) * ∫⁻ p,
        canonicalColdRemovedArcKernel b m k a s (T.val⁻¹ - s) p *
          (∏ i, U (coldSingletonEndpoint (b.withParticles k) p i)) ∂EndpointVolume (b.withParticles k)) := by
  intro B z
  let v := Interaction.hardSphere a
  let u := canonicalColdArmClock T s hs hShort
  let P := configurationPrefix 1 b.side u
  let f := fun η : ConfigurationPath k b.side ↦ ∏ i, w (MarkedSegment.singleSegment η i)
  let W := w ∘ P
  have hP (l : ℕ) := (configurationPrefix_continuous l b.side u).measurable
  have hW : Measurable W := hw.comp (hP 1)
  have hM := measurable_canonicalMarkedFirstHalf B T
  have hSplit := MarkedSegment.lintegral_canonicalHalfFactorialPathMeasure_segmentWeightProduct B v T k hW
  have hUnordered (p : CanonicalLoopSample B × (Fin B.particles → Bool)) :
      (∑ J ∈ (Finset.univ : Finset (Fin B.particles)).powersetCard k,
        ∏ i ∈ J, w (MarkedSegment.singleSegment (canonicalMarkedColdArm B T s hs hShort false p) i)) =
      (k.factorial : ℝ≥0∞)⁻¹ * ∑ e : Fin k ↪ Fin B.particles,
        ∏ j, W (MarkedSegment.singleSegment (canonicalMarkedFirstHalf B T p) (e j)) :=
    MarkedSegment.sum_unorderedWeight_eq_factorial _ k
  have hFun : Measurable (fun ω : ConfigurationPath B.particles b.side ↦
      ∑ e : Fin k ↪ Fin B.particles, ∏ j, W (MarkedSegment.singleSegment ω (e j))) :=
    Finset.measurable_fun_sum _ fun e _ ↦ Finset.measurable_fun_prod _ fun j _ ↦
      hW.comp (continuous_restrictConfigurationPath B (fun _ : Fin 1 ↦ e j)).measurable
  have hf : Measurable f := measurable_segmentWeightProduct hw
  calc
    _ = (k.factorial : ℝ≥0∞)⁻¹ * ∫⁻ p, ∑ e : Fin k ↪ Fin B.particles,
        ∏ j, W (MarkedSegment.singleSegment (canonicalMarkedFirstHalf B T p) (e j))
        ∂canonicalMarkedLoopMeasure B v T α := by
      simp only [hUnordered]
      have hComp : Measurable (fun p ↦ ∑ e : Fin k ↪ Fin B.particles,
          ∏ j, W (MarkedSegment.singleSegment (canonicalMarkedFirstHalf B T p) (e j))) := hFun.comp hM
      exact lintegral_const_mul _ hComp
    _ = (k.factorial : ℝ≥0∞)⁻¹ * ∫⁻ ω, ∑ e : Fin k ↪ Fin B.particles,
        ∏ j, W (MarkedSegment.singleSegment ω (e j)) ∂canonicalHalfPathMeasure B v T := by
      rw [← map_canonicalMarkedLoopMeasure_firstHalf B v T α]
      congr 1
      exact (lintegral_map hFun hM).symm
    _ = (k.factorial : ℝ≥0∞)⁻¹ * ∫⁻ ω, (∏ j, W (MarkedSegment.singleSegment ω j))
        ∂canonicalHalfFactorialPathMeasure B v T k := congrArg (fun r ↦ _ * r) hSplit.symm
    _ = (k.factorial : ℝ≥0∞)⁻¹ * ∫⁻ η, f η ∂canonicalColdArmFactorialPathMeasure B v T s hs hShort k := by
      unfold canonicalColdArmFactorialPathMeasure
      congr 1
      exact (lintegral_map hf (hP k)).symm
    _ ≤ _ := mul_le_mul' le_rfl
      (lintegral_canonicalColdArmFactorialPathMeasure_segmentWeight_le_endpointMajorant b m k a T s hs hShort hw U hU)

end
end BoseEinstein
