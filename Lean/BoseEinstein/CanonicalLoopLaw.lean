import BoseEinstein.PermutationTrace

/-!
# The canonical law on closed labelled paths

A sample records the closing permutation, the start and midpoint,
and the windings and independent bridge noises on the two halves.
The unnormalized mass equals the spectral partition function.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 550000

instance (N : ℕ) : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
instance (N : ℕ) : DiscreteMeasurableSpace (Equiv.Perm (Fin N)) := ⟨fun _ ↦ trivial⟩

abbrev LoopBranch (b : Box) := (Direction b → ℤ) × CoordinatePaths b.particles

abbrev loopBranchReference (b : Box) : Measure (LoopBranch b) :=
  Measure.count.prod (coordinateBridge b.particles)

abbrev LoopPathSample (b : Box) := LabelledEndpoints b × (LoopBranch b × LoopBranch b)

abbrev CanonicalLoopSample (b : Box) := Equiv.Perm (Fin b.particles) × LoopPathSample b

/-- A single pinned bridge in a closed path sample, before applying any
time reversal to the first half. -/
def loopBranchPath (b : Box) (t : ℝ) (p : LabelledEndpoints b) (r : LoopBranch b) :
    ConfigurationPath b.particles b.side :=
  bridgeTrajectory b t ((windingDisplacement b p r.1, r.2), p.1)

def loopBranchWeight (b : Box) (v : Interaction) (t : ℝ)
    (p : LabelledEndpoints b) (r : LoopBranch b) : ℝ≥0∞ :=
  displacementPDF b t (windingDisplacement b p r.1) * interactionPathWeight b v t (loopBranchPath b t p r)

theorem measurable_loopBranchWeight (b : Box) (v : Interaction) (t : ℝ) :
    Measurable (fun q : LabelledEndpoints b × LoopBranch b ↦ loopBranchWeight b v t q.1 q.2) := by
  have hZ : Measurable (fun q : LabelledEndpoints b × LoopBranch b ↦ windingDisplacement b q.1 q.2.1) := by
    apply measurable_pi_iff.mpr
    intro i
    have hX : Measurable (fun q : LabelledEndpoints b × LoopBranch b ↦
        liftedCoordinate b.side (configurationFlat b (q.1.2 - q.1.1) i)) :=
      (measurable_liftedCoordinate b.side).comp ((measurable_pi_apply i).comp
        ((configurationFlat b).measurable.comp (measurable_fst.snd.sub measurable_fst.fst)))
    have hn : Measurable (fun q : LabelledEndpoints b × LoopBranch b ↦ (q.2.1 i : ℝ) * b.side.val) :=
      ((measurable_of_countable (fun n : ℤ ↦ (n : ℝ))).comp
        ((measurable_pi_apply i).comp measurable_snd.fst)).mul_const _
    exact hX.add hn
  have hPath : Measurable (fun q : LabelledEndpoints b × LoopBranch b ↦ loopBranchPath b t q.1 q.2) :=
    (continuous_bridgeTrajectory b t).measurable.comp
      ((hZ.prodMk measurable_snd.snd).prodMk measurable_fst.fst)
  exact ((measurable_displacementPDF b t).comp hZ).mul
    ((measurable_interactionPathWeight b v t).comp hPath)

theorem measurable_loopBranchWeight_at (b : Box) (v : Interaction) (t : ℝ)
    (p : LabelledEndpoints b) : Measurable (loopBranchWeight b v t p) := by
  exact Measurable.of_uncurry_left (f := loopBranchWeight b v t)
    (measurable_loopBranchWeight b v t) (x := p)

theorem lintegral_loopBranchWeight (b : Box) (v : Interaction) (t : ℝ) (p : LabelledEndpoints b) :
    (∫⁻ r, loopBranchWeight b v t p r ∂loopBranchReference b) =
      bridgeEndpointKernel b t (interactionPathWeight b v t) p := by
  rw [lintegral_prod (loopBranchWeight b v t p) (measurable_loopBranchWeight_at b v t p).aemeasurable]
  calc
    _ = ∫⁻ n : Direction b → ℤ, displacementPDF b t (windingDisplacement b p n) *
        bridgeWeightAverage b t (interactionPathWeight b v t) p.1 (windingDisplacement b p n) ∂Measure.count := by
      apply lintegral_congr
      intro n
      have h : Measurable (fun β ↦ interactionPathWeight b v t
          (bridgeTrajectory b t ((windingDisplacement b p n, β), p.1))) :=
        (measurable_interactionPathWeight b v t).comp ((continuous_bridgeTrajectory b t).measurable.comp
          ((measurable_const.prodMk measurable_id).prodMk measurable_const))
      exact lintegral_const_mul (displacementPDF b t (windingDisplacement b p n)) h
    _ = _ := lintegral_count _

def loopSampleWeight (b : Box) (v : Interaction) (t : ℝ)
    (σ : Equiv.Perm (Fin b.particles)) (p : LoopPathSample b) : ℝ≥0∞ :=
  loopBranchWeight b v t p.1 p.2.1 *
    loopBranchWeight b v t (p.1.1, relabelConfiguration b σ p.1.2) p.2.2

theorem measurable_loopSampleWeight (b : Box) (v : Interaction) (t : ℝ)
    (σ : Equiv.Perm (Fin b.particles)) : Measurable (loopSampleWeight b v t σ) := by
  let A : LoopPathSample b → LabelledEndpoints b × LoopBranch b := fun p ↦ (p.1, p.2.1)
  let B : LoopPathSample b → LabelledEndpoints b × LoopBranch b :=
    fun p ↦ ((p.1.1, relabelConfiguration b σ p.1.2), p.2.2)
  have hA : Measurable A := measurable_fst.prodMk measurable_snd.fst
  have hB : Measurable B := by
    have hR : Measurable (fun p : LoopPathSample b ↦ relabelConfiguration b σ p.1.2) :=
      (relabelConfiguration b σ).measurable.comp measurable_fst.snd
    exact (measurable_fst.fst.prodMk hR).prodMk measurable_snd.snd
  let G : LabelledEndpoints b × LoopBranch b → ℝ≥0∞ := fun p ↦ loopBranchWeight b v t p.1 p.2
  have hG : Measurable G := measurable_loopBranchWeight b v t
  have h := (hG.comp hA).mul (hG.comp hB)
  change Measurable (fun p ↦ G (A p) * G (B p))
  exact h

/-- The unnormalized loop measure for a fixed closing permutation. -/
def fixedPermutationLoopMeasure (b : Box) (v : Interaction) (t : ℝ)
    (σ : Equiv.Perm (Fin b.particles)) : Measure (LoopPathSample b) :=
  ((EndpointVolume b).prod ((loopBranchReference b).prod (loopBranchReference b))).withDensity
    (loopSampleWeight b v t σ)

theorem fixedPermutationLoopMeasure_univ (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (σ : Equiv.Perm (Fin b.particles)) :
    fixedPermutationLoopMeasure b v t σ univ =
      ENNReal.ofReal (∫ p, permutationLoopPair b v t σ p ∂EndpointVolume b) := by
  let K := bridgeEndpointKernel b t (interactionPathWeight b v t)
  obtain ⟨C, hC, h⟩ := bridgeEndpointKernel_bounded b ht (interactionPathWeight_le_one b v ht.le)
  rw [fixedPermutationLoopMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal (integrable_permutationLoopPair b v ht σ)
      (Eventually.of_forall (fun p ↦ mul_nonneg (interactionKernel_nonneg b v t _)
        (interactionKernel_nonneg b v t _)))]
  calc
    _ = ∫⁻ p, ∫⁻ r, loopSampleWeight b v t σ (p, r)
        ∂(loopBranchReference b).prod (loopBranchReference b) ∂EndpointVolume b :=
      lintegral_prod _ (measurable_loopSampleWeight b v t σ).aemeasurable
    _ = ∫⁻ p, K p * K (p.1, relabelConfiguration b σ p.2) ∂EndpointVolume b := by
      apply lintegral_congr
      intro p
      have hm := measurable_loopBranchWeight_at b v t
      let q := (p.1, relabelConfiguration b σ p.2)
      change (∫⁻ r : LoopBranch b × LoopBranch b,
        loopBranchWeight b v t p r.1 * loopBranchWeight b v t q r.2
          ∂(loopBranchReference b).prod (loopBranchReference b)) = K p * K q
      rw [lintegral_prod_mul (hm p).aemeasurable (hm q).aemeasurable,
        lintegral_loopBranchWeight, lintegral_loopBranchWeight]
    _ = _ := by
      apply lintegral_congr
      intro p
      let q := (p.1, relabelConfiguration b σ p.2)
      have hp : K p ≠ ∞ := (lt_of_le_of_lt (h p) (lt_top_iff_ne_top.mpr hC)).ne
      have hq : K q ≠ ∞ := (lt_of_le_of_lt (h q) (lt_top_iff_ne_top.mpr hC)).ne
      change K p * K q = ENNReal.ofReal ((K p).toReal * (K q).toReal)
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hp, ENNReal.ofReal_toReal hq]

/-- The sum over permutations with the factorial normalization.
The physical duration is twice the supplied half-period. -/
def permutationLoopMeasure (b : Box) (v : Interaction) (t : ℝ) : Measure (CanonicalLoopSample b) :=
  ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) •
    ∑ σ : Equiv.Perm (Fin b.particles),
      (fixedPermutationLoopMeasure b v t σ).map (fun p ↦ (σ, p))

theorem permutationLoopMeasure_univ (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t) :
    permutationLoopMeasure b v t univ = ENNReal.ofReal (symmetrizedCycleTrace b v t) := by
  rw [permutationLoopMeasure, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
    symmetrizedCycleTrace, ENNReal.ofReal_mul (by positivity)]
  have hN (σ : Equiv.Perm (Fin b.particles)) :
      0 ≤ ∫ p, permutationLoopPair b v t σ p ∂EndpointVolume b :=
    integral_nonneg (fun p ↦ mul_nonneg (interactionKernel_nonneg b v t _)
      (interactionKernel_nonneg b v t _))
  have h : ENNReal.ofReal (∑ σ : Equiv.Perm (Fin b.particles),
        ∫ p, permutationLoopPair b v t σ p ∂EndpointVolume b) =
      ∑ σ : Equiv.Perm (Fin b.particles),
        ENNReal.ofReal (∫ p, permutationLoopPair b v t σ p ∂EndpointVolume b) :=
    ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ hN σ)
  rw [h]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  have hm : Measurable (fun p : LoopPathSample b ↦ (σ, p)) := measurable_const.prodMk measurable_id
  rw [Measure.map_apply hm MeasurableSet.univ,
    preimage_univ, fixedPermutationLoopMeasure_univ b v ht σ]

/-- The canonical probability on closed paths whenever the finite-volume
partition function is positive. -/
def canonicalLoopMeasure (b : Box) (v : Interaction) (T : Temperature) : Measure (CanonicalLoopSample b) :=
  (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ • permutationLoopMeasure b v (T.val⁻¹ / 2)

theorem isProbabilityMeasure_canonicalLoopMeasure (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) : IsProbabilityMeasure (canonicalLoopMeasure b v T) := by
  constructor
  have ht : 0 < T.val⁻¹ / 2 := div_pos (inv_pos.mpr T.property) (by positivity)
  rw [canonicalLoopMeasure, Measure.smul_apply, smul_eq_mul, permutationLoopMeasure_univ b v ht,
    ← interactionPartitionFunction_eq_symmetrizedCycleTrace b v T,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZ).ne' ENNReal.ofReal_ne_top]

end
end BoseEinstein
