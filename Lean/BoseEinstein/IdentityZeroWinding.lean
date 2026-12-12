import BoseEinstein.ClosedCycleInsertion
import BoseEinstein.WindingHeatSquare

/-!
# Return mass of an identity loop with no windings

For an identity closing permutation, zero winding for each particle
means the two half-period displacement lifts coincide. Only one winding
sum remains. Unfolding it recovers the Euclidean return density.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal NNReal

noncomputable section

private theorem lintegral_matching_count_product {A R : Type*} [MeasurableSpace A] [MeasurableSpace R]
    [Countable A] [MeasurableSingletonClass A] (ν : Measure R) [IsProbabilityMeasure ν]
    (f : A → ℝ≥0∞) :
    (∫⁻ p : (A × R) × (A × R),
      {q : (A × R) × (A × R) | q.1.1 = q.2.1}.indicator
        (fun q ↦ f q.1.1 * f q.2.1) p
        ∂(Measure.count.prod ν).prod (Measure.count.prod ν)) = ∑' a, f a * f a := by
  let F (q : A × A) := {p : A × A | p.1 = p.2}.indicator
    (fun p ↦ f p.1 * f p.2) q
  let μ := (Measure.count : Measure A)
  let e (p : (A × R) × (A × R)) := (p.1.1, p.2.1)
  have hE : MeasurePreserving e ((μ.prod ν).prod (μ.prod ν)) (μ.prod μ) :=
    (measurePreserving_fst (μ := μ) (ν := ν)).prod (measurePreserving_fst (μ := μ) (ν := ν))
  have hF : Measurable F := measurable_of_countable _
  calc
    _ = ∫⁻ p, F (e p) ∂(μ.prod ν).prod (μ.prod ν) := rfl
    _ = ∫⁻ q, F q ∂μ.prod μ := hE.lintegral_comp hF
    _ = ∫⁻ a, ∫⁻ b, F (a, b) ∂μ ∂μ := lintegral_prod F hF.aemeasurable
    _ = ∫⁻ a, f a * f a ∂μ := by
      apply lintegral_congr
      intro a
      change (∫⁻ b, F (a, b) ∂Measure.count) = _
      rw [lintegral_count]
      refine (tsum_eq_single a (fun b hb ↦ ?_)).trans ?_
      · simp [F, Ne.symm hb]
      · simp [F]
    _ = _ := lintegral_count _

/-- The two half-bridges use the same lift at every coordinate. -/
def matchingWindings (b : Box) : Set (LoopPathSample b) :=
  {p | p.2.1.1 = p.2.2.1}

theorem measurableSet_matchingWindings (b : Box) : MeasurableSet (matchingWindings b) :=
  measurableSet_eq_fun measurable_snd.fst.fst measurable_snd.snd.fst

/-- The identity free-loop return mass restricted to zero windings. -/
theorem freePermutationLoopMeasure_id_matchingWindings (b : Box) {t : ℝ} (ht : 0 < t) :
    freePermutationLoopMeasure b t 1 (matchingWindings b) =
      (volume : Measure (Configuration b)) univ * displacementPDF b (t + t) 0 := by
  let μ := loopBranchReference b
  let F := (matchingWindings b).indicator (freeLoopSampleWeight b t 1)
  have hF : Measurable F :=
    (measurable_freeLoopSampleWeight b t 1).indicator (measurableSet_matchingWindings b)
  have hIdentity (Y : Configuration b) : relabelConfiguration b 1 Y = Y :=
    funext (fun i ↦ relabelConfiguration_apply b 1 Y i)
  have hInner (p : LabelledEndpoints b) :
      (∫⁻ q : LoopBranch b × LoopBranch b, F (p, q) ∂μ.prod μ) =
        ∑' n : Direction b → ℤ, displacementPDF b t (windingDisplacement b p n) *
          displacementPDF b t (windingDisplacement b p n) := by
    let w (n : Direction b → ℤ) := displacementPDF b t (windingDisplacement b p n)
    have h (q : LoopBranch b × LoopBranch b) :
        F (p, q) = {r : LoopBranch b × LoopBranch b | r.1.1 = r.2.1}.indicator
          (fun r ↦ w r.1.1 * w r.2.1) q := by
      by_cases he : q.1.1 = q.2.1
      · simp [F, matchingWindings, freeLoopSampleWeight, freeLoopBranchWeight, hIdentity, w, he]
      · simp [F, matchingWindings, he]
    simp_rw [h]
    exact lintegral_matching_count_product (coordinateBridge b.particles) w
  rw [freePermutationLoopMeasure, withDensity_apply _ (measurableSet_matchingWindings b),
    ← lintegral_indicator (measurableSet_matchingWindings b)]
  change (∫⁻ p, F p ∂(EndpointVolume b).prod (μ.prod μ)) = _
  rw [lintegral_prod F hF.aemeasurable]
  let G (p : LabelledEndpoints b) := ∑' n : Direction b → ℤ,
    displacementPDF b t (windingDisplacement b p n) * displacementPDF b t (windingDisplacement b p n)
  have hG : Measurable G := Measurable.tsum (fun n ↦
    (((measurable_displacementPDF b t).comp (measurable_windingDisplacement b n)).mul
      ((measurable_displacementPDF b t).comp (measurable_windingDisplacement b n))))
  simp_rw [hInner]
  change (∫⁻ p, G p ∂EndpointVolume b) = _
  rw [lintegral_prod G hG.aemeasurable]
  have hD : Measurable (fun z ↦ displacementPDF b t z * displacementPDF b t z) :=
    (measurable_displacementPDF b t).mul (measurable_displacementPDF b t)
  calc
    _ = ∫⁻ X : Configuration b, displacementPDF b (t + t) 0 := by
      apply lintegral_congr
      intro X
      exact (lintegral_sum_windingDisplacement_eq b X hD).trans (lintegral_displacementPDF_square b ht)
    _ = _ := by rw [lintegral_const, mul_comm]

/-- The mass of a zero-winding single-particle cycle is one volume times the Euclidean return density. -/
theorem freeSingletonLoopMeasure_matchingWindings (b : Box) {t : ℝ} (ht : 0 < t) :
    freePermutationLoopMeasure (b.withParticles 1) t 1 (matchingWindings (b.withParticles 1)) =
      ENNReal.ofReal (b.volume * (Real.sqrt (4 * Real.pi * (t + t)))⁻¹ ^ 3) := by
  let A := b.withParticles 1
  have hVol : (volume : Measure (Configuration A)) univ = ENNReal.ofReal b.volume := by
    simpa only [A, Box.withParticles, Box.volume, pow_one] using configuration_volume_univ A
  have h (i : Direction A) : gaussianPDF 0 (2 * (t + t)).toNNReal ((0 : ConfigurationDisplacement A) i) =
      ENNReal.ofReal ((Real.sqrt (4 * Real.pi * (t + t)))⁻¹) := by
    change ENNReal.ofReal (gaussianPDFReal 0 (2 * (t + t)).toNNReal 0) = _
    rw [gaussianPDFReal_eq_euclideanHeatDensity (by positivity)]
    simp [euclideanHeatDensity]
  rw [freePermutationLoopMeasure_id_matchingWindings A ht, hVol, displacementPDF]
  simp_rw [h]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, one_mul,
    ← ENNReal.ofReal_pow (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← ENNReal.ofReal_mul b.volume_pos.le]

end
end BoseEinstein
