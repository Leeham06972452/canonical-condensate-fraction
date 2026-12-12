import BoseEinstein.SparseProbeWholePeriodReplant
import BoseEinstein.CanonicalWholePeriodCenteredRemoval
import BoseEinstein.CanonicalTerminalLongMarkMass

/-! The exact sparse field in the chronological whole-period root coordinates. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

open private fixedTwoCutLoopMeasure_refl_first from BoseEinstein.CanonicalWholePeriodCenteredRemoval
open private not_pow_apply_eq_of_lt_rootedCycleLength from BoseEinstein.CanonicalTerminalLongMarkMass

noncomputable section

/-- The physical half-period with the exact temperature of the canonical law. -/
def sparseWholePeriodHalfTime (T : Temperature) : {t : ℝ // 0 < t} :=
  ⟨T.val⁻¹ / 2, div_pos (inv_pos.mpr T.property) (by norm_num)⟩

/-- Mark just the proposed root. The cycle cutoff guarantees that the two
arm windows and both outer anchors are distinct. -/
def sparseWholePeriodStitch (b : Box) (T : Temperature) (k : ℕ)
    (σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    (hLong : halfPieces k < rootedCycleLength σ root) : OpenArmWholePeriodStitch b k where
  first := Equiv.refl _
  second := σ
  mark i := decide (i = root)
  active := {root}
  eligible := by
    intro i hi
    have hEq : i = root := Finset.mem_singleton.mp hi
    subst i
    change Eligible (1 * σ) (halfPieces k) (fun i ↦ decide (i = root)) root
    rw [one_mul]
    refine ⟨by simp, ?_⟩
    intro j hj hCut
    have hF := not_pow_apply_eq_of_lt_rootedCycleLength σ root hj (hCut.trans_lt hLong)
    refine ⟨decide_eq_false hF, decide_eq_false ?_⟩
    intro h
    apply hF
    have hk := congrArg (σ ^ j) h
    rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.one_apply] at hk
    exact hk.symm
  halfTime := sparseWholePeriodHalfTime T

/-- The field action on each physical half-leg, counted once. -/
def sparseWholePeriodFieldWeight (b : Box) (t : ℝ) (w : Torus b.side → ℝ)
    (a : WholePeriodPathArray b) : ℝ≥0∞ :=
  ∏ q : Bool × Fin b.particles, wholePeriodFieldWeight ⟨1, b.side⟩ t w (a q)

theorem measurable_sparseWholePeriodFieldWeight (b : Box) (t : ℝ)
    {w : Torus b.side → ℝ} (hw : Measurable w) : Measurable (sparseWholePeriodFieldWeight b t w) :=
  Finset.measurable_prod _ fun q _ ↦ (measurable_staticFieldHalfWeight ⟨1, b.side⟩ hw (-t)).comp
    (measurable_pi_apply q)

private theorem sparseWholePeriodFieldWeight_singleton_array (b : Box) (t : ℝ)
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (a : Fin b.particles → ConfigurationPath 1 b.side) :
    (∏ i, wholePeriodFieldWeight ⟨1, b.side⟩ t w (a i)) =
      wholePeriodFieldWeight b t w ((openArmSingletonPathEquiv b).symm a) := by
  let f (i : Fin b.particles) (u : Time) := w (a i u 0)
  have hI (i : Fin b.particles) : Integrable (f i) (volume : Measure Time) :=
    Integrable.of_bound (hw.comp ((continuous_apply 0).comp (a i).continuous).measurable).aestronglyMeasurable
      C (ae_of_all _ fun _ ↦ hC _)
  have hEq : staticFieldHalfOccupation b w ((openArmSingletonPathEquiv b).symm a) =
      ∑ i, staticFieldHalfOccupation ⟨1, b.side⟩ w (a i) := by
    simp only [staticFieldHalfOccupation, openArmSingletonPathEquiv_symm_apply,
      Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero]
    exact integral_finsetSum _ fun i _ ↦ hI i
  simp only [wholePeriodFieldWeight, staticFieldHalfWeight, hEq, Finset.mul_sum, Real.exp_sum]
  exact (ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)).symm

private theorem sparseWholePeriodFieldWeight_reverse (b : Box) (t : ℝ) (w : Torus b.side → ℝ)
    (p : ConfigurationPath b.particles b.side) :
    wholePeriodFieldWeight b t w (reverseConfigurationPath b.particles b.side p) =
      wholePeriodFieldWeight b t w p := by
  apply congrArg (fun A : ℝ ↦ ENNReal.ofReal (Real.exp (-t * A)))
  exact unitInterval.measurePreserving_symm.integral_comp unitInterval.symmMeasurableEquiv.measurableEmbedding
    (fun u ↦ ∑ i : Fin b.particles, w (p u i))

set_option maxHeartbeats 850000 in
/-- On the exact physical branch, the chronological field product is the
same Radon–Nikodym weight used by the normalized canonical tilt. -/
theorem sparseWholePeriodFieldWeight_fixedPermutation (b : Box) (T : Temperature)
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (σ : Equiv.Perm (Fin b.particles)) (p : LoopPathSample b) :
    let d := sparseWholePeriodHalfTime T
    sparseWholePeriodFieldWeight b d.val w (fixedTwoCutChronologicalPaths b d (Equiv.refl _) σ p).2 =
      ENNReal.ofReal (Real.exp (((-1 : ℝ) / T.val) * canonicalStaticFieldOccupation b T w (σ, p))) := by
  intro d
  let a := (fixedTwoCutChronologicalPaths b d (Equiv.refl _) σ p).2
  let L := (openArmSingletonPathEquiv b).symm (fun i ↦ a (true, i))
  let R := (openArmSingletonPathEquiv b).symm (fun i ↦ a (false, i))
  have hL : L = reverseConfigurationPath b.particles b.side (canonicalLoopHalfPath b T false (σ, p)) := by
    apply ContinuousMap.ext
    intro u
    funext i
    exact (fixedTwoCutChronologicalPaths_refl_slot b d σ p true i u 0).trans rfl
  have hR : R = canonicalLoopHalfPath b T true (σ, p) := by
    apply ContinuousMap.ext
    intro u
    funext i
    exact (fixedTwoCutChronologicalPaths_refl_slot b d σ p false i u 0).trans rfl
  change sparseWholePeriodFieldWeight b d.val w a = _
  rw [sparseWholePeriodFieldWeight, Fintype.prod_prod_type, Fintype.prod_bool,
    sparseWholePeriodFieldWeight_singleton_array b d.val hw hC,
    sparseWholePeriodFieldWeight_singleton_array b d.val hw hC]
  change wholePeriodFieldWeight b d.val w L * wholePeriodFieldWeight b d.val w R = _
  rw [hL, hR, sparseWholePeriodFieldWeight_reverse]
  simp only [wholePeriodFieldWeight, staticFieldHalfWeight, canonicalStaticFieldOccupation, d,
    sparseWholePeriodHalfTime, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  rw [div_eq_mul_inv (-1 : ℝ)]
  ring

/-- Integrate the actual tilted canonical path law over its physical
permutations and the one-particle chronological path arrays. -/
theorem lintegral_sparseWholePeriodFieldTiltedLaw (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {w : Torus b.side → ℝ} (hw : Measurable w)
    {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    {F : Equiv.Perm (Fin b.particles) → LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞}
    (hF : ∀ σ, Measurable (F σ)) :
    let d := sparseWholePeriodHalfTime T
    let Z := canonicalStaticFieldLoopMeasure b v T w (-1) univ
    let c := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
    (∫⁻ p, F p.1 (fixedTwoCutChronologicalPaths b d (Equiv.refl _) p.1 p.2)
      ∂canonicalStaticFieldTiltedLaw b v T w (-1)) =
    (Z⁻¹ * c) * ∑ σ : Equiv.Perm (Fin b.particles), ∫⁻ p,
      let a := fixedTwoCutChronologicalPaths b d (Equiv.refl _) σ p
      sparseWholePeriodFieldWeight b d.val w a.2 * F σ a
      ∂fixedTwoCutLoopMeasure b v d.val (Equiv.refl _) σ := by
  intro d Z c
  let G (p : CanonicalLoopSample b) := F p.1 (fixedTwoCutChronologicalPaths b d (Equiv.refl _) p.1 p.2)
  have hG : Measurable G := measurable_from_prod_countable_right fun σ ↦
    (hF σ).comp (measurable_fixedTwoCutChronologicalPaths b d (Equiv.refl _) σ)
  let W (p : CanonicalLoopSample b) :=
    ENNReal.ofReal (Real.exp (((-1 : ℝ) / T.val) * canonicalStaticFieldOccupation b T w p))
  have hW : Measurable W := ((measurable_canonicalStaticFieldOccupation b T hw).const_mul _).exp.ennreal_ofReal
  rw [canonicalStaticFieldTiltedLaw_eq_normalize b v T hw hC hZ, lintegral_smul_measure, smul_eq_mul]
  change Z⁻¹ * (∫⁻ p, G p ∂(permutationLoopMeasure b v d.val).withDensity W) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hW hG, permutationLoopMeasure,
    lintegral_smul_measure, smul_eq_mul, lintegral_finsetSum_measure, ← mul_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  have hRecord : Measurable (fun p : LoopPathSample b ↦ (σ, p)) := measurable_const.prodMk measurable_id
  rw [lintegral_map (hW.mul hG) hRecord, fixedTwoCutLoopMeasure_refl_first]
  exact lintegral_congr fun p ↦ congrArg (· * G (σ, p))
    (sparseWholePeriodFieldWeight_fixedPermutation b T hw hC σ p).symm

end
end BoseEinstein
