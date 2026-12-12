import BoseEinstein.SparseFieldWholePeriodSmoothing
import BoseEinstein.CanonicalObservationTrace

/-! Exact tilted phase-zero cut weights before whole-period cycle removal. -/
namespace BoseEinstein

open Filter MeasureTheory Set Function
open OAI.HardSphere
open scoped ENNReal

open private lintegral_split_phase measurable_wholePeriodPinnedEndpointPair from BoseEinstein.SparseFieldWholePeriodRemoval
open private measurable_wholePeriodInteractingFieldKernel from BoseEinstein.SparseFieldTiltedStationarity
open private measurable_wholePeriodOpenBathWeight from BoseEinstein.SparseFieldWholePeriodSmoothing
open private hardSphereDomain_nonempty_of_partition_pos from BoseEinstein.CanonicalObservationTrace

noncomputable section

private theorem wholePeriodClosedFieldBranch_eq_openBath_diagonal (b : Box) (v : Interaction)
    (t : ℝ) {w : Torus b.side → ℝ} (hw : Measurable w)
    (j : Fin b.particles) (σ : Equiv.Perm (Fin b.particles))
    {f : Torus b.side → ℝ≥0∞} (hf : Measurable f) :
    wholePeriodClosedFieldBranch b v t w j σ f =
      ∫⁻ x, f x * wholePeriodOpenBathWeight b v t w j σ x x := by
  let R := splitRootConfiguration b j
  let K := wholePeriodInteractingFieldKernel b v t w
  let Q (p : LabelledEndpoints b) := K p * K (p.1, relabelConfiguration b σ p.2) * f (p.2 j)
  have hk : Measurable K := measurable_wholePeriodInteractingFieldKernel b v hw t
  have hQ : Measurable Q := (hk.mul (hk.comp (measurable_fst.prodMk
    ((relabelConfiguration b σ).measurable.comp measurable_snd)))).mul
      (hf.comp ((measurable_pi_apply j).comp measurable_snd))
  change (∫⁻ X : Configuration b, ∫⁻ Y : Configuration b, Q (X, Y)) = _
  rw [lintegral_split_phase volume volume volume volume R (measurePreserving_splitRootConfiguration b j) hQ]
  apply lintegral_congr
  intro x
  let G := wholePeriodPinnedEndpointPair b K σ j x x
  have hG : Measurable G := measurable_wholePeriodPinnedEndpointPair b hk σ j x x
  rw [wholePeriodOpenBathWeight, ← lintegral_const_mul (f x) hG,
    lintegral_prod _ (hG.const_mul _).aemeasurable]
  apply lintegral_congr
  intro X
  apply lintegral_congr
  intro p
  change Q (X, R.symm (x, p)) = f x * G (X, p)
  unfold Q G wholePeriodPinnedEndpointPair
  change K (X, (splitRootConfiguration b j).symm (x, p)) *
      K (X, relabelConfiguration b σ ((splitRootConfiguration b j).symm (x, p))) *
      f ((splitRootConfiguration b j).symm (x, p) j) = _
  rw [mergeRootConfiguration_root]
  ac_rfl

private theorem measurable_mul_diagonal {X : Type*} [MeasurableSpace X]
    {f : X → ℝ≥0∞} {K : X × X → ℝ≥0∞} (hf : Measurable f) (hK : Measurable K) :
    Measurable (fun x ↦ f x * K (x, x)) :=
  hf.mul (hK.comp (measurable_id.prodMk measurable_id))

set_option maxHeartbeats 1600000 in
/-- The exact tilted cut density tested against any nonnegative measurable
function is the normalized sum of all closed phase-zero root branches. -/
theorem lintegral_wholePeriodCutDensity_eq_closedBranches (b : Box) (v : Interaction)
    (T : Temperature) {w : Torus b.side → ℝ} (hw : Measurable w)
    {f : Torus b.side → ℝ≥0∞} (hf : Measurable f) :
    let Z := canonicalStaticFieldLoopMeasure b v T w (-1) univ
    (∫⁻ x, f x * canonicalStaticFieldCutOneBodyDensity b v T w (-1) x) =
      Z⁻¹ * ((b.particles.factorial : ℝ≥0∞)⁻¹ *
        ∑ p : Fin b.particles × Equiv.Perm (Fin b.particles),
          wholePeriodClosedFieldBranch b v (T.val⁻¹ / 2) w p.1 p.2 f) := by
  intro Z
  let t := T.val⁻¹ / 2
  let J (p : Fin b.particles × Equiv.Perm (Fin b.particles)) (x : Torus b.side) :=
    f x * wholePeriodOpenBathWeight b v t w p.1 p.2 x x
  have hJ (p : Fin b.particles × Equiv.Perm (Fin b.particles)) : Measurable (J p) :=
    measurable_mul_diagonal hf (measurable_wholePeriodOpenBathWeight b v t hw p.1 p.2)
  have hSum : Measurable (fun x ↦ ∑ p, J p x) :=
    Finset.measurable_fun_sum _ fun p _ ↦ hJ p
  calc
    _ = ∫⁻ x, Z⁻¹ * ((b.particles.factorial : ℝ≥0∞)⁻¹ * ∑ p, J p x) := by
      apply lintegral_congr
      intro x
      rw [← normalize_sum_wholePeriodAveragedOpenBathWeight_diagonal_eq_cutOneBody b v T hw x,
        Fintype.sum_prod_type]
      simp only [wholePeriodAveragedOpenBathWeight, ← Finset.mul_sum, J, t, Z]
      ac_rfl
    _ = Z⁻¹ * ((b.particles.factorial : ℝ≥0∞)⁻¹ * ∑ p, ∫⁻ x, J p x) := by
      rw [lintegral_const_mul Z⁻¹ (hSum.const_mul _), lintegral_const_mul _ hSum,
        lintegral_finsetSum _ (fun p _ ↦ hJ p)]
    _ = _ := by
      congr 2
      apply Finset.sum_congr rfl
      intro p _
      exact (wholePeriodClosedFieldBranch_eq_openBath_diagonal b v t hw p.1 p.2 hf).symm

/-- Positive partition mass survives particle removal. Hard-sphere
admissibility of the retained positions follows by restricting labels. -/
theorem wholePeriod_partition_pos_withParticles_le (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {m : ℕ} (hm : m ≤ b.particles) :
    0 < interactionPartitionFunction (b.withParticles m) v T := by
  cases v with
  | bounded a => exact boundedPartitionFunction_pos _ a T
  | hardSphere a =>
    obtain ⟨X, hX⟩ := hardSphereDomain_nonempty_of_partition_pos b a T hZ
    let Y : Configuration (b.withParticles m) := fun i ↦ X (Fin.castLE hm i)
    have hConf : Y ∈ hardSphereDomain (b.withParticles m) a.val := by
      apply (mem_hardSphereDomain_iff_ne _ _ _).2
      intro i j hij
      exact (mem_hardSphereDomain_iff_ne _ _ _).1 hX _ _ (fun h ↦ hij (Fin.ext
        (congrArg (Fin.val : Fin b.particles → ℕ) h)))
    let _ := hardSphereL2_nontrivial_of_domain_nonempty (b.withParticles m) ⟨Y, hConf⟩
    exact hardSpherePartitionFunction_pos _ a T

theorem wholePeriod_staticFieldLoopMass_pos_lt_top (b : Box) (v : Interaction) (T : Temperature)
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (hZ : 0 < interactionPartitionFunction b v T) :
    canonicalStaticFieldLoopMeasure b v T w (-1) univ ∈ Ioo 0 ⊤ := by
  let _ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  have hP := staticFieldPartitionRatio_pos (canonicalLoopMeasure b v T)
    (measurable_canonicalStaticFieldOccupation b T hw)
    (abs_canonicalStaticFieldOccupation_le b T hC) (-1 / T.val)
  rw [canonicalStaticFieldLoopMeasure_univ b v T hw hC hZ]
  exact ⟨ENNReal.ofReal_pos.mpr (mul_pos hZ hP), ENNReal.ofReal_lt_top⟩

/-- Dividing the tested root branch by its own canonical sector weight and
multiplying by the max-normalized weight leaves exactly the bath sector
weight and the fugacity of the removed labels. -/
theorem staticFieldSectorWeight_mul_wholePeriodBathMassRatio_eq (b : Box) (v : Interaction)
    (T : Temperature) {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (μ : ℝ) (j m : Fin (b.particles + 1))
    (hZ : 0 < interactionPartitionFunction b v T)
    (hJ : 0 < interactionPartitionFunction (b.withParticles j) v T)
    (hM : 0 < interactionPartitionFunction (b.withParticles m) v T) :
    let Z (k : Fin (b.particles + 1)) := canonicalStaticFieldLoopMeasure (b.withParticles k) v T w (-1) univ
    let q (k : Fin (b.particles + 1)) := ENNReal.ofReal (staticFieldSectorWeight b v T w (-1) μ k)
    q j * ((Z j)⁻¹ * Z m) = ENNReal.ofReal (Real.exp (μ * ((j.val : ℝ) - m.val) / T.val)) * q m := by
  intro Z q
  have hZj : Z j ∈ Ioo 0 ⊤ := wholePeriod_staticFieldLoopMass_pos_lt_top (b.withParticles j) v T hw hC hJ
  have hZm : Z m ∈ Ioo 0 ⊤ := wholePeriod_staticFieldLoopMass_pos_lt_top (b.withParticles m) v T hw hC hM
  have hQ := staticFieldMaxSectorRatio_pos b v T hw hC (-1) μ hZ
  let a (k : Fin (b.particles + 1)) := μ * ((k.val : ℝ) - b.particles) / T.val
  unfold q
  rw [← ENNReal.ofReal_toReal hZm.2.ne, ← ENNReal.ofReal_toReal hZj.2.ne,
    ← ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hZj.1.ne' hZj.2.ne),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
    ← ENNReal.ofReal_mul (staticFieldSectorWeight_nonneg_le_one b v T hw hC (-1) μ j hZ).1,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1
  change ((Real.exp (a j) * (Z j).toReal / interactionPartitionFunction b v T) /
      staticFieldMaxSectorRatio b v T w (-1) μ) * ((Z j).toReal⁻¹ * (Z m).toReal) =
    Real.exp (μ * ((j.val : ℝ) - m.val) / T.val) *
      ((Real.exp (a m) * (Z m).toReal / interactionPartitionFunction b v T) / staticFieldMaxSectorRatio b v T w (-1) μ)
  rw [show μ * ((j.val : ℝ) - m.val) / T.val = a j - a m by dsimp only [a]; ring, Real.exp_sub]
  field_simp [hZ.ne', hQ.ne', (ENNReal.toReal_pos hZj.1.ne' hZj.2.ne).ne', (Real.exp_pos _).ne']

end
end BoseEinstein
