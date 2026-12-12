import BoseEinstein.CanonicalLoopLaw
import BoseEinstein.BoundedRealMultiplication

/-!
# Position insertions at a canonical time cut

The common midpoint of the two half paths serves as the time cut. The two
bridges give the heat-kernel factors at this cut, including the closing
permutation. The insertion weights the positions of all labels at that cut.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section

/-- Positions of all labels at the common cut of the two canonical half paths. -/
def canonicalCutConfiguration (b : Box) (p : CanonicalLoopSample b) : Configuration b :=
  p.2.1.1

theorem measurable_canonicalCutConfiguration (b : Box) : Measurable (canonicalCutConfiguration b) :=
  measurable_snd.fst.fst

/-- Position law induced by the canonical loop measure at the common cut. -/
def canonicalCutLaw (b : Box) (v : Interaction) (T : Temperature) : Measure (Configuration b) :=
  (canonicalLoopMeasure b v T).map (canonicalCutConfiguration b)

/-- Integration over the two pinned bridges with the cut observable held fixed. -/
theorem lintegral_fixedPermutationLoopMeasure_cut (b : Box) (v : Interaction)
    {t : ℝ} (ht : 0 < t) (σ : Equiv.Perm (Fin b.particles))
    (F : Configuration b → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F p.1.1 ∂fixedPermutationLoopMeasure b v t σ) =
      ∫⁻ p, F p.1 * ENNReal.ofReal (permutationLoopPair b v t σ p) ∂EndpointVolume b := by
  let K := bridgeEndpointKernel b t (interactionPathWeight b v t)
  let R := loopBranchReference b
  have hM : Measurable (fun p : LoopPathSample b ↦ F p.1.1) := hF.comp measurable_fst.fst
  obtain ⟨C, hC, h⟩ := bridgeEndpointKernel_bounded b ht (interactionPathWeight_le_one b v ht.le)
  rw [fixedPermutationLoopMeasure, lintegral_withDensity_eq_lintegral_mul _
    (measurable_loopSampleWeight b v t σ) hM]
  calc
    _ = ∫⁻ p, ∫⁻ r : LoopBranch b × LoopBranch b,
        loopSampleWeight b v t σ (p, r) * F p.1 ∂(R.prod R) ∂EndpointVolume b :=
      lintegral_prod _ ((measurable_loopSampleWeight b v t σ).mul hM).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro p
      let q := (p.1, relabelConfiguration b σ p.2)
      have hW : Measurable (fun r : LoopBranch b × LoopBranch b ↦
          loopBranchWeight b v t p r.1 * loopBranchWeight b v t q r.2) :=
        ((measurable_loopBranchWeight_at b v t p).comp measurable_fst).mul
          ((measurable_loopBranchWeight_at b v t q).comp measurable_snd)
      change (∫⁻ r : LoopBranch b × LoopBranch b,
        (loopBranchWeight b v t p r.1 * loopBranchWeight b v t q r.2) * F p.1 ∂(R.prod R)) =
        F p.1 * ENNReal.ofReal ((K p).toReal * (K q).toReal)
      rw [lintegral_mul_const _ hW, lintegral_prod_mul
        (measurable_loopBranchWeight_at b v t p).aemeasurable
        (measurable_loopBranchWeight_at b v t q).aemeasurable,
        lintegral_loopBranchWeight, lintegral_loopBranchWeight,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal ((h p).trans_lt (lt_top_iff_ne_top.mpr hC)).ne,
        ENNReal.ofReal_toReal ((h q).trans_lt (lt_top_iff_ne_top.mpr hC)).ne, mul_comm]

/-- Inserting a nonnegative position observable gives the factorial-normalized
sum of weighted pairs of half-period transfer kernels. -/
theorem lintegral_permutationLoopMeasure_cut (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (F : Configuration b → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F (canonicalCutConfiguration b p) ∂permutationLoopMeasure b v t) =
      ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin b.particles),
          ∫⁻ p, F p.1 * ENNReal.ofReal (permutationLoopPair b v t σ p) ∂EndpointVolume b := by
  classical
  let f := F ∘ canonicalCutConfiguration b
  have hf : Measurable f := hF.comp (measurable_canonicalCutConfiguration b)
  change (∫⁻ p, f p ∂permutationLoopMeasure b v t) = _
  rw [permutationLoopMeasure, lintegral_smul_measure, smul_eq_mul, lintegral_finsetSum_measure]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  have hσ : Measurable (fun p : LoopPathSample b ↦ (σ, p)) := measurable_const.prodMk measurable_id
  rw [lintegral_map hf hσ]
  exact lintegral_fixedPermutationLoopMeasure_cut b v ht σ F hF

/-- Multiplication by the physical partition function undoes the canonical
normalization for every nonnegative position insertion. -/
theorem canonicalCutLaw_lintegral_mul_partition (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) (F : Configuration b → ℝ≥0∞) (hF : Measurable F) :
    ENNReal.ofReal (interactionPartitionFunction b v T) * (∫⁻ X, F X ∂canonicalCutLaw b v T) =
      ∫⁻ p, F (canonicalCutConfiguration b p) ∂permutationLoopMeasure b v (T.val⁻¹ / 2) := by
  rw [canonicalCutLaw, lintegral_map hF (measurable_canonicalCutConfiguration b),
    canonicalLoopMeasure, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hZ).ne' ENNReal.ofReal_ne_top, one_mul]

/-- The additive position observable associated with a one-body field. -/
def cutFieldSum (b : Box) (ψ : Torus b.side → ℝ) (X : Configuration b) : ℝ :=
  ∑ i, ψ (X i)

theorem measurable_cutFieldSum (b : Box) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) :
    Measurable (cutFieldSum b ψ) :=
  Finset.measurable_fun_sum _ (fun i _ ↦ hψ.comp (measurable_pi_apply i))

theorem cutFieldSum_relabel (b : Box) (ψ : Torus b.side → ℝ)
    (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b) :
    cutFieldSum b ψ (relabelConfiguration b σ X) = cutFieldSum b ψ X := by
  simpa only [cutFieldSum, relabelConfiguration_apply] using Equiv.sum_comp σ (fun i ↦ ψ (X i))

/-- The multiplier on each of the two half-period heat kernels. -/
def cutFieldMultiplier (b : Box) (ψ : Torus b.side → ℝ) (s : ℝ) (X : Configuration b) : ℝ :=
  Real.exp (s * cutFieldSum b ψ X / 2)

theorem measurable_cutFieldMultiplier (b : Box) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (s : ℝ) :
    Measurable (cutFieldMultiplier b ψ s) :=
  (((measurable_cutFieldSum b hψ).const_mul s).div_const 2).exp

theorem cutFieldMultiplier_le (b : Box) {ψ : Torus b.side → ℝ} {C : ℝ} (hC : ∀ x, ψ x ≤ C)
    {s : ℝ} (hs : 0 ≤ s) (X : Configuration b) :
    cutFieldMultiplier b ψ s X ≤ Real.exp (s * ((b.particles : ℝ) * C) / 2) := by
  have hSum : cutFieldSum b ψ X ≤ (b.particles : ℝ) * C := by
    unfold cutFieldSum
    calc
      _ ≤ ∑ _i : Fin b.particles, C := Finset.sum_le_sum fun i _ ↦ hC (X i)
      _ = _ := by simp
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSum hs) (by norm_num))

theorem cutFieldMultiplier_memLp (b : Box) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ)
    {C : ℝ} (hC : ∀ x, ψ x ≤ C) {s : ℝ} (hs : 0 ≤ s) :
    MemLp (fun X ↦ (cutFieldMultiplier b ψ s X : ℂ)) ∞ volume := by
  refine memLp_top_of_bound
    (Complex.continuous_ofReal.measurable.comp (measurable_cutFieldMultiplier b hψ s)).aestronglyMeasurable
    (Real.exp (s * ((b.particles : ℝ) * C) / 2)) (Eventually.of_forall fun X ↦ ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ cutFieldMultiplier b ψ s X from (Real.exp_pos _).le)]
  exact cutFieldMultiplier_le b hC hs X

theorem cutFieldMultiplier_sq (b : Box) (ψ : Torus b.side → ℝ) (s : ℝ) (X : Configuration b) :
    cutFieldMultiplier b ψ s X ^ 2 = Real.exp (s * cutFieldSum b ψ X) := by
  unfold cutFieldMultiplier
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

/-- Heat kernel of a half-period ending at the cut, with multiplication by
the square root of the desired insertion on the output position. -/
def cutFieldKernel (b : Box) (v : Interaction) (t : ℝ) (ψ : Torus b.side → ℝ) (s : ℝ)
    (p : LabelledEndpoints b) : ℝ :=
  cutFieldMultiplier b ψ s p.1 * interactionKernel b v t p

/-- The kernel with the cut insertion represents `M_g A`, where `A` is the
labelled half-period heat operator and `M_g` multiplies by the cut weight. -/
theorem cutFieldTransfer_kernelPairing (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (ψ : Torus b.side → ℝ) (s : ℝ)
    (hw : MemLp (fun X ↦ (cutFieldMultiplier b ψ s X : ℂ)) ∞ volume)
    (f g : ConfigurationL2 b) :
    ⟪f, boundedRealMultiplication (cutFieldMultiplier b ψ s) hw (labelledHeat b v t ht g)⟫_ℂ =
      ∫ p : LabelledEndpoints b, conj (f p.1) * (cutFieldKernel b v t ψ s p : ℂ) * g p.2 ∂EndpointVolume b := by
  let w := cutFieldMultiplier b ψ s
  let M := boundedRealMultiplication w hw
  have hM : ⟪M f, labelledHeat b v t ht g⟫_ℂ = ⟪f, M (labelledHeat b v t ht g)⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_boundedRealMultiplication w hw)) f (labelledHeat b v t ht g)
  change ⟪f, M (labelledHeat b v t ht g)⟫_ℂ = _
  rw [← hM, labelledHeat_kernelPairing b v ht (M f) g]
  have hAE := (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure (Configuration b))) (ν := (volume : Measure (Configuration b)))).ae
    (boundedRealMultiplication_ae w hw f)
  apply integral_congr_ae
  filter_upwards [hAE] with p hp
  change M f p.1 = (w p.1 : ℂ) * f p.1 at hp
  rw [hp, map_mul, Complex.conj_ofReal, cutFieldKernel, Complex.ofReal_mul]
  change (w p.1 : ℂ) * conj (f p.1) * (interactionKernel b v t p : ℂ) * g p.2 =
    conj (f p.1) * ((w p.1 : ℂ) * (interactionKernel b v t p : ℂ)) * g p.2
  ring

/-- The canonical cut exponential moment is the transfer trace built from
two half-period kernels with the square-root insertion. -/
theorem canonicalCutLaw_expFieldSum_eq_cutKernelTrace (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) (ψ : Torus b.side → ℝ) (hψ : Measurable ψ) (s : ℝ) :
    let t := T.val⁻¹ / 2
    ENNReal.ofReal (interactionPartitionFunction b v T) *
        (∫⁻ X, ENNReal.ofReal (Real.exp (s * cutFieldSum b ψ X)) ∂canonicalCutLaw b v T) =
      ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin b.particles), ∫⁻ p,
          ENNReal.ofReal (cutFieldKernel b v t ψ s p *
            cutFieldKernel b v t ψ s (p.1, relabelConfiguration b σ p.2)) ∂EndpointVolume b := by
  intro t
  let F (X : Configuration b) := ENNReal.ofReal (Real.exp (s * cutFieldSum b ψ X))
  have hF : Measurable F := ((measurable_cutFieldSum b hψ).const_mul s).exp.ennreal_ofReal
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
  change ENNReal.ofReal (interactionPartitionFunction b v T) * (∫⁻ X, F X ∂canonicalCutLaw b v T) = _
  rw [canonicalCutLaw_lintegral_mul_partition b v T hZ F hF,
    lintegral_permutationLoopMeasure_cut b v ht F hF]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  apply lintegral_congr
  intro p
  have hSq : F p.1 = ENNReal.ofReal (cutFieldMultiplier b ψ s p.1 ^ 2) :=
    (congrArg ENNReal.ofReal (cutFieldMultiplier_sq b ψ s p.1)).symm
  rw [hSq, ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  unfold cutFieldKernel permutationLoopPair
  ring

/-- The number of labels in a measurable probe region at the cut. -/
def cutProbeCount (b : Box) (D : Set (Torus b.side)) : Configuration b → ℝ :=
  cutFieldSum b (D.indicator fun _ ↦ 1)

theorem measurable_cutProbeCount (b : Box) {D : Set (Torus b.side)} (hD : MeasurableSet D) :
    Measurable (cutProbeCount b D) :=
  measurable_cutFieldSum b (measurable_const.indicator hD)

/-- A nonnegative envelope dominates the count times its lower bound on the probe. -/
theorem cutProbeCount_le_cutFieldSum (b : Box) (D : Set (Torus b.side))
    (ψ : Torus b.side → ℝ) (hψ : ∀ x, 0 ≤ ψ x) {δ : ℝ} (hD : ∀ x ∈ D, δ ≤ ψ x)
    (X : Configuration b) : δ * cutProbeCount b D X ≤ cutFieldSum b ψ X := by
  unfold cutProbeCount cutFieldSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hx : X i ∈ D
  · rw [indicator_of_mem hx, mul_one]
    exact hD _ hx
  · rw [indicator_of_notMem hx, mul_zero]
    exact hψ _

/-- Comparison of the physical probe-count exponential moment with the
one-body envelope moment under the canonical position law. -/
theorem canonicalCutLaw_expProbeCount_le_expFieldSum (b : Box) (v : Interaction) (T : Temperature)
    (D : Set (Torus b.side)) (ψ : Torus b.side → ℝ) (hψ : ∀ x, 0 ≤ ψ x)
    {δ : ℝ} (hD : ∀ x ∈ D, δ ≤ ψ x) {s : ℝ} (hs : 0 ≤ s) :
    (∫⁻ X, ENNReal.ofReal (Real.exp (s * (δ * cutProbeCount b D X))) ∂canonicalCutLaw b v T) ≤
      ∫⁻ X, ENNReal.ofReal (Real.exp (s * cutFieldSum b ψ X)) ∂canonicalCutLaw b v T := by
  apply lintegral_mono
  intro X
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (cutProbeCount_le_cutFieldSum b D ψ hψ hD X) hs))

end
end BoseEinstein
