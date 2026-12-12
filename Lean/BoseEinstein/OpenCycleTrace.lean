import BoseEinstein.BosonicProjection
import BoseEinstein.ModeNumberOperator
import BoseEinstein.ModeProjectionKernel
import BoseEinstein.OccupationKernelTrace

/-!
# The heat-kernel trace with the root open

The permutation closes all endpoints except the selected label. Its
two endpoints are independent integration variables tested against the
one-particle plane wave.
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped ENNReal ComplexConjugate InnerProductSpace

noncomputable section

/-- The two half-period kernels at the open endpoints of a specified label. -/
def openRootPair (b : Box) (v : Interaction) (t : ℝ) (root : Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b) (Y : BathConfiguration b root)
    (x y : Torus b.side) : ℝ :=
  interactionKernel b v t (X, (splitRootConfiguration b root).symm (x, Y)) *
    interactionKernel b v t (X, relabelConfiguration b σ ((splitRootConfiguration b root).symm (y, Y)))

/-- The open path term for one closing permutation and one distinguished label. -/
def openRootModeTerm (b : Box) (v : Interaction) (t : ℝ) (root : Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (q : Mode) (X : Configuration b) : ℂ :=
  ∫ Y : BathConfiguration b root, ∫ x : Torus b.side, ∫ y : Torus b.side,
    planeWave b.side q x * conj (planeWave b.side q y) * (openRootPair b v t root σ X Y x y : ℂ)

private theorem inner_row_labelledModeProjection_relabel (b : Box) (v : Interaction)
    {t : ℝ} (ht : 0 < t) (root : Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (q : Mode) (X : Configuration b) :
    let r := heatKernelRow b v ht X
    ⟪r, labelledModeProjection b root q (relabelL2 b σ r)⟫_ℂ =
      openRootModeTerm b v t root σ q X := by
  let r := heatKernelRow b v ht X
  let K := interactionKernel b v t
  let e := splitRootConfiguration b root
  let R := relabelConfiguration b σ
  let f (Z : Configuration b) : ℂ := (K (X, R Z) : ℂ)
  let μ := (volume : Measure (Torus b.side))
  let ν := (volume : Measure (BathConfiguration b root))
  let hP := (measurePreserving_splitRootConfiguration b root).symm e
  have hf : Measurable f :=
    (Complex.continuous_ofReal.measurable.comp (measurable_interactionKernel b v t)).comp
      (measurable_const.prodMk R.measurable)
  obtain ⟨C, _, hC⟩ := interactionKernel_bounded b v ht
  have hb (Z : Configuration b) : ‖f Z‖ ≤ C := by
    change ‖(K (X, R Z) : ℂ)‖ ≤ C
    rw [Complex.norm_real, Real.norm_of_nonneg (interactionKernel_nonneg b v t _)]
    exact hC _
  have hfLp : MemLp f 2 volume := MemLp.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hb)
  have hR : relabelL2 b σ r = hfLp.toLp f := by
    apply Lp.ext
    have ha := (measurePreserving_relabelConfiguration b σ).quasiMeasurePreserving.ae
      (heatKernelRow_ae b v ht X)
    filter_upwards [relabelL2_ae_eq b σ r, hfLp.coeFn_toLp, ha] with Z hz hfZ hrow
    have hrZ : (fun i ↦ Z (σ i)) = R Z := (funext (relabelConfiguration_apply b σ Z)).symm
    rw [hrZ] at hz
    change r (R Z) = f Z at hrow
    exact hz.trans (hrow.trans hfZ.symm)
  change ⟪r, labelledModeProjection b root q (relabelL2 b σ r)⟫_ℂ = _
  rw [hR]
  let P := labelledModeProjection b root q (hfLp.toLp f)
  let J (Z : Configuration b) := (K (X, Z) : ℂ) * rootModeEvaluation b root q f Z
  have hJ : (fun Z : Configuration b ↦ ⟪r Z, P Z⟫_ℂ) =ᵐ[volume] J := by
    filter_upwards [heatKernelRow_ae b v ht X,
      labelledModeProjection_ae_rootModeEvaluation b root q hf hfLp hb] with Z hr hproj
    rw [RCLike.inner_apply, hr, hproj, Complex.conj_ofReal]
    exact mul_comm _ _
  have hI := (L2.integrable_inner (𝕜 := ℂ) r P).congr hJ
  rw [L2.inner_def]
  calc
    _ = ∫ Z, J Z := integral_congr_ae hJ
    _ = ∫ p, J (e.symm p) ∂μ.prod ν := (hP.integral_comp e.symm.measurableEmbedding J).symm
    _ = ∫ Y, ∫ x, J (e.symm (x, Y)) ∂μ ∂ν :=
      integral_prod_symm _ (hP.integrable_comp_of_integrable hI)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with Y
      apply integral_congr_ae
      filter_upwards with x
      have hE :
          rootModeEvaluation b root q f (e.symm (x, Y)) =
            planeWave b.side q x * rootModeAmplitude b root q f Y := by
        simp only [rootModeEvaluation, e, mergeRootConfiguration_root, MeasurableEquiv.apply_symm_apply]
      dsimp only [J]
      rw [hE, rootModeAmplitude, ← mul_assoc, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      simp only [openRootPair, Complex.ofReal_mul, e, f, R, K]
      ring

/-- The half-period path integrand for a mode, summed over closing permutations
and over the label at which the endpoints are left open. -/
def openCycleModeIntegrand (b : Box) (v : Interaction) (t : ℝ) (q : Mode)
    (X : Configuration b) : ℂ :=
  (b.particles.factorial : ℂ)⁻¹ * ∑ root : Fin b.particles,
    ∑ σ : Equiv.Perm (Fin b.particles), openRootModeTerm b v t root σ q X

private theorem re_openCycleModeIntegrand (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (root : Fin b.particles) (q : Mode) (X : Configuration b) :
    (openCycleModeIntegrand b v t q X).re = (b.particles : ℝ) *
      ‖labelledModeProjection b root q (projectedHeatKernelRow b v ht X).val‖ ^ 2 := by
  let r := heatKernelRow b v ht X
  let u := projectedHeatKernelRow b v ht X
  have hOpen (j : Fin b.particles) :
      ⟪r, labelledModeProjection b j q u.val⟫_ℂ =
        (b.particles.factorial : ℂ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin b.particles), openRootModeTerm b v t j σ q X := by
    change ⟪r, labelledModeProjection b j q ((bosonicSubmodule b).starProjection r)⟫_ℂ = _
    rw [← bosonicSymmetrization_eq_starProjection, bosonicSymmetrization_apply, map_smul,
      map_sum, inner_smul_right, inner_sum]
    exact congrArg (fun z : ℂ ↦ (b.particles.factorial : ℂ)⁻¹ * z)
      (Finset.sum_congr rfl (fun σ _ ↦ inner_row_labelledModeProjection_relabel b v ht j σ q X))
  have h := particles_mul_norm_sq_labelledModeProjection_proj b root q r
  change (b.particles : ℝ) * ‖labelledModeProjection b root q u.val‖ ^ 2 =
    ∑ j : Fin b.particles, (⟪r, labelledModeProjection b j q u.val⟫_ℂ).re at h
  rw [h, openCycleModeIntegrand, Finset.mul_sum]
  simp_rw [hOpen]
  exact map_sum Complex.reCLM _ _

/-- The physical canonical mean of a momentum mode is given by the
factorial-normalized permutation trace with an open distinguished root. -/
theorem canonicalModeMean_mul_partition_eq_openCycle
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    (root : Fin b.particles) (q : Mode) :
    ENNReal.ofReal (interactionPartitionFunction b v T) *
      (∫⁻ n, ENNReal.ofReal (n.counts q : ℝ) ∂
        (canonicalOccupationLaw v b T : Measure (Occupation b.particles))) =
      ∫⁻ X : Configuration b, ENNReal.ofReal ((openCycleModeIntegrand b v (T.val⁻¹ / 2) q X).re) := by
  let t := T.val⁻¹ / 2
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
  rw [canonicalModeMean_mul_partition_eq_integral_projectedRow b v T hZ root q,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro X
  rw [re_openCycleModeIntegrand b v ht root q X, ENNReal.ofReal_mul (Nat.cast_nonneg _)]

end
end BoseEinstein
