import BoseEinstein.FreePathHeat
import BoseEinstein.InteractionEnergy

/-!
# Weighted Brownian paths for bounded repulsion

The soft interaction weight is obtained by integrating the periodized
pair energy along each labelled Brownian path. Applying the two endpoint
maps to multiplication by this weight gives the path pairing.
-/

namespace BoseEinstein

open MeasureTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

/-- The exponential of the time-integrated negative pair energy, with
Brownian path time normalized to the unit interval. -/
def softPathWeight (b : Box) (v : BoundedRepulsion) (t : ℝ)
    (ω : ConfigurationPath b.particles b.side) : ℝ :=
  Real.exp (-t * ∫ s : Time, (Interaction.bounded v).pairEnergy b (ω s))

theorem measurable_softPathWeight (b : Box) (v : BoundedRepulsion) (t : ℝ) :
    Measurable (softPathWeight b v t) := by
  have hcont : Continuous (fun p : ConfigurationPath b.particles b.side × Time ↦ p.1 p.2) := by
    fun_prop
  have hmeas : Measurable (fun p : ConfigurationPath b.particles b.side × Time ↦
      (Interaction.bounded v).pairEnergy b (p.1 p.2)) :=
    ((Interaction.bounded v).measurable_pairEnergy b).comp hcont.measurable
  exact (hmeas.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Time)).measurable.const_mul (-t)).exp

theorem softPathWeight_pos (b : Box) (v : BoundedRepulsion) (t : ℝ)
    (ω : ConfigurationPath b.particles b.side) : 0 < softPathWeight b v t ω :=
  Real.exp_pos _

theorem softPathWeight_le_one (b : Box) (v : BoundedRepulsion) {t : ℝ} (ht : 0 ≤ t)
    (ω : ConfigurationPath b.particles b.side) : softPathWeight b v t ω ≤ 1 :=
  Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
    (integral_nonneg (fun s ↦ (Interaction.bounded v).pairEnergy_nonneg b (ω s))))

private theorem softPathWeight_memLp (b : Box) (v : BoundedRepulsion) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun ω ↦ (softPathWeight b v t ω : ℂ)) ∞ (freePathLaw b.particles b.side t) := by
  refine memLp_top_of_bound
    (Complex.continuous_ofReal.measurable.comp (measurable_softPathWeight b v t)).aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun ω ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (softPathWeight_pos b v t ω)]
    exact softPathWeight_le_one b v ht ω

/-- Multiplication by the soft weight on the free path Hilbert space. -/
def softPathMultiplier (b : Box) (v : BoundedRepulsion) (t : ℝ) (ht : 0 ≤ t) :
    FreePathL2 b.particles b.side t →L[ℂ] FreePathL2 b.particles b.side t :=
  OAI.L2Multiplier.clm _ (softPathWeight_memLp b v ht)

theorem softPathMultiplier_ae_eq (b : Box) (v : BoundedRepulsion) {t : ℝ} (ht : 0 ≤ t)
    (f : FreePathL2 b.particles b.side t) :
    softPathMultiplier b v t ht f =ᵐ[freePathLaw b.particles b.side t]
      fun ω ↦ (softPathWeight b v t ω : ℂ) * f ω :=
  OAI.L2Multiplier.coe_clm _ (softPathWeight_memLp b v ht) f

theorem softPathMultiplier_contraction (b : Box) (v : BoundedRepulsion) (t : ℝ) (ht : 0 ≤ t)
    (f : FreePathL2 b.particles b.side t) : ‖softPathMultiplier b v t ht f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [softPathMultiplier_ae_eq b v ht f] with ω hω
  change ‖softPathMultiplier b v t ht f ω‖ ≤ ‖f ω‖
  rw [hω, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (softPathWeight_pos b v t ω)]
  exact mul_le_of_le_one_left (norm_nonneg _) (softPathWeight_le_one b v ht ω)

/-- The labelled endpoint operator given by soft Brownian path weights. -/
def softPathTransition (b : Box) (v : BoundedRepulsion) (t : ℝ) (ht : 0 ≤ t) :
    ConfigurationL2 b →L[ℂ] ConfigurationL2 b :=
  (endpointPull b.particles b.side t 0).toContinuousLinearMap.adjoint.comp
    ((softPathMultiplier b v t ht).comp (endpointPull b.particles b.side t 1).toContinuousLinearMap)

theorem softPathTransition_pairing (b : Box) (v : BoundedRepulsion) (t : ℝ) (ht : 0 ≤ t)
    (f g : ConfigurationL2 b) :
    ⟪f, softPathTransition b v t ht g⟫_ℂ =
      ∫ ω, conj (f (ω 0)) * (softPathWeight b v t ω : ℂ) * g (ω 1) ∂freePathLaw b.particles b.side t := by
  rw [softPathTransition, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  change ⟪endpointPull b.particles b.side t 0 f,
    softPathMultiplier b v t ht (endpointPull b.particles b.side t 1 g)⟫_ℂ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [endpointPull_ae b.particles b.side t 0 f,
    endpointPull_ae b.particles b.side t 1 g,
    OAI.L2Multiplier.coe_clm _ (softPathWeight_memLp b v ht) (endpointPull b.particles b.side t 1 g)]
    with ω hf hg hw
  change ⟪endpointPull b.particles b.side t 0 f ω,
    softPathMultiplier b v t ht (endpointPull b.particles b.side t 1 g) ω⟫_ℂ = _
  rw [RCLike.inner_apply, hf, softPathMultiplier, hw, hg]
  ring

end
end BoseEinstein
