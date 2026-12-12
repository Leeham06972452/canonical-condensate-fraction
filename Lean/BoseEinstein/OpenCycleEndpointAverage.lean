import BoseEinstein.ZeroModeSpatialKernel
import BoseEinstein.UniformRootContact
import BoseEinstein.Standalone
import BoseEinstein.CrossSiteKernel

/-!
# The endpoint average of the physical open-path kernel

Uniform averaging of the two endpoints gives the condensate density.
Convergence of the box density then transfers a dilute lower bound for
the endpoint average to the required zero-mode fraction.
-/

namespace BoseEinstein

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

noncomputable section

/-- The canonical open-path kernel averaged over two independent
uniform endpoints of the box. -/
def openCycleEndpointAverage (b : Box) (v : Interaction) (T : Temperature) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, canonicalOpenCycleKernel b v T x y ∂uniformInsertedRoot b.side
    ∂uniformInsertedRoot b.side

private theorem condensateDensity_eq_count_div (law : OccupationLaw) (b : Box) (T : Temperature)
    (root : Fin b.particles) :
    condensateDensity law b T = modeMeanCount law b T 0 / b.volume := by
  unfold condensateDensity meanFraction modeMeanCount Box.density
  simp only [Occupation.fraction_zero, integral_div]
  have hN : (b.particles : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.zero_lt_of_lt root.isLt)).ne'
  field_simp [hN, b.volume_pos.ne']

set_option maxHeartbeats 600000 in
/-- The normalized kernel average is the physical zero-mode density. -/
theorem ofReal_canonicalCondensateDensity_eq_openCycleEndpointAverage
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    (root : Fin b.particles) :
    ENNReal.ofReal (condensateDensity (canonicalOccupationLaw v) b T) = openCycleEndpointAverage b v T := by
  let V := ENNReal.ofReal b.volume
  have hv : V ≠ 0 := (ENNReal.ofReal_pos.mpr b.volume_pos).ne'
  have hInv : V⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hv
  have hNorm : ENNReal.ofReal b.volume⁻¹ = V⁻¹ := ENNReal.ofReal_inv_of_pos b.volume_pos
  let K := canonicalOpenCycleKernel b v T
  calc
    _ = ENNReal.ofReal (modeMeanCount (canonicalOccupationLaw v) b T 0 / b.volume) := by
      rw [condensateDensity_eq_count_div _ _ _ root]
    _ = V⁻¹ * ENNReal.ofReal (modeMeanCount (canonicalOccupationLaw v) b T 0) := by
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr b.volume_pos.le), hNorm]
    _ = V⁻¹ * (V⁻¹ * ∫⁻ x, ∫⁻ y, K x y) := by
      rw [canonicalZeroModeCount_eq_lintegral_openCycleKernel b v T hZ root, hNorm]
    _ = _ := by
      unfold openCycleEndpointAverage uniformInsertedRoot
      simp only [lintegral_smul_measure, smul_eq_mul]
      change _ = V⁻¹ * ∫⁻ x, V⁻¹ * ∫⁻ y, K x y
      rw [lintegral_const_mul' _ _ hInv]

set_option maxHeartbeats 600000 in
/-- Lower bounds averaged over distinct endpoint sites give a lower
bound on the physical condensate density. -/
theorem canonicalCondensateDensity_ge_of_distinctSiteKernel {I : Type*} [Fintype I] [DecidableEq I]
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    (root : Fin b.particles) (Q : I → Set (Torus b.side))
    (hQ : ∀ i, MeasurableSet (Q i)) (hDisjoint : Pairwise (Disjoint on Q))
    {c L η : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) (hη : 0 ≤ η) :
    let μ := uniformInsertedRoot b.side
    let K (p : Torus b.side × Torus b.side) := canonicalOpenCycleKernel b v T p.1 p.2
    L ≤ (∑ i, (μ (Q i)).toReal) →
    (∑ i, (μ (Q i)).toReal) ≤ 1 →
    (∀ i, (μ (Q i)).toReal ≤ η) →
    (∀ i j, i ≠ j → ENNReal.ofReal c * (μ (Q i) * μ (Q j)) ≤
      ∫⁻ p in Q i ×ˢ Q j, K p ∂μ.prod μ) →
    c * (L ^ 2 - η) ≤ condensateDensity (canonicalOccupationLaw v) b T := by
  intro μ K hQLower hQTotal hQMax hLower
  have h : Measurable K := (Finset.measurable_fun_sum _ (fun i _ ↦
    Finset.measurable_fun_sum _ (fun σ _ ↦ measurable_openRootDensity b v (T.val⁻¹ / 2) i σ))).const_mul _
  have hSite := crossSiteKernel_lintegral_ge_of_siteMass μ Q hQ hDisjoint K hc hL hη hQLower hQTotal hQMax hLower
  rw [lintegral_prod _ h.aemeasurable] at hSite
  change ENNReal.ofReal (c * (L ^ 2 - η)) ≤ openCycleEndpointAverage b v T at hSite
  rw [← ofReal_canonicalCondensateDensity_eq_openCycleEndpointAverage b v T hZ root] at hSite
  exact (ENNReal.ofReal_le_ofReal_iff (condensateDensity_nonneg _ _ _)).mp hSite

/-- The dilute endpoint lower estimate in condensate-density units. -/
def OpenCycleEndpointLowerEstimate (v : Interaction) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ T : Temperature,
    ∀ᶠ b in thermodynamic ρ, 0 < interactionPartitionFunction b v T ∧
      ENNReal.ofReal (ρ * (idealFraction ρ T - ε)) ≤ openCycleEndpointAverage b v T

/-- The endpoint density bound yields the lower estimate in fraction
units, uniformly in temperature in the dilute limit. -/
theorem zeroModeLowerEstimate_of_openCycleEndpointLowerEstimate (v : Interaction)
    (hK : OpenCycleEndpointLowerEstimate v) : ZeroModeLowerEstimate (canonicalOccupationLaw v) := by
  intro ε hε
  have hHalf : 0 < ε / 2 := div_pos hε (by norm_num)
  filter_upwards [hK (ε / 2) hHalf, self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ρ hρK hρ
  intro T
  have hρ' : 0 < ρ := hρ
  have hGap : ρ < ρ * (1 + ε / 2) := by nlinarith [mul_pos hρ' hHalf]
  have hD := (tendsto_order.1 (tendsto_density_thermodynamic ρ)).2 _ hGap
  filter_upwards [hρK T, hD, eventually_particles_pos hρ'] with b hb hD hN
  let law := canonicalOccupationLaw v
  let u := meanFraction law b T 0
  have hKernel := ofReal_canonicalCondensateDensity_eq_openCycleEndpointAverage b v T hb.1 ⟨0, hN⟩
  have hR := (ENNReal.ofReal_le_ofReal_iff (condensateDensity_nonneg law b T)).mp
    (hb.2.trans_eq hKernel.symm)
  change ρ * (idealFraction ρ T - ε / 2) ≤ b.density * u at hR
  have hu : 0 ≤ u := meanFraction_nonneg law b T 0
  have hu₁ : u ≤ 1 := meanFraction_le_one law b T 0
  have hCompare : b.density * u ≤ ρ * (u + ε / 2) := by
    calc
      _ ≤ (ρ * (1 + ε / 2)) * u := mul_le_mul_of_nonneg_right hD.le hu
      _ = ρ * (u + ε / 2 * u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_of_le_one_right hHalf.le hu₁) _) hρ'.le
  have h := (mul_le_mul_iff_of_pos_left hρ').mp (hR.trans hCompare)
  change idealFraction ρ T ≤ u + ε
  linarith

/-- The verified momentum upper-tail estimate completes the canonical
cutoff law as soon as the physical endpoint lower estimate is available. -/
theorem standaloneTheorem1_of_openCycleEndpointLowerEstimate
    (h : ∀ v : Interaction, OpenCycleEndpointLowerEstimate v) : StandaloneTheorem1 :=
  standaloneTheorem1_iff_zeroModeLowerEstimate.mpr
    (fun v ↦ zeroModeLowerEstimate_of_openCycleEndpointLowerEstimate v (h v))

end
end BoseEinstein
