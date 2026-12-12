import BoseEinstein.ScatteringTrialKernelSeries

/-!
# The physical heat kernel is the pointwise sum of its Fourier series
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ENNReal BigOperators InnerProductSpace ComplexConjugate Topology
open private hasSum_scatteringTorusMode_expansion inner_scatteringSpatialKernelOrbital
  from BoseEinstein.ScatteringTrialKernelCutoffConvergence

noncomputable section

private theorem scatteringThermalStepMass_half_mul (β m : ℝ) :
    scatteringThermalStepMass (β / 2) m * scatteringThermalStepMass (β / 2) m =
      scatteringThermalStepMass β m := by
  unfold scatteringThermalStepMass
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  ring

private theorem lintegral_scaled_pair {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {B : Ω × Ω → ℝ≥0∞} (hB : Measurable B) (hSymm : ∀ x y, B (x, y) = B (y, x))
    (r : ℝ≥0∞) (x y : Ω) :
    (∫⁻ u, (r * B (y, u)) * (r * B (x, u)) ∂μ) =
      (r * r) * (∫⁻ u, B (x, u) * B (u, y) ∂μ) := by
  have hF : Measurable (fun u ↦ B (x, u) * B (u, y)) :=
    (hB.comp (measurable_const.prodMk measurable_id)).mul (hB.comp (measurable_id.prodMk measurable_const))
  rw [← lintegral_const_mul _ hF]
  apply lintegral_congr
  intro u
  rw [hSymm y u]
  ac_rfl

private theorem scatteringSpatialThermalKernel_semigroup (L : SideLength) {β : ℝ} (hβ : 0 < β)
    (m : ℝ) (x y : Torus L) :
    (∫⁻ u, scatteringSpatialThermalKernel L (β / 2) m y u *
      scatteringSpatialThermalKernel L (β / 2) m x u) = scatteringSpatialThermalKernel L β m x y := by
  let t := rescaledKineticCoefficient * (β / 2)
  let r := scatteringThermalStepMass (β / 2) m
  have ht : 0 < t := mul_pos rescaledKineticCoefficient_pos (half_pos hβ)
  calc
    _ = (r * r) * (∫⁻ u, freeTorusHeatKernel L t x u * freeTorusHeatKernel L t u y) :=
      lintegral_scaled_pair volume (measurable_freeTorusHeatKernel L t)
        (freeTorusHeatKernel_symm L t) r x y
    _ = (r * r) * freeTorusHeatKernel L (t + t) x y :=
      congrArg ((r * r) * ·) (lintegral_freeTorusHeatKernel_convolution L ht ht x y)
    _ = _ := by
      rw [show t + t = rescaledKineticCoefficient * β by dsimp [t]; ring,
        show r * r = scatteringThermalStepMass β m from scatteringThermalStepMass_half_mul β m]
      rfl

private theorem scatteringSpatialThermalKernel_ne_top (L : SideLength) {β : ℝ} (hβ : 0 < β)
    (m : ℝ) (x y : Torus L) : scatteringSpatialThermalKernel L β m x y ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (freeTorusHeatKernel_ne_top L (mul_pos rescaledKineticCoefficient_pos hβ) x y)

private theorem inner_half_scatteringSpatialKernelOrbital (L : SideLength) {β : ℝ} (hβ : 0 < β)
    (m : ℝ) (x y : Torus L) :
    ⟪scatteringSpatialKernelOrbital L (half_pos hβ) m y,
      scatteringSpatialKernelOrbital L (half_pos hβ) m x⟫_ℂ =
      ((scatteringSpatialThermalKernel L β m x y).toReal : ℂ) := by
  let u := scatteringSpatialKernelOrbital L (half_pos hβ) m y
  let v := scatteringSpatialKernelOrbital L (half_pos hβ) m x
  let k (x z : Torus L) := scatteringSpatialThermalKernel L (β / 2) m x z
  let F (z : Torus L) := (k y z).toReal * (k x z).toReal
  have h : (fun z ↦ ⟪u z, v z⟫_ℂ) =ᵐ[volume] (fun z ↦ (F z : ℂ)) := by
    filter_upwards [scatteringSpatialKernelOrbital_ae L (half_pos hβ) m y,
      scatteringSpatialKernelOrbital_ae L (half_pos hβ) m x] with z hu hv
    rw [show u z = _ from hu, show v z = _ from hv, RCLike.inner_apply, Complex.conj_ofReal]
    change ((k x z).toReal : ℂ) * (k y z).toReal = F z
    dsimp only [F]
    rw [Complex.ofReal_mul, mul_comm]
  have hFx : Integrable F (volume : Measure (Torus L)) := by
    have hi := (L2.integrable_inner u v).congr h
    exact Complex.reCLM.integrable_comp hi
  have hDensity (z : Torus L) : ENNReal.ofReal (F z) = k y z * k x z := by
    dsimp only [F]
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (scatteringSpatialThermalKernel_ne_top L (half_pos hβ) m y z),
      ENNReal.ofReal_toReal (scatteringSpatialThermalKernel_ne_top L (half_pos hβ) m x z)]
  change ⟪u, v⟫_ℂ = _
  rw [L2.inner_def, integral_congr_ae h, integral_complex_ofReal]
  congr 1
  have hR := ofReal_integral_eq_lintegral_ofReal hFx
    (Eventually.of_forall (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
  simp_rw [hDensity] at hR
  rw [scatteringSpatialThermalKernel_semigroup L hβ m x y] at hR
  exact (ENNReal.toReal_ofReal (integral_nonneg fun _ ↦
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).symm.trans (congrArg ENNReal.toReal hR)

/-- The absolutely summable physical Fourier expansion is valid at
every pair of torus points, including the diagonal used by one-point
loops. -/
theorem tsum_scatteringThermalKernelMode_eq (L : SideLength) {β : ℝ} (hβ : 0 < β) (m : ℝ)
    (x y : Torus L) :
    ∑' k, scatteringThermalKernelMode L β m x y k =
      ((scatteringSpatialThermalKernel L β m x y).toReal : ℂ) := by
  let v := scatteringSpatialKernelOrbital L (half_pos hβ) m x
  let u := scatteringSpatialKernelOrbital L (half_pos hβ) m y
  have hs := (hasSum_scatteringTorusMode_expansion L v).mapL (innerSL ℂ u)
  have h (k : Mode) : (innerSL ℂ u) (⟪scatteringTorusMode L k, v⟫_ℂ • scatteringTorusMode L k) =
      scatteringThermalKernelMode L β m x y k := by
    rw [innerSL_apply_apply, inner_smul_right,
      show ⟪scatteringTorusMode L k, v⟫_ℂ = _ from inner_scatteringSpatialKernelOrbital L (half_pos hβ) m x k,
      ← inner_conj_symm u (scatteringTorusMode L k),
      show ⟪scatteringTorusMode L k, u⟫_ℂ = _ from inner_scatteringSpatialKernelOrbital L (half_pos hβ) m y k,
      map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
    have hq : massiveIdealModeWeight L (β / 2) m k * massiveIdealModeWeight L (β / 2) m k =
        massiveIdealModeWeight L β m k := by
      simp only [massiveIdealModeWeight, ← Real.exp_add]
      congr 1
      unfold idealModeGap
      ring
    have hqC := (Complex.ofReal_mul _ _).symm.trans (congrArg Complex.ofReal hq)
    unfold scatteringThermalKernelMode
    rw [← hqC]
    ring
  have hSum := (hs.congr_fun fun k ↦ (h k).symm).tsum_eq
  exact hSum.trans (inner_half_scatteringSpatialKernelOrbital L hβ m x y)

end
end BoseEinstein

