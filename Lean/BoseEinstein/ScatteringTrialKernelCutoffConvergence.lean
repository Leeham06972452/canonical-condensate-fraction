import BoseEinstein.ScatteringTrialThermalKernelFourier
import BoseEinstein.ScatteringTrialGaussianOrbital
import BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss
import BoseEinstein.ScatteringTrialSpatialListIntensity

/-!
# Fourier cutoffs converge to the physical massive thermal kernel
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ENNReal BigOperators InnerProductSpace ComplexConjugate Topology
open private exists_freeTorusHeatKernel_fixedSide_bound
  from BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss
open private torus_volume_univ from BoseEinstein.ScatteringTrialConstantModePosition

noncomputable section

private theorem measurable_scatteringKernel_row (L : SideLength) (β m : ℝ) (x : Torus L) :
    Measurable (fun y ↦ (scatteringSpatialThermalKernel L β m x y).toReal : Torus L → ℝ) :=
  ((measurable_scatteringSpatialThermalKernel L β m).comp
    (measurable_const.prodMk measurable_id)).ennreal_toReal

private theorem memLp_scatteringKernel_row (L : SideLength) {β : ℝ} (hβ : 0 < β) (m : ℝ) (x : Torus L) :
    MemLp (fun y ↦ ((scatteringSpatialThermalKernel L β m x y).toReal : ℂ)) 2
      (volume : Measure (Torus L)) := by
  let : IsFiniteMeasure (volume : Measure (Torus L)) :=
    ⟨by rw [torus_volume_univ]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨C, hC, hBound⟩ := exists_freeTorusHeatKernel_fixedSide_bound L
    (mul_pos rescaledKineticCoefficient_pos hβ)
  apply MemLp.of_bound ((Complex.continuous_ofReal.measurable.comp
    (measurable_scatteringKernel_row L β m x)).aestronglyMeasurable)
    (Real.exp (-(β * m)) * C.toReal)
  filter_upwards with y
  change ‖((scatteringSpatialThermalKernel L β m x y).toReal : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, scatteringSpatialThermalKernel,
    ENNReal.toReal_mul, scatteringThermalStepMass, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono hC (hBound x y))
    (Real.exp_nonneg _)

/-- The physical massive heat-kernel row as an element of the
one-particle position Hilbert space. -/
def scatteringSpatialKernelOrbital (L : SideLength) {β : ℝ} (hβ : 0 < β) (m : ℝ) (x : Torus L) :
    ScatteringTorusOrbital L :=
  (memLp_scatteringKernel_row L hβ m x).toLp
    (fun y ↦ ((scatteringSpatialThermalKernel L β m x y).toReal : ℂ))

theorem scatteringSpatialKernelOrbital_ae (L : SideLength) {β : ℝ} (hβ : 0 < β) (m : ℝ) (x : Torus L) :
    scatteringSpatialKernelOrbital L hβ m x =ᵐ[volume]
      (fun y ↦ ((scatteringSpatialThermalKernel L β m x y).toReal : ℂ)) :=
  (memLp_scatteringKernel_row L hβ m x).coeFn_toLp

private theorem inner_scatteringSpatialKernelOrbital (L : SideLength) {β : ℝ} (hβ : 0 < β)
    (m : ℝ) (x : Torus L) (k : Mode) :
    ⟪scatteringTorusMode L k, scatteringSpatialKernelOrbital L hβ m x⟫_ℂ =
      (massiveIdealModeWeight L β m k : ℂ) * conj (planeWave L k x) := by
  rw [← inner_conj_symm (scatteringTorusMode L k), L2.inner_def]
  have h : (fun y ↦ ⟪scatteringSpatialKernelOrbital L hβ m x y, scatteringTorusMode L k y⟫_ℂ) =ᵐ[volume]
      (fun y ↦ (Real.exp (-(β * m)) : ℂ) *
        ((freeTorusHeatKernel L (rescaledKineticCoefficient * β) x y).toReal * planeWave L k y)) := by
    filter_upwards [scatteringSpatialKernelOrbital_ae L hβ m x, scatteringTorusMode_ae L k] with y hr hw
    rw [hr, hw, RCLike.inner_apply, Complex.conj_ofReal, scatteringSpatialThermalKernel,
      ENNReal.toReal_mul, scatteringThermalStepMass, ENNReal.toReal_ofReal (Real.exp_nonneg _),
      Complex.ofReal_mul]
    ring
  rw [integral_congr_ae h, integral_massiveFreeTorusHeatKernel_mul_planeWave L hβ m k x,
    map_mul, Complex.conj_ofReal]

private theorem hasSum_scatteringTorusMode_expansion (L : SideLength) (u : ScatteringTorusOrbital L) :
    HasSum (fun k : Mode ↦ ⟪scatteringTorusMode L k, u⟫_ℂ • scatteringTorusMode L k) u := by
  let e := MeasurableEquiv.funUnique (Fin 1) (Torus L)
  let he := volume_preserving_funUnique (Fin 1) (Torus L)
  let V : ScatteringTorusOrbital L →ₗᵢ[ℂ] ConfigurationL2 ⟨1, L⟩ :=
    Lp.compMeasurePreservingₗᵢ ℂ e he
  let W : ConfigurationL2 ⟨1, L⟩ →ₗᵢ[ℂ] ScatteringTorusOrbital L :=
    Lp.compMeasurePreservingₗᵢ ℂ e.symm (he.symm e)
  let E : Mode ≃ ModeAssignment 1 := (Equiv.funUnique (Fin 1) Mode).symm
  let B := configurationFourierBasis ⟨1, L⟩
  have hWV : W (V u) = u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (V u) (he.symm e),
      (he.symm e).quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving u he)] with x h₁ h₂
    rw [show W (V u) x = V u (e.symm x) from h₁,
      show V u (e.symm x) = u (e (e.symm x)) from h₂, e.apply_symm_apply]
  have hs : HasSum (fun k : Mode ↦ ⟪B (E k), V u⟫_ℂ • B (E k)) (V u) := by
    refine (E.hasSum_iff.mpr (B.hasSum_repr (V u))).congr_fun (fun k ↦ ?_)
    change _ = B.repr (V u) (E k) • B (E k)
    rw [B.repr_apply_apply]
  have h : HasSum (fun k ↦ W (⟪B (E k), V u⟫_ℂ • B (E k))) (W (V u)) :=
    hs.mapL W.toContinuousLinearMap
  rw [hWV] at h
  refine h.congr_fun (fun k ↦ ?_)
  have hMode : W (B (E k)) = scatteringTorusMode L k := rfl
  have hCoeff : ⟪B (E k), V u⟫_ℂ = ⟪scatteringTorusMode L k, u⟫_ℂ := by
    rw [← W.inner_map_map, hMode, hWV]
  change _ = W (⟪B (E k), V u⟫_ℂ • B (E k))
  rw [map_smul, hCoeff, hMode]

/-- The exact finite Fourier rows converge in physical torus
`L²` to the nonnegative massive heat kernel. -/
theorem tendsto_scatteringFiniteKernelOrbital (L : SideLength) {β : ℝ} (hβ : 0 < β)
    (m : ℝ) (x : Torus L) :
    Tendsto (fun A : Finset Mode ↦ scatteringFiniteTorusOrbital L A
      (fun k ↦ (massiveIdealModeWeight L β m k : ℂ) * conj (planeWave L k x)))
      atTop (𝓝 (scatteringSpatialKernelOrbital L hβ m x)) := by
  have h := hasSum_scatteringTorusMode_expansion L (scatteringSpatialKernelOrbital L hβ m x)
  change HasSum (fun k ↦ ((massiveIdealModeWeight L β m k : ℂ) * conj (planeWave L k x)) •
    scatteringTorusMode L k) (scatteringSpatialKernelOrbital L hβ m x)
  simpa only [inner_scatteringSpatialKernelOrbital] using h

end
end BoseEinstein

