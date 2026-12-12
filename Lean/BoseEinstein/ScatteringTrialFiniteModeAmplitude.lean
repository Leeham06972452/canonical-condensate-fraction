import BoseEinstein.ScatteringTrialConstantModePosition
import BoseEinstein.ScatteringTrialOccupationMultiplicity

/-!
# Spatial realization of finite coherent modes

The Gaussian oscillator amplitudes use normalized torus plane waves.
The physical Cox intensity therefore has mass equal to the sum of the
squared oscillator amplitudes.
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace ComplexConjugate BigOperators
open private torus_volume_univ from BoseEinstein.ScatteringTrialConstantModePosition

noncomputable section

/-- The coherent intensity amplitude on the torus for a finite set of
normalized Fourier modes. -/
def scatteringFiniteModeAmplitude (L : SideLength) (A : Finset Mode) (z : A → ℂ)
    (x : Torus L) : ℂ := ∑ k : A, z k * planeWave L k.val x

theorem continuous_scatteringFiniteModeAmplitude (L : SideLength) (A : Finset Mode) :
    Continuous (fun p : (A → ℂ) × Torus L ↦ scatteringFiniteModeAmplitude L A p.1 p.2) := by
  have h (k : A) : Continuous (planeWave L k.val) := continuous_const.mul
    (continuous_finsetProd _ (fun j _ ↦ (fourier (k.val j)).continuous.comp (continuous_apply j)))
  exact continuous_finsetSum _ (fun k _ ↦ ((continuous_apply k).comp continuous_fst).mul
    ((h k).comp continuous_snd))

theorem sq_integrable_scatteringFiniteModeAmplitude (L : SideLength) (A : Finset Mode) (z : A → ℂ) :
    Integrable (fun x ↦ ‖scatteringFiniteModeAmplitude L A z x‖ ^ 2) (volume : Measure (Torus L)) := by
  let : IsFiniteMeasure (volume : Measure (Torus L)) :=
    ⟨by rw [torus_volume_univ]; exact ENNReal.ofReal_lt_top⟩
  have h := (continuous_scatteringFiniteModeAmplitude L A).comp
    (continuous_const.prodMk continuous_id : Continuous (fun x : Torus L ↦ (z, x)))
  exact (h.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

set_option maxHeartbeats 1000000 in
/-- The total physical position intensity is the square norm of the
oscillator coefficients for any finite set of Fourier modes. -/
theorem coherentIntensity_scatteringFiniteMode (L : SideLength) (A : Finset Mode) (z : A → ℂ) :
    (coherentIntensity volume (scatteringFiniteModeAmplitude L A z)).real univ = ∑ k : A, ‖z k‖ ^ 2 := by
  let b : Box := ⟨1, L⟩
  let μ : Measure (Torus L) := volume
  let e := MeasurableEquiv.funUnique (Fin 1) (Torus L)
  let v (k : A) := configurationFourierBasis b (fun _ ↦ k.val)
  let U := ∑ k : A, z k • v k
  have hE : MeasurePreserving e (volume : Measure (Configuration b)) μ :=
    volume_preserving_funUnique (Fin 1) (Torus L)
  have hV : Orthonormal ℂ v :=
    (configurationFourierBasis b).orthonormal.comp (fun k : A ↦ fun (_ : Fin 1) ↦ k.val)
      (fun k j h ↦ Subtype.ext (congrFun h 0))
  have hAE : U =ᵐ[volume] fun X : Configuration b ↦ scatteringFiniteModeAmplitude L A z (e X) := by
    have hSum := Lp.coeFn_fun_finsetSum Finset.univ (fun k : A ↦ z k • v k)
    have hZ := ae_all_iff.mpr (fun k : A ↦ Lp.coeFn_smul (z k) (v k))
    have hPlane := ae_all_iff.mpr (fun k : A ↦ configurationFourierBasis_ae_eq b (fun _ ↦ k.val))
    filter_upwards [hSum, hZ, hPlane] with X hSumX hZX hPlaneX
    rw [hSumX]
    unfold scatteringFiniteModeAmplitude
    apply Finset.sum_congr rfl
    intro k _
    rw [hZX k, Pi.smul_apply, smul_eq_mul]
    rw [show v k X = configurationWave b (fun _ ↦ k.val) X from hPlaneX k,
      configurationWave_eq_prod_planeWave, Fin.prod_univ_one]
    rfl
  rw [coherentIntensity_measureReal _ _ (sq_integrable_scatteringFiniteModeAmplitude L A z)
    MeasurableSet.univ, Measure.restrict_univ]
  rw [← hE.integral_comp' (fun x : Torus L ↦ ‖scatteringFiniteModeAmplitude L A z x‖ ^ 2)]
  have hNorm : (fun X : Configuration b ↦ ‖scatteringFiniteModeAmplitude L A z (e X)‖ ^ 2)
      =ᵐ[volume] fun X ↦ ‖U X‖ ^ 2 := hAE.symm.mono (fun _ h ↦ congrArg (fun w : ℂ ↦ ‖w‖ ^ 2) h)
  rw [integral_congr_ae hNorm, integral_lp_norm_sq]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  have hInner := hV.inner_sum z z Finset.univ
  change (⟪U, U⟫_ℂ).re = _
  rw [show ⟪U, U⟫_ℂ = _ from hInner, Complex.re_sum]
  exact Finset.sum_congr rfl (fun k _ ↦ by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re])

end
end BoseEinstein
