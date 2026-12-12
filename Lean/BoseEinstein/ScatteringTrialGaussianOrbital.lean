import BoseEinstein.ScatteringTrialGaussianModes
import BoseEinstein.ScatteringTrialFiniteModeAmplitude

/-!
# Convergence of the physical Gaussian Fourier orbitals
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology

noncomputable section

/-- The physical one-particle position Hilbert space. -/
abbrev ScatteringTorusOrbital (L : SideLength) := Lp ℂ 2 (volume : Measure (Torus L))

local instance (L : SideLength) : MeasurableSpace (ScatteringTorusOrbital L) := borel _

local instance (L : SideLength) : BorelSpace (ScatteringTorusOrbital L) := ⟨rfl⟩

/-- Normalized plane waves regarded as physical one-particle orbitals. -/
def scatteringTorusMode (L : SideLength) (k : Mode) : ScatteringTorusOrbital L :=
  let e := MeasurableEquiv.funUnique (Fin 1) (Torus L)
  Lp.compMeasurePreservingₗᵢ ℂ e.symm ((volume_preserving_funUnique (Fin 1) (Torus L)).symm e)
    (configurationFourierBasis ⟨1, L⟩ (fun _ ↦ k))

theorem scatteringTorusMode_ae (L : SideLength) (k : Mode) :
    scatteringTorusMode L k =ᵐ[volume] planeWave L k := by
  let e := MeasurableEquiv.funUnique (Fin 1) (Torus L)
  let h := (volume_preserving_funUnique (Fin 1) (Torus L)).symm e
  let v := configurationFourierBasis ⟨1, L⟩ (fun _ ↦ k)
  filter_upwards [Lp.coeFn_compMeasurePreserving v h,
    h.quasiMeasurePreserving.ae (configurationFourierBasis_ae_eq ⟨1, L⟩ (fun _ ↦ k))]
    with x hx hv
  rw [show scatteringTorusMode L k x = v (e.symm x) from hx,
    show v (e.symm x) = configurationWave ⟨1, L⟩ (fun _ ↦ k) (e.symm x) from hv,
    configurationWave_eq_prod_planeWave, Fin.prod_univ_one]
  rfl

theorem orthonormal_scatteringTorusMode (L : SideLength) :
    Orthonormal ℂ (scatteringTorusMode L) := by
  let e := MeasurableEquiv.funUnique (Fin 1) (Torus L)
  let W : ConfigurationL2 ⟨1, L⟩ →ₗᵢ[ℂ] ScatteringTorusOrbital L := Lp.compMeasurePreservingₗᵢ ℂ e.symm
    ((volume_preserving_funUnique (Fin 1) (Torus L)).symm e)
  have h := (configurationFourierBasis ⟨1, L⟩).orthonormal.comp
    (fun (k : Mode) (_ : Fin 1) ↦ k) (fun _ _ h ↦ congrFun h 0)
  exact (W.orthonormal_comp_iff).mpr h

/-- Finite Fourier synthesis in the physical position space. -/
def scatteringFiniteTorusOrbital (L : SideLength) (A : Finset Mode) (z : Mode → ℂ) :
    ScatteringTorusOrbital L :=
  ∑ k ∈ A, z k • scatteringTorusMode L k

theorem scatteringFiniteTorusOrbital_ae (L : SideLength) (A : Finset Mode) (z : Mode → ℂ) :
    scatteringFiniteTorusOrbital L A z =ᵐ[volume] scatteringFiniteModeAmplitude L A (A.restrict z) := by
  filter_upwards [Lp.coeFn_finsetSum A (fun k ↦ z k • scatteringTorusMode L k),
    ae_all_iff.mpr (fun k ↦ Lp.coeFn_smul (z k) (scatteringTorusMode L k)),
    ae_all_iff.mpr (scatteringTorusMode_ae L)] with x hx hs hm
  calc
    (scatteringFiniteTorusOrbital L A z) x = ∑ k ∈ A, z k * planeWave L k x := by
      rw [scatteringFiniteTorusOrbital, hx, Finset.sum_apply]
      exact Finset.sum_congr rfl (fun k _ ↦ by rw [hs k, Pi.smul_apply, hm k, smul_eq_mul])
    _ = _ := (Finset.sum_attach A (fun k ↦ z k * planeWave L k x)).symm

theorem measurable_scatteringFiniteTorusOrbital (L : SideLength) (A : Finset Mode) :
    Measurable (scatteringFiniteTorusOrbital L A) :=
  (continuous_finsetSum _ (fun k _ ↦ (continuous_apply k).smul continuous_const)).measurable

/-- The physical Fourier sum of all square-summable coherent amplitudes. -/
def scatteringTorusOrbital (L : SideLength) (z : Mode → ℂ) : ScatteringTorusOrbital L :=
  ∑' k, z k • scatteringTorusMode L k

theorem hasSum_scatteringTorusOrbital (L : SideLength) {z : Mode → ℂ} (hz : Memℓp z 2) :
    HasSum (fun k ↦ z k • scatteringTorusMode L k) (scatteringTorusOrbital L z) := by
  let h := (orthonormal_scatteringTorusMode L).orthogonalFamily.hasSum_linearIsometry (⟨z, hz⟩ : lp (fun _ : Mode ↦ ℂ) 2)
  have hs : Summable (fun k ↦ z k • scatteringTorusMode L k) := by
    simpa only [LinearIsometry.toSpanSingleton_apply] using h.summable
  exact hs.hasSum

theorem tendsto_scatteringFiniteTorusOrbital (L : SideLength) {z : Mode → ℂ} (hz : Memℓp z 2) :
    Tendsto (fun A ↦ scatteringFiniteTorusOrbital L A z) atTop (𝓝 (scatteringTorusOrbital L z)) :=
  hasSum_scatteringTorusOrbital L hz

/-- An increasing exhaustion that retains the displaced constant mode. -/
def scatteringCoherentModeExhaustion (n : ℕ) : Finset Mode :=
  insert 0 ((Finset.range n).preimage Encodable.encode Encodable.encode_injective.injOn)

@[simp] theorem scatteringCoherentModeExhaustion_has_zero (n : ℕ) :
    (0 : Mode) ∈ scatteringCoherentModeExhaustion n := by simp [scatteringCoherentModeExhaustion]

theorem tendsto_scatteringCoherentModeExhaustion :
    Tendsto scatteringCoherentModeExhaustion atTop atTop := by
  apply Monotone.tendsto_atTop_finset
  · intro i j h
    exact Finset.insert_subset_insert _ ((Finset.monotone_preimage Encodable.encode_injective)
      (Finset.range_mono h))
  · intro k
    exact ⟨Encodable.encode k + 1, Finset.mem_insert_of_mem
      (Finset.mem_preimage.mpr (Finset.mem_range.mpr (Nat.lt_succ_self _)))⟩

theorem aemeasurable_scatteringTorusOrbital (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) :
    AEMeasurable (scatteringTorusOrbital L) (scatteringMassiveCoherentModeLaw L β m) := by
  apply aemeasurable_of_tendsto_metrizable_ae (f := fun n ↦
    scatteringFiniteTorusOrbital L (scatteringCoherentModeExhaustion n)) atTop
    (fun n ↦ (measurable_scatteringFiniteTorusOrbital L _).aemeasurable)
  filter_upwards [ae_memℓp_scatteringMassiveCoherentModeLaw L hβ hm] with z hz
  exact (tendsto_scatteringFiniteTorusOrbital L hz).comp tendsto_scatteringCoherentModeExhaustion

end
end BoseEinstein

