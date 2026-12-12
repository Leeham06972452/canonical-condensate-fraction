import BoseEinstein.CanonicalTerminalNeumannGibbsDefect
import BoseEinstein.LocalStateTranslationCovariance
import BoseEinstein.SpectralDiagonalCovariance

/-! # Translation covariance of the physical hard-sphere Gibbs eigenstates -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace
open private uniformConfigurationShift measurePreserving_uniformConfigurationShift
  cuttingTranslationL2_isBosonic shift_mem_allowed_iff from BoseEinstein.CuttingTranslations
open private translatedFormState translatedFormState_jet from BoseEinstein.LocalStateTranslationCovariance

noncomputable section

private theorem cuttingTranslationL2_cancel (b : Box) (z : Torus b.side) (u : ConfigurationL2 b) :
    cuttingTranslationL2 b z (cuttingTranslationL2 b (-z) u) = u := by
  apply Lp.ext
  let h := measurePreserving_uniformConfigurationShift b z
  filter_upwards [cuttingTranslationL2_ae b z (cuttingTranslationL2 b (-z) u),
    h.quasiMeasurePreserving.ae (cuttingTranslationL2_ae b (-z) u)] with X h₁ h₂
  rw [h₁]
  change cuttingTranslationL2 b (-z) u (X + uniformConfigurationShift b z) = u X
  rw [h₂]
  congr 1
  funext j
  change (X j + z) + -z = X j
  simp

variable (b : Box) (a : {a : ℝ // 0 < a})

private def hardSphereTranslationLp (z : Torus b.side) (ψ : HardSphereL2 b a.val) : BosonicL2 b :=
  ⟨cuttingTranslationL2 b z ψ.val.val,
    (mem_bosonicSubmodule b _).2 (cuttingTranslationL2_isBosonic b z _
      ((mem_bosonicSubmodule b _).1 ψ.val.property))⟩

private theorem hardSphereTranslationLp_mem (z : Torus b.side) (ψ : HardSphereL2 b a.val) :
    hardSphereTranslationLp b a z ψ ∈ hardSphereSubmodule b a.val := by
  apply (mem_hardSphereSubmodule b a.val _).2
  let h := measurePreserving_uniformConfigurationShift b z
  filter_upwards [cuttingTranslationL2_ae b z ψ.val.val,
    h.quasiMeasurePreserving.ae ((mem_hardSphereSubmodule b a.val _).1 ψ.property)] with X h₁ h₂ hX
  change cuttingTranslationL2 b z ψ.val.val X = 0
  rw [h₁]
  exact h₂ (fun hY ↦ hX ((shift_mem_allowed_iff b (.hardSphere a) z X).1 hY))

private def hardSphereTranslationIsometry (z : Torus b.side) : HardSphereL2 b a.val →ₗᵢ[ℂ] HardSphereL2 b a.val where
  toLinearMap :=
    { toFun := fun ψ ↦ ⟨hardSphereTranslationLp b a z ψ, hardSphereTranslationLp_mem b a z ψ⟩
      map_add' := fun ψ φ ↦ Subtype.ext (Subtype.ext (map_add (cuttingTranslationL2 b z) ψ.val.val φ.val.val))
      map_smul' := fun c ψ ↦ Subtype.ext (Subtype.ext (map_smul (cuttingTranslationL2 b z) c ψ.val.val)) }
  norm_map' := fun ψ ↦ (cuttingTranslationL2 b z).norm_map ψ.val.val

/-- Common torus translation acts unitarily on the actual zero-extended
hard-sphere Hilbert space. -/
def hardSphereTranslation (z : Torus b.side) : HardSphereL2 b a.val ≃ₗᵢ[ℂ] HardSphereL2 b a.val :=
  LinearIsometryEquiv.ofSurjective (hardSphereTranslationIsometry b a z) fun ψ ↦
    ⟨hardSphereTranslationIsometry b a (-z) ψ,
      Subtype.ext (Subtype.ext (cuttingTranslationL2_cancel b z ψ.val.val))⟩

private theorem hardSphereTranslation_val (z : Torus b.side) (ψ : HardSphereL2 b a.val) :
    (hardSphereTranslation b a z ψ).val.val = cuttingTranslationL2 b z ψ.val.val := rfl

set_option maxHeartbeats 650000 in
private theorem hardSphereTranslation_inner_eq_zero_of_energy_ne
    (z : Torus b.side) (i j : HardSphereEigenIndex b a)
    (hE : hardSphereEigenenergy b a i ≠ hardSphereEigenenergy b a j) :
    ⟪hardSphereEigenbasis b a i, hardSphereTranslation b a z (hardSphereEigenbasis b a j)⟫_ℂ = 0 := by
  let ui := hardSphereEigenJet b a i
  let uj := hardSphereEigenJet b a j
  let L := cuttingTranslationL2 b z
  let ti := translatedFormState (b := b) (v := .hardSphere a) (-z) (hardSphereEigenform b a i)
  let tj := translatedFormState (b := b) (v := .hardSphere a) z (hardSphereEigenform b a j)
  have hTi : hilbertJetEquiv b ti.val = cuttingTranslationJet b (-z) ui := translatedFormState_jet _ _
  have hTj : hilbertJetEquiv b tj.val = cuttingTranslationJet b z uj := translatedFormState_jet _ _
  have hTrans (x y : ConfigurationL2 b) :
      ⟪cuttingTranslationL2 b (-z) x, y⟫_ℂ = ⟪x, L y⟫_ℂ := by
    rw [← L.inner_map_map, cuttingTranslationL2_cancel]
  have h₁ := hardSphereEigenform_weakEq b a i tj
  change (∑ p : Direction b, ⟪ui.2 p, (hilbertJetEquiv b tj.val).2 p⟫_ℂ) =
    (hardSphereEigenenergy b a i : ℂ) * ⟪ui.1, (hilbertJetEquiv b tj.val).1⟫_ℂ at h₁
  rw [hTj] at h₁
  change (∑ p : Direction b, ⟪ui.2 p, L (uj.2 p)⟫_ℂ) =
    (hardSphereEigenenergy b a i : ℂ) * ⟪ui.1, L uj.1⟫_ℂ at h₁
  have h₂ := hardSphereEigenform_weakEq b a j ti
  change (∑ p : Direction b, ⟪uj.2 p, (hilbertJetEquiv b ti.val).2 p⟫_ℂ) =
    (hardSphereEigenenergy b a j : ℂ) * ⟪uj.1, (hilbertJetEquiv b ti.val).1⟫_ℂ at h₂
  rw [hTi] at h₂
  change (∑ p : Direction b, ⟪uj.2 p, cuttingTranslationL2 b (-z) (ui.2 p)⟫_ℂ) =
    (hardSphereEigenenergy b a j : ℂ) * ⟪uj.1, cuttingTranslationL2 b (-z) ui.1⟫_ℂ at h₂
  have h₂' := congrArg (starRingEnd ℂ) h₂
  simp only [map_sum, map_mul, Complex.conj_ofReal, inner_conj_symm, hTrans] at h₂'
  have he := h₁.symm.trans h₂'
  have hZero : ⟪ui.1, L uj.1⟫_ℂ = 0 := by
    by_contra hn
    exact hE (Complex.ofReal_injective (mul_right_cancel₀ hn he))
  change ⟪(hardSphereEigenbasis b a i).val.val, (hardSphereTranslation b a z (hardSphereEigenbasis b a j)).val.val⟫_ℂ = 0
  rw [hardSphereTranslation_val]
  simpa only [ui, uj, hardSphereEigenJet_fst, hardSphereEigenvector, L] using hZero

/-- The canonical hard-sphere Gibbs vectors as a finite-energy spectral trial. -/
def canonicalHardSphereSectorTrial (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T) : SectorSpectralTrial b (.hardSphere a) where
  Index := HardSphereEigenIndex b a
  state := hardSphereEigenform b a
  orthonormal_state := by
    have h (i : HardSphereEigenIndex b a) : formEmbedding b (.hardSphere a) (hardSphereEigenform b a i) =
        hardSphereEigenvector b a i := congrArg Subtype.val (hardSphereFormEmbedding_hardSphereEigenform b a i)
    simp only [Function.comp_def, h]
    exact orthonormal_hardSphereEigenvector b a
  weight := gibbsEnergyWeight (hardSphereEigenenergy b a) T
  weight_nonneg := fun i ↦ div_nonneg (boltzmannWeight_pos _ _ i).le hZ.le
  weight_sum := hasSum_gibbsEnergyWeight _ T hZ (hardSphereBoltzmannTrace b a T).1
  energy_summable := by
    change Summable (fun i ↦ gibbsEnergyWeight (hardSphereEigenenergy b a) T i *
      quadraticEnergy b (.hardSphere a) (hardSphereEigenJet b a i))
    simp only [quadraticEnergy_hardSphereEigenJet]
    exact (summable_gibbsEnergyMoment _ T (hardSphereEigenenergy_nonneg b a) hZ
      (hardSphereBoltzmannTrace b a (doubleTemperature T)).1).congr (fun i ↦ mul_comm _ _)

set_option maxHeartbeats 850000 in
/-- The actual hard-sphere Gibbs spectral mixture is covariant on the ambient
wave Hilbert space. Degenerate eigenspaces may mix under the translation. -/
theorem canonicalHardSphereSectorTrial_waveCovariance (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T) :
    (canonicalHardSphereSectorTrial b a T hZ).translationInvariantWaveCovariance := by
  let s := canonicalHardSphereSectorTrial b a T hZ
  let J := ((bosonicSubmodule b).subtypeₗᵢ.comp (hardSphereSubmodule b a.val).subtypeₗᵢ).toContinuousLinearMap
  let E := hardSphereEigenenergy b a
  let p := gibbsEnergyWeight E T
  intro z x
  have hOff (i j : HardSphereEigenIndex b a) (hij : p i ≠ p j) :
      ⟪hardSphereEigenbasis b a i, hardSphereTranslation b a z (hardSphereEigenbasis b a j)⟫_ℂ = 0 := by
    refine hardSphereTranslation_inner_eq_zero_of_energy_ne b a z i j (fun h ↦ hij ?_)
    simp only [p, gibbsEnergyWeight, boltzmannWeight, E, h]
  have hP (i : HardSphereEigenIndex b a) : p i ≤ 1 := le_hasSum s.weight_sum i fun j _ ↦ s.weight_nonneg j
  have h := weightedSpectralCovariance_eq_of_unitary (hardSphereEigenbasis b a) (hardSphereTranslation b a z)
    J p s.weight_nonneg hP hOff x
  change (∑' i : HardSphereEigenIndex b a, p i * ‖⟪x,
       cuttingTranslationL2 b z (formEmbedding b (.hardSphere a) (hardSphereEigenform b a i)).val⟫_ℂ‖ ^ 2) =
     ∑' i : HardSphereEigenIndex b a, p i * ‖⟪x,
       (formEmbedding b (.hardSphere a) (hardSphereEigenform b a i)).val⟫_ℂ‖ ^ 2
  have hWave (i : HardSphereEigenIndex b a) : (formEmbedding b (.hardSphere a) (hardSphereEigenform b a i)).val =
      (hardSphereEigenbasis b a i).val.val := congrArg (fun t : HardSphereL2 b a.val ↦ t.val.val)
        (hardSphereFormEmbedding_hardSphereEigenform b a i)
  simp only [hWave]
  exact h

end
end BoseEinstein
