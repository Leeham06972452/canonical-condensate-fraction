import BoseEinstein.CanonicalHardSphereTranslationCovariance
import BoseEinstein.LocalStateWeylOccupationPhase

/-! # Translation covariance of the physical bounded-repulsion Gibbs state -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace
open private uniformConfigurationShift measurePreserving_uniformConfigurationShift
  cuttingTranslationL2_isBosonic pairEnergy_uniformConfigurationShift from BoseEinstein.CuttingTranslations
open private cuttingTranslationL2_cancel from BoseEinstein.CanonicalHardSphereTranslationCovariance

noncomputable section

variable (b : Box)

private def bosonicTranslationIsometry (z : Torus b.side) : BosonicL2 b →ₗᵢ[ℂ] BosonicL2 b where
  toLinearMap :=
    { toFun := fun ψ ↦ ⟨cuttingTranslationL2 b z ψ.val,
        (mem_bosonicSubmodule b _).2 (cuttingTranslationL2_isBosonic b z _
          ((mem_bosonicSubmodule b _).1 ψ.property))⟩
      map_add' := fun ψ φ ↦ Subtype.ext (map_add (cuttingTranslationL2 b z) ψ.val φ.val)
      map_smul' := fun c ψ ↦ Subtype.ext (map_smul (cuttingTranslationL2 b z) c ψ.val) }
  norm_map' := fun ψ ↦ (cuttingTranslationL2 b z).norm_map ψ.val

/-- Common position translation as a unitary on the actual bosonic Hilbert space. -/
def bosonicTranslation (z : Torus b.side) : BosonicL2 b ≃ₗᵢ[ℂ] BosonicL2 b :=
  LinearIsometryEquiv.ofSurjective (bosonicTranslationIsometry b z) fun ψ ↦
    ⟨bosonicTranslationIsometry b (-z) ψ, Subtype.ext (cuttingTranslationL2_cancel b z ψ.val)⟩

theorem bosonicTranslation_val (z : Torus b.side) (ψ : BosonicL2 b) :
    (bosonicTranslation b z ψ).val = cuttingTranslationL2 b z ψ.val := rfl

private def occupationTranslationPhase (z : Torus b.side) (n : Occupation b.particles) : ℂ :=
  physicalMomentumCharacter b.side (occupationTotalMomentum n) z

private theorem bosonicTranslation_occupationBasis (z : Torus b.side) (n : Occupation b.particles) :
    bosonicTranslation b z (occupationBasis b n) = occupationTranslationPhase b z n • occupationBasis b n := by
  apply Subtype.ext
  rw [bosonicTranslation_val, occupationBasis_apply]
  exact cuttingTranslationL2_occupationWave b z n

private theorem norm_occupationTranslationPhase (z : Torus b.side) (n : Occupation b.particles) :
    ‖occupationTranslationPhase b z n‖ ≤ 1 := by
  have h := congrArg norm (bosonicTranslation_occupationBasis b z n)
  rw [LinearIsometryEquiv.norm_map, norm_smul, (occupationBasis b).orthonormal.norm_eq_one, mul_one] at h
  exact h.ge

private theorem repr_bosonicTranslation (z : Torus b.side) (ψ : BosonicL2 b) (n : Occupation b.particles) :
    (occupationBasis b).repr (bosonicTranslation b z ψ) n =
      occupationTranslationPhase b z n * (occupationBasis b).repr ψ n := by
  let A := occupationBasis b
  let U := (bosonicTranslation b z).toLinearIsometry.toContinuousLinearMap
  let D := diagonalInBasis A (occupationTranslationPhase b z) zero_le_one (norm_occupationTranslationPhase b z)
  have h : U = D := by
    apply ContinuousLinearMap.ext_on (s := range A)
    · rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, A.dense_span]
      rfl
    · rintro _ ⟨k, rfl⟩
      change bosonicTranslation b z (occupationBasis b k) = D (A k)
      change bosonicTranslation b z (occupationBasis b k) =
        diagonalInBasis A (occupationTranslationPhase b z) zero_le_one (norm_occupationTranslationPhase b z) (A k)
      rw [bosonicTranslation_occupationBasis, diagonalInBasis_apply_basis]
  have hψ : bosonicTranslation b z ψ = D ψ := congrArg (fun L : BosonicL2 b →L[ℂ] BosonicL2 b ↦ L ψ) h
  rw [hψ]
  exact repr_diagonalInBasis_apply _ _ _ _ _ _

private theorem bosonicTranslation_mem_freeDomain (z : Torus b.side) (ψ : (freeHamiltonian b).domain) :
    bosonicTranslation b z ψ.val ∈ (freeHamiltonian b).domain := by
  let A := occupationBasis b
  let y := diagonalLp (occupationTranslationPhase b z) zero_le_one (norm_occupationTranslationPhase b z)
    (A.repr (freeHamiltonian b ψ))
  change Memℓp (fun n ↦ (occupationKineticEnergy b.side n : ℂ) *
    A.repr (bosonicTranslation b z ψ.val) n) 2
  have hy (n : Occupation b.particles) : y n = (occupationKineticEnergy b.side n : ℂ) *
      A.repr (bosonicTranslation b z ψ.val) n := by
    rw [show y n = occupationTranslationPhase b z n * A.repr (freeHamiltonian b ψ) n from
      diagonalLp_apply_apply _ _ _ _ _]
    change occupationTranslationPhase b z n * (occupationBasis b).repr (freeHamiltonian b ψ) n =
      (occupationKineticEnergy b.side n : ℂ) * (occupationBasis b).repr (bosonicTranslation b z ψ.val) n
    rw [repr_freeHamiltonian_apply, repr_bosonicTranslation, mul_left_comm]
  exact (funext hy) ▸ y.property

private theorem freeHamiltonian_bosonicTranslation (z : Torus b.side) (x : (freeHamiltonian b).domain) :
    freeHamiltonian b ⟨bosonicTranslation b z x.val, bosonicTranslation_mem_freeDomain b z x⟩ =
      bosonicTranslation b z (freeHamiltonian b x) := by
  apply (occupationBasis b).repr.injective
  apply lp.ext
  funext n
  rw [repr_freeHamiltonian_apply, repr_bosonicTranslation, repr_bosonicTranslation,
    repr_freeHamiltonian_apply, mul_left_comm]

private theorem bosonicPairOperator_bosonicTranslation (v : BoundedRepulsion) (z : Torus b.side) (x : BosonicL2 b) :
    bosonicPairOperator b (.bounded v) (bosonicTranslation b z x) =
      bosonicTranslation b z (bosonicPairOperator b (.bounded v) x) := by
  apply Subtype.ext
  change pairInteractionOperator b (.bounded v) (cuttingTranslationL2 b z x.val) =
    cuttingTranslationL2 b z (pairInteractionOperator b (.bounded v) x.val)
  apply Lp.ext
  let h := measurePreserving_uniformConfigurationShift b z
  filter_upwards [pairInteractionOperator_ae_eq b (.bounded v) (cuttingTranslationL2 b z x.val),
    cuttingTranslationL2_ae b z x.val,
    cuttingTranslationL2_ae b z (pairInteractionOperator b (.bounded v) x.val),
    h.quasiMeasurePreserving.ae (pairInteractionOperator_ae_eq b (.bounded v) x.val)] with X h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃]
  change (↑((Interaction.bounded v).pairEnergy b X) : ℂ) * x.val (X + uniformConfigurationShift b z) =
    pairInteractionOperator b (.bounded v) x.val (X + uniformConfigurationShift b z)
  rw [h₄, pairEnergy_uniformConfigurationShift]

set_option maxHeartbeats 650000 in
private theorem bosonicTranslation_boundedEigenbasis_inner_eq_zero_of_energy_ne
    (v : BoundedRepulsion) (z : Torus b.side) (i j : BoundedEigenIndex b v)
    (he : boundedEigenenergy b v i ≠ boundedEigenenergy b v j) :
    ⟪boundedEigenbasis b v i, bosonicTranslation b z (boundedEigenbasis b v j)⟫_ℂ = 0 := by
  let Xi (k : BoundedEigenIndex b v) : (boundedHamiltonian b v).domain :=
    ⟨boundedEigenbasis b v k, boundedEigenbasis_mem_boundedHamiltonianDomain b v k⟩
  let U := bosonicTranslation b z
  let y : (boundedHamiltonian b v).domain := ⟨U (Xi j).val, bosonicTranslation_mem_freeDomain b z (Xi j)⟩
  have hy : boundedHamiltonian b v y = (boundedEigenenergy b v j : ℂ) • y.val := by
    have hFree : freeHamiltonian b (y : (freeHamiltonian b).domain) = U (freeHamiltonian b (Xi j)) :=
      freeHamiltonian_bosonicTranslation b z (Xi j)
    have hPair : bosonicPairOperator b (.bounded v) y.val = U (bosonicPairOperator b (.bounded v) (Xi j).val) :=
      bosonicPairOperator_bosonicTranslation b v z (Xi j).val
    calc
      _ = U (freeHamiltonian b (Xi j)) + U (bosonicPairOperator b (.bounded v) (Xi j).val) := by
        rw [boundedHamiltonian_apply, hFree, hPair]
      _ = U (boundedHamiltonian b v (Xi j)) := (map_add U _ _).symm
      _ = U ((boundedEigenenergy b v j : ℂ) • (Xi j).val) :=
        congrArg U (boundedHamiltonian_boundedEigenbasis b v j)
      _ = _ := map_smul U _ _
  have h := boundedHamiltonian_isFormalAdjoint b v (Xi i) y
  change ⟪boundedHamiltonian b v (Xi i), y.val⟫_ℂ = ⟪(Xi i).val, boundedHamiltonian b v y⟫_ℂ at h
  rw [hy, boundedHamiltonian_boundedEigenbasis] at h
  change ⟪(boundedEigenenergy b v i : ℂ) • boundedEigenbasis b v i, y.val⟫_ℂ =
    ⟪boundedEigenbasis b v i, (boundedEigenenergy b v j : ℂ) • y.val⟫_ℂ at h
  rw [inner_smul_left (𝕜 := ℂ) (boundedEigenbasis b v i) y.val (boundedEigenenergy b v i : ℂ),
    inner_smul_right (𝕜 := ℂ) (boundedEigenbasis b v i) y.val (boundedEigenenergy b v j : ℂ),
    Complex.conj_ofReal] at h
  by_contra hc
  exact he (Complex.ofReal_injective (mul_right_cancel₀ hc h))

private def canonicalBoundedForm (v : BoundedRepulsion) (i : BoundedEigenIndex b v) :
    hilbertFormDomain b (.bounded v) :=
  ⟨(hilbertJetEquiv b).symm (boundedEigenJet b v i), (mem_hilbertFormDomain b (.bounded v) _).2 (by
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact boundedEigenJet_mem_formDomain b v i)⟩

private theorem canonicalBoundedForm_jet (v : BoundedRepulsion) (i : BoundedEigenIndex b v) :
    hilbertJetEquiv b (canonicalBoundedForm b v i).val = boundedEigenJet b v i := (hilbertJetEquiv b).apply_symm_apply _

private theorem canonicalBoundedForm_wave (v : BoundedRepulsion) (i : BoundedEigenIndex b v) :
    formEmbedding b (.bounded v) (canonicalBoundedForm b v i) = boundedEigenbasis b v i := by
  apply Subtype.ext
  rw [formEmbedding_val, canonicalBoundedForm_jet, boundedEigenJet_fst]

/-- The canonical bounded-interaction Gibbs vectors as a finite-energy spectral trial. -/
def canonicalBoundedSectorTrial (v : BoundedRepulsion) (T : Temperature) : SectorSpectralTrial b (.bounded v) where
  Index := BoundedEigenIndex b v
  state := canonicalBoundedForm b v
  orthonormal_state := by simp only [Function.comp_def, canonicalBoundedForm_wave]; exact (boundedEigenbasis b v).orthonormal
  weight := gibbsEnergyWeight (boundedEigenenergy b v) T
  weight_nonneg := fun i ↦ div_nonneg (boltzmannWeight_pos _ _ i).le (boundedPartitionFunction_pos b v T).le
  weight_sum := hasSum_gibbsEnergyWeight _ T (boundedPartitionFunction_pos b v T) (boundedBoltzmannTrace b v T).1
  energy_summable := by
    simp only [canonicalBoundedForm_jet, quadraticEnergy_boundedEigenJet]
    exact (summable_gibbsEnergyMoment _ T (boundedEigenenergy_nonneg b v) (boundedPartitionFunction_pos b v T)
      (boundedBoltzmannTrace b v (doubleTemperature T)).1).congr (fun i ↦ mul_comm _ _)

set_option maxHeartbeats 850000 in
/-- The actual bounded-interaction Gibbs spectral mixture has stationary
physical wave covariance, including within degenerate eigenspaces. -/
theorem canonicalBoundedSectorTrial_waveCovariance (v : BoundedRepulsion) (T : Temperature) :
    (canonicalBoundedSectorTrial b v T).translationInvariantWaveCovariance := by
  let s := canonicalBoundedSectorTrial b v T
  let G := (bosonicSubmodule b).subtypeL
  let E := boundedEigenenergy b v
  let p := gibbsEnergyWeight E T
  intro z x
  have hOff (i j : BoundedEigenIndex b v) (hij : p i ≠ p j) :
      ⟪boundedEigenbasis b v i, bosonicTranslation b z (boundedEigenbasis b v j)⟫_ℂ = 0 := by
    refine bosonicTranslation_boundedEigenbasis_inner_eq_zero_of_energy_ne b v z i j (fun h ↦ hij ?_)
    simp only [p, gibbsEnergyWeight, boltzmannWeight, E, h]
  have hP (i : BoundedEigenIndex b v) : p i ≤ 1 := le_hasSum s.weight_sum i fun j _ ↦ s.weight_nonneg j
  have h := weightedSpectralCovariance_eq_of_unitary (boundedEigenbasis b v) (bosonicTranslation b z)
    G p s.weight_nonneg hP hOff x
  change (∑' i : BoundedEigenIndex b v, p i * ‖⟪x,
       cuttingTranslationL2 b z (formEmbedding b (.bounded v) (canonicalBoundedForm b v i)).val⟫_ℂ‖ ^ 2) =
     ∑' i : BoundedEigenIndex b v, p i * ‖⟪x,
       (formEmbedding b (.bounded v) (canonicalBoundedForm b v i)).val⟫_ℂ‖ ^ 2
  simp only [canonicalBoundedForm_wave]
  exact h

end
end BoseEinstein
