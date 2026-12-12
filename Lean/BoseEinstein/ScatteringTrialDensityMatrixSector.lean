import BoseEinstein.ScatteringTrialDensityMatrixTrace
import BoseEinstein.FockSpectralComparison
import BoseEinstein.FormCompact
import BoseEinstein.CuttingPairForm

/-!
# Normalized density matrix in a physical particle sector

The Jastrow-weighted waves are supplied as vectors of the physical form
domain. The trace of their density operator is the sum of their squared
wave norms. Its normalized spectral resolution is a sector trial with
exactly the original weighted quadratic energy divided by this trace.
-/

namespace BoseEinstein

open scoped InnerProductSpace

noncomputable section

variable {ι : Type*} {b : Box} {v : Interaction}

/-- The unnormalized Jastrow trace in the particle sector. -/
def scatteringTrialSectorMass (u : ι → hilbertFormDomain b v) : ℝ :=
  ∑' i, ‖formEmbedding b v (u i)‖ ^ 2

private def scatteringTrialSectorSynthesis (u : ι → hilbertFormDomain b v)
    (hu : Summable fun i ↦ ‖u i‖ ^ 2) := scatteringTrialSynthesis u hu

private def scatteringTrialSectorWaveSynthesis (u : ι → hilbertFormDomain b v)
    (hu : Summable fun i ↦ ‖u i‖ ^ 2) :=
  (formEmbedding b v).comp (scatteringTrialSectorSynthesis u hu)

private theorem scatteringTrialSectorWaveSynthesis_compact (u : ι → hilbertFormDomain b v)
    (hu : Summable fun i ↦ ‖u i‖ ^ 2) :
    IsCompactOperator (scatteringTrialSectorWaveSynthesis u hu) :=
  (isCompactOperator_formEmbedding b v).comp_clm _

/-- The spectral labels of the unnormalized, filtered density. -/
abbrev ScatteringTrialSectorEigenIndex (u : ι → hilbertFormDomain b v)
    (hu : Summable fun i ↦ ‖u i‖ ^ 2) :=
  ScatteringTrialEigenIndex (scatteringTrialSectorWaveSynthesis u hu)

/-- Each density eigenvector lifted to the physical form domain. -/
def scatteringTrialSectorEigenform (u : ι → hilbertFormDomain b v)
    (hu : Summable fun i ↦ ‖u i‖ ^ 2) (i : ScatteringTrialSectorEigenIndex u hu) :
    hilbertFormDomain b v :=
  scatteringTrialEigenform _ (scatteringTrialSectorWaveSynthesis_compact u hu)
    (scatteringTrialSectorSynthesis u hu) i

private theorem scatteringTrialSectorEigenform_orthonormal (u : ι → hilbertFormDomain b v)
    (hu : Summable fun i ↦ ‖u i‖ ^ 2) :
    Orthonormal ℂ (formEmbedding b v ∘ scatteringTrialSectorEigenform u hu) :=
  scatteringTrialEigenform_orthonormal _ _ (scatteringTrialSectorWaveSynthesis_compact u hu)

theorem scatteringTrialSectorEigenvalue_hasSum (u : ι → hilbertFormDomain b v)
    (hu : Summable fun i ↦ ‖u i‖ ^ 2) :
    HasSum (fun i : ScatteringTrialSectorEigenIndex u hu ↦ scatteringTrialEigenvalue i)
      (scatteringTrialSectorMass u) := by
  have h := scatteringTrialSynthesis_map_normSq_hasSum (formEmbedding b v)
    (formEmbedding_injective b v) (isCompactOperator_formEmbedding b v) u hu (formEmbedding b v)
  refine h.congr_fun (fun i ↦ ?_)
  change scatteringTrialEigenvalue i =
    scatteringTrialEigenvalue i * ‖formEmbedding b v (scatteringTrialSectorEigenform u hu i)‖ ^ 2
  rw [show ‖formEmbedding b v (scatteringTrialSectorEigenform u hu i)‖ = 1 from
    (scatteringTrialSectorEigenform_orthonormal u hu).norm_eq_one i, one_pow, mul_one]

private def scatteringTrialPairMap (b : Box) (v : Interaction) :
    hilbertFormDomain b v →L[ℂ] ConfigurationL2 b :=
  (sqrtPairEnergyOperator b v).comp ((bosonicSubmodule b).subtypeL.comp (formEmbedding b v))

private theorem scatteringTrial_quadraticEnergy_eq (x : hilbertFormDomain b v) :
    quadraticEnergy b v (hilbertJetEquiv b x.val) =
      ‖x‖ ^ 2 - ‖formEmbedding b v x‖ ^ 2 + ‖scatteringTrialPairMap b v x‖ ^ 2 := by
  change _ = ‖x.val‖ ^ 2 - ‖(formEmbedding b v x).val‖ ^ 2 + _
  rw [hilbertJet_norm_sq, formEmbedding_val]
  change _ = _ + ‖sqrtPairEnergyOperator b v (hilbertJetEquiv b x.val).1‖ ^ 2
  rw [norm_sqrtPairEnergyOperator_sq]
  unfold quadraticEnergy
  ring

set_option maxHeartbeats 1100000 in
theorem scatteringTrialSectorEnergy_hasSum (u : ι → hilbertFormDomain b v)
    (hu : Summable fun i ↦ ‖u i‖ ^ 2) :
    HasSum (fun i : ScatteringTrialSectorEigenIndex u hu ↦ scatteringTrialEigenvalue i *
        quadraticEnergy b v (hilbertJetEquiv b (scatteringTrialSectorEigenform u hu i).val))
      (∑' i, quadraticEnergy b v (hilbertJetEquiv b (u i).val)) := by
  let J := formEmbedding b v
  let P := scatteringTrialPairMap b v
  have h₁ := scatteringTrialSynthesis_map_normSq_hasSum J (formEmbedding_injective b v)
      (isCompactOperator_formEmbedding b v) u hu (ContinuousLinearMap.id ℂ _)
  have h₂ := scatteringTrialSynthesis_map_normSq_hasSum J (formEmbedding_injective b v)
      (isCompactOperator_formEmbedding b v) u hu J
  have h₃ := scatteringTrialSynthesis_map_normSq_hasSum J (formEmbedding_injective b v)
      (isCompactOperator_formEmbedding b v) u hu P
  have hJ := scatteringTrial_summable_map_normSq u hu J
  have hP := scatteringTrial_summable_map_normSq u hu P
  have hEnergy := ((hu.hasSum.sub hJ.hasSum).add hP.hasSum).congr_fun
    (fun i ↦ scatteringTrial_quadraticEnergy_eq (u i))
  rw [hEnergy.tsum_eq]
  refine ((h₁.sub h₂).add h₃).congr_fun (fun i ↦ ?_)
  change _ = scatteringTrialEigenvalue i * ‖scatteringTrialSectorEigenform u hu i‖ ^ 2 -
    scatteringTrialEigenvalue i * ‖J (scatteringTrialSectorEigenform u hu i)‖ ^ 2 +
    scatteringTrialEigenvalue i * ‖P (scatteringTrialSectorEigenform u hu i)‖ ^ 2
  rw [scatteringTrial_quadraticEnergy_eq, mul_add, mul_sub]
  rfl

/-- Normalize the filtered sector density after diagonalizing it. -/
def scatteringTrialSectorSpectralTrial (u : ι → hilbertFormDomain b v)
    (hu : Summable fun i ↦ ‖u i‖ ^ 2) (hMass : 0 < scatteringTrialSectorMass u) :
    SectorSpectralTrial b v where
  Index := ScatteringTrialSectorEigenIndex u hu
  state := scatteringTrialSectorEigenform u hu
  orthonormal_state := scatteringTrialSectorEigenform_orthonormal u hu
  weight := fun i ↦ scatteringTrialEigenvalue i / scatteringTrialSectorMass u
  weight_nonneg i := div_nonneg
    (scatteringTrialEigenvalue_pos _ (scatteringTrialSectorWaveSynthesis_compact u hu) i).le hMass.le
  weight_sum := by
    simpa only [div_self hMass.ne'] using
      (scatteringTrialSectorEigenvalue_hasSum u hu).div_const (scatteringTrialSectorMass u)
  energy_summable := by
    simpa only [div_mul_eq_mul_div] using
      (scatteringTrialSectorEnergy_hasSum u hu).summable.div_const (scatteringTrialSectorMass u)

theorem scatteringTrialSectorSpectralTrial_energy (u : ι → hilbertFormDomain b v)
    (hu : Summable fun i ↦ ‖u i‖ ^ 2) (hMass : 0 < scatteringTrialSectorMass u) :
    (scatteringTrialSectorSpectralTrial u hu hMass).energy =
      (∑' i, quadraticEnergy b v (hilbertJetEquiv b (u i).val)) / scatteringTrialSectorMass u := by
  have h := ((scatteringTrialSectorEnergy_hasSum u hu).div_const (scatteringTrialSectorMass u)).tsum_eq
  simpa only [SectorSpectralTrial.energy, scatteringTrialSectorSpectralTrial, div_mul_eq_mul_div] using h

end
end BoseEinstein
