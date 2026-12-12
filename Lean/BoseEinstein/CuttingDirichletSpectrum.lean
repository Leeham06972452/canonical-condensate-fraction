import BoseEinstein.CuttingFormEmbedding
import BoseEinstein.CuttingPairForm
import BoseEinstein.CuttingRetainedForm

/-!
# Spectrum of the Dirichlet output

The interior form uses the physical kinetic and pair energies, with
support restricted to the interior chart. Its compact shifted resolvent
diagonalizes this restricted form in every particle-number sector.
-/

namespace BoseEinstein

open scoped InnerProductSpace

noncomputable section

set_option maxHeartbeats 450000

private def cuttingDirichletProjection (b : Box) : HilbertJet b →L[ℂ] ConfigurationL2 b :=
  (ContinuousLinearMap.fst ℂ _ _).comp (hilbertJetEquiv b).toContinuousLinearMap

private def cuttingDirichletPotential (b : Box) (v : Interaction) : HilbertJet b →L[ℂ] ConfigurationL2 b :=
  (sqrtPairEnergyOperator b v).comp (cuttingDirichletProjection b)

private abbrev DirichletGraphAmbient (b : Box) :=
  WithLp 2 (HilbertJet b × ConfigurationL2 b)

/-- The closed Dirichlet form with the interaction included in the norm. -/
def CuttingDirichletWeightedForm (b : Box) (v : Interaction) (w : ℝ) :
    Submodule ℂ (DirichletGraphAmbient b) :=
  formPotentialGraph (cuttingDirichletPotential b v) ⊓
    (cuttingDirichletDomain b v w).comap (WithLp.fstL 2 ℂ (HilbertJet b) (ConfigurationL2 b)).toLinearMap

instance (b : Box) (v : Interaction) (w : ℝ) : NormedAddCommGroup (CuttingDirichletWeightedForm b v w) :=
  Submodule.normedAddCommGroup (CuttingDirichletWeightedForm b v w)

instance (b : Box) (v : Interaction) (w : ℝ) : InnerProductSpace ℂ (CuttingDirichletWeightedForm b v w) :=
  Submodule.innerProductSpace (CuttingDirichletWeightedForm b v w)

instance (b : Box) (v : Interaction) (w : ℝ) : CompleteSpace (CuttingDirichletWeightedForm b v w) := by
  have h : IsClosed (CuttingDirichletWeightedForm b v w : Set (DirichletGraphAmbient b)) :=
    (isClosed_formPotentialGraph (cuttingDirichletPotential b v)).inter
      ((isClosed_cuttingDirichletDomain b v w).preimage (WithLp.fstL 2 ℂ (HilbertJet b) (ConfigurationL2 b)).continuous)
  exact h.isComplete.completeSpace_coe

private def cuttingDirichletWeightedInclusion (b : Box) (v : Interaction) (w : ℝ) :
    CuttingDirichletWeightedForm b v w →L[ℂ] hilbertFormDomain b v :=
  ((WithLp.fstL 2 ℂ (HilbertJet b) (ConfigurationL2 b)).comp (CuttingDirichletWeightedForm b v w).subtypeL).codRestrict
    _ (fun u ↦ cuttingDirichletDomain_le_hilbertFormDomain b v w u.property.2)

private def cuttingDirichletWeightedEmbedding (b : Box) (v : Interaction) (w : ℝ) :
    CuttingDirichletWeightedForm b v w →L[ℂ] ConfigurationL2 b :=
  ((bosonicSubmodule b).subtypeL.comp (formEmbedding b v)).comp (cuttingDirichletWeightedInclusion b v w)

def CuttingDirichletWaveSpace (b : Box) (v : Interaction) (w : ℝ) : Submodule ℂ (ConfigurationL2 b) :=
  (cuttingDirichletWeightedEmbedding b v w).toLinearMap.range.topologicalClosure

instance (b : Box) (v : Interaction) (w : ℝ) : NormedAddCommGroup (CuttingDirichletWaveSpace b v w) :=
  Submodule.normedAddCommGroup (CuttingDirichletWaveSpace b v w)

instance (b : Box) (v : Interaction) (w : ℝ) : InnerProductSpace ℂ (CuttingDirichletWaveSpace b v w) :=
  Submodule.innerProductSpace (CuttingDirichletWaveSpace b v w)

instance (b : Box) (v : Interaction) (w : ℝ) : CompleteSpace (CuttingDirichletWaveSpace b v w) :=
  (cuttingDirichletWeightedEmbedding b v w).toLinearMap.range.isClosed_topologicalClosure.isComplete.completeSpace_coe

/-- The Dirichlet embedding into the wave space of its closed form. -/
def cuttingDirichletEmbedding (b : Box) (v : Interaction) (w : ℝ) :
    CuttingDirichletWeightedForm b v w →L[ℂ] CuttingDirichletWaveSpace b v w :=
  (cuttingDirichletWeightedEmbedding b v w).codRestrict (CuttingDirichletWaveSpace b v w)
    (fun u ↦ Submodule.le_topologicalClosure _ ⟨u, rfl⟩)

private theorem denseRange_cuttingDirichletEmbedding (b : Box) (v : Interaction) (w : ℝ) :
    DenseRange (cuttingDirichletEmbedding b v w) := by
  rw [denseRange_iff_closure_range]
  have h : Subtype.val '' Set.range (cuttingDirichletEmbedding b v w) =
      Set.range (cuttingDirichletWeightedEmbedding b v w) := by
    rw [← Set.range_comp]
    rfl
  ext u
  rw [closure_subtype, h]
  simp only [Set.mem_univ, iff_true]
  have hu := u.property
  change u.val ∈ ((cuttingDirichletWeightedEmbedding b v w).toLinearMap.range.topologicalClosure :
    Set (ConfigurationL2 b)) at hu
  rwa [Submodule.topologicalClosure_coe, LinearMap.coe_range, ContinuousLinearMap.coe_coe] at hu

private theorem cuttingDirichletEmbedding_injective (b : Box) (v : Interaction) (w : ℝ) :
    Function.Injective (cuttingDirichletEmbedding b v w) := by
  intro u z h
  have hEq : (formEmbedding b v (cuttingDirichletWeightedInclusion b v w u)).val =
      (formEmbedding b v (cuttingDirichletWeightedInclusion b v w z)).val :=
    congrArg (fun x : CuttingDirichletWaveSpace b v w ↦ x.val) h
  have hI := formEmbedding_injective b v (Subtype.ext hEq)
  have hF : u.val.fst = z.val.fst := congrArg (fun x : hilbertFormDomain b v ↦ x.val) hI
  have hL := (mem_formPotentialGraph (cuttingDirichletPotential b v) u.val).1 u.property.1
  have hR := (mem_formPotentialGraph (cuttingDirichletPotential b v) z.val).1 z.property.1
  apply Subtype.ext
  apply (WithLp.equiv 2 (HilbertJet b × ConfigurationL2 b)).injective
  have hS : u.val.snd = z.val.snd := hL.trans ((congrArg _ hF).trans hR.symm)
  exact Prod.ext hF hS

private theorem isCompactOperator_cuttingDirichletEmbedding (b : Box) (v : Interaction) (w : ℝ) :
    IsCompactOperator (cuttingDirichletEmbedding b v w) := by
  have h : IsCompactOperator (cuttingDirichletWeightedEmbedding b v w) :=
    ((isCompactOperator_formEmbedding b v).clm_comp (bosonicSubmodule b).subtypeL).comp_clm
      (cuttingDirichletWeightedInclusion b v w)
  exact h.codRestrict _ (cuttingDirichletWeightedEmbedding b v w).toLinearMap.range.isClosed_topologicalClosure

private theorem cuttingDirichletEmbedding_norm_le_one (b : Box) (v : Interaction) (w : ℝ) :
    ‖cuttingDirichletEmbedding b v w‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  change ‖(hilbertJetEquiv b u.val.fst).1‖ ^ 2 ≤ ‖u.val‖ ^ 2
  rw [WithLp.prod_norm_sq_eq_of_L2, hilbertJet_norm_sq]
  exact (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))).trans
    (le_add_of_nonneg_right (sq_nonneg _))

private theorem cuttingDirichletEmbedding_energy (b : Box) (v : Interaction) (w : ℝ)
    (u : CuttingDirichletWeightedForm b v w) :
    ‖u‖ ^ 2 - ‖cuttingDirichletEmbedding b v w u‖ ^ 2 =
      quadraticEnergy b v (hilbertJetEquiv b u.val.fst) := by
  change ‖u.val‖ ^ 2 - ‖(hilbertJetEquiv b u.val.fst).1‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2, (mem_formPotentialGraph _ _).1 u.property.1]
  change ‖u.val.fst‖ ^ 2 + ‖sqrtPairEnergyOperator b v (hilbertJetEquiv b u.val.fst).1‖ ^ 2 -
    ‖(hilbertJetEquiv b u.val.fst).1‖ ^ 2 = _
  rw [hilbertJet_norm_sq, norm_sqrtPairEnergyOperator_sq]
  unfold quadraticEnergy
  ring

private def cuttingDirichletWeightedVector (b : Box) (v : Interaction) (w : ℝ)
    (u : cuttingDirichletDomain b v w) : CuttingDirichletWeightedForm b v w :=
  ⟨(formPotentialGraphVector (cuttingDirichletPotential b v) u.val).val,
    (formPotentialGraphVector (cuttingDirichletPotential b v) u.val).property, u.property⟩

abbrev CuttingDirichletIndex (b : Box) (v : Interaction) (w : ℝ) :=
  CompactFormIndex (U := CuttingDirichletWeightedForm b v w) (H := CuttingDirichletWaveSpace b v w)
    (cuttingDirichletEmbedding b v w)

/-- The Dirichlet energy basis for the retained sector. -/
def cuttingDirichletBasis (b : Box) (v : Interaction) (w : ℝ) :
    HilbertBasis (CuttingDirichletIndex b v w) ℂ (CuttingDirichletWaveSpace b v w) :=
  compactFormBasis (U := CuttingDirichletWeightedForm b v w) (cuttingDirichletEmbedding b v w)
    (isCompactOperator_cuttingDirichletEmbedding b v w) (denseRange_cuttingDirichletEmbedding b v w)

/-- The energy of an interior Dirichlet eigenvector. -/
def cuttingDirichletEnergy (b : Box) (v : Interaction) (w : ℝ) : CuttingDirichletIndex b v w → ℝ :=
  compactFormEnergy (U := CuttingDirichletWeightedForm b v w) (H := CuttingDirichletWaveSpace b v w)
    (cuttingDirichletEmbedding b v w)

theorem cuttingDirichletEnergy_nonneg (b : Box) (v : Interaction) (w : ℝ)
    (i : CuttingDirichletIndex b v w) : 0 ≤ cuttingDirichletEnergy b v w i :=
  compactFormEnergy_nonneg (U := CuttingDirichletWeightedForm b v w) (H := CuttingDirichletWaveSpace b v w)
    (cuttingDirichletEmbedding b v w) (isCompactOperator_cuttingDirichletEmbedding b v w)
    (denseRange_cuttingDirichletEmbedding b v w) (cuttingDirichletEmbedding_norm_le_one b v w) i

/-- A Dirichlet form vector viewed in the smaller wave space. -/
def cuttingDirichletWave (b : Box) (v : Interaction) (w : ℝ) (u : cuttingDirichletDomain b v w) :
    CuttingDirichletWaveSpace b v w :=
  cuttingDirichletEmbedding b v w (cuttingDirichletWeightedVector b v w u)

theorem cuttingDirichletBasis_energy_hasSum (b : Box) (v : Interaction) (w : ℝ)
    (u : cuttingDirichletDomain b v w) :
    HasSum (fun i ↦ cuttingDirichletEnergy b v w i *
      ‖(cuttingDirichletBasis b v w).repr (cuttingDirichletWave b v w u) i‖ ^ 2)
      (quadraticEnergy b v (hilbertJetEquiv b u.val)) := by
  let U : CuttingDirichletWeightedForm b v w := cuttingDirichletWeightedVector b v w u
  have h := compactFormBasis_energy_hasSum (U := CuttingDirichletWeightedForm b v w)
    (H := CuttingDirichletWaveSpace b v w)
    (cuttingDirichletEmbedding b v w) (isCompactOperator_cuttingDirichletEmbedding b v w)
    (denseRange_cuttingDirichletEmbedding b v w) (cuttingDirichletEmbedding_injective b v w) U
  rw [cuttingDirichletEmbedding_energy] at h
  exact h

private def cuttingDirichletEigenform (b : Box) (v : Interaction) (w : ℝ)
    (i : CuttingDirichletIndex b v w) : CuttingDirichletWeightedForm b v w :=
  compactFormEigenform (U := CuttingDirichletWeightedForm b v w) (H := CuttingDirichletWaveSpace b v w)
    (cuttingDirichletEmbedding b v w) (isCompactOperator_cuttingDirichletEmbedding b v w)
    (denseRange_cuttingDirichletEmbedding b v w) i

/-- The interior eigenform, as a trial in the physical torus form domain. -/
def cuttingDirichletEigenTrial (b : Box) (v : Interaction) (w : ℝ)
    (i : CuttingDirichletIndex b v w) : hilbertFormDomain b v :=
  cuttingDirichletWeightedInclusion b v w (cuttingDirichletEigenform b v w i)

theorem cuttingDirichletEigenTrial_mem (b : Box) (v : Interaction) (w : ℝ)
    (i : CuttingDirichletIndex b v w) :
    (cuttingDirichletEigenTrial b v w i).val ∈ cuttingDirichletDomain b v w :=
  (cuttingDirichletEigenform b v w i).property.2

theorem cuttingDirichletEigenTrial_energy (b : Box) (v : Interaction) (w : ℝ)
    (i : CuttingDirichletIndex b v w) :
    quadraticEnergy b v (hilbertJetEquiv b (cuttingDirichletEigenTrial b v w i).val) =
      cuttingDirichletEnergy b v w i := by
  have h := compactFormEigenform_energy (U := CuttingDirichletWeightedForm b v w)
    (H := CuttingDirichletWaveSpace b v w) (cuttingDirichletEmbedding b v w)
    (isCompactOperator_cuttingDirichletEmbedding b v w) (denseRange_cuttingDirichletEmbedding b v w) i
  change ‖cuttingDirichletEigenform b v w i‖ ^ 2 -
    ‖cuttingDirichletEmbedding b v w (cuttingDirichletEigenform b v w i)‖ ^ 2 =
      cuttingDirichletEnergy b v w i at h
  rwa [cuttingDirichletEmbedding_energy] at h

set_option maxHeartbeats 800000 in
theorem orthonormal_cuttingDirichletEigenTrial (b : Box) (v : Interaction) (w : ℝ) :
    Orthonormal ℂ (formEmbedding b v ∘ cuttingDirichletEigenTrial b v w) := by
  let A := (bosonicSubmodule b).subtypeₗᵢ
  let B := (CuttingDirichletWaveSpace b v w).subtypeₗᵢ
  let J := cuttingDirichletEmbedding b v w
  let e := cuttingDirichletBasis b v w
  have hEq : A ∘ (formEmbedding b v ∘ cuttingDirichletEigenTrial b v w) = B ∘ e := by
    funext i
    have h : J (cuttingDirichletEigenform b v w i) = e i :=
      compactFormEigenform_wave (U := CuttingDirichletWeightedForm b v w)
        (H := CuttingDirichletWaveSpace b v w) J
        (isCompactOperator_cuttingDirichletEmbedding b v w) (denseRange_cuttingDirichletEmbedding b v w) i
    change B (J (cuttingDirichletEigenform b v w i)) = B (e i)
    exact congrArg B h
  apply A.orthonormal_comp_iff.1
  rw [hEq]
  exact B.orthonormal_comp_iff.2 e.orthonormal

/-- The full Dirichlet sector trace is summable and bounded by the
physical torus trace. -/
theorem cuttingDirichletPartitionFunction_le (b : Box) (v : Interaction) (w : ℝ) (T : Temperature) :
    Summable (boltzmannWeight (cuttingDirichletEnergy b v w) T) ∧
      partitionFunction (cuttingDirichletEnergy b v w) T ≤ interactionPartitionFunction b v T := by
  have hQ := interactionPartitionFunction_ge_of_formTrials b v T (cuttingDirichletEigenTrial b v w)
    (cuttingDirichletEnergy b v w) (orthonormal_cuttingDirichletEigenTrial b v w)
    (fun i ↦ (cuttingDirichletEigenTrial_energy b v w i).le)
  refine ⟨summable_of_sum_le (c := interactionPartitionFunction b v T) (fun i ↦ (boltzmannWeight_pos _ _ i).le) (fun s ↦ ?_), hQ⟩
  have h := interactionPartitionFunction_ge_of_formTrials b v T
    (fun i : s ↦ cuttingDirichletEigenTrial b v w i) (fun i : s ↦ cuttingDirichletEnergy b v w i)
    ((orthonormal_cuttingDirichletEigenTrial b v w).comp Subtype.val Subtype.val_injective)
    (fun i ↦ (cuttingDirichletEigenTrial_energy b v w i).le)
  rw [← Finset.sum_coe_sort]
  simpa only [partitionFunction, tsum_fintype, boltzmannWeight] using h

end
end BoseEinstein
