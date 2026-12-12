import BoseEinstein.BoundedForm
import BoseEinstein.BoundedGibbs
import BoseEinstein.HardSphereGibbs

/-!
# Physical Gibbs eigenstates in the periodic gradient domain
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem summable_labelled_kineticWeights (b : Box) (ψ : BosonicL2 b)
    (h : Summable (fun n ↦ occupationKineticEnergy b.side n * ‖(occupationBasis b).repr ψ n‖ ^ 2)) :
    Summable (fun k ↦ occupationKineticEnergy b.side (assignmentOccupation k) *
      ‖(configurationFourierBasis b).repr ψ.val k‖ ^ 2) := by
  let F (k : ModeAssignment b.particles) := occupationKineticEnergy b.side (assignmentOccupation k) *
    ‖(configurationFourierBasis b).repr ψ.val k‖ ^ 2
  let G (n : Occupation b.particles) := occupationKineticEnergy b.side n * ‖(occupationBasis b).repr ψ n‖ ^ 2
  let e := Equiv.sigmaFiberEquiv (assignmentOccupation (N := b.particles))
  have hRow (n : Occupation b.particles) : HasSum (fun k : AssignmentFiber n ↦ F k.val) (G n) := by
    have heq : (∑ k : AssignmentFiber n, F k.val) = G n := by
      simp only [F, G, occupationBasis_repr_norm_sq, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ ↦ by rw [show assignmentOccupation k.val = n from k.property])
    exact heq ▸ hasSum_fintype _
  have hS : Summable (fun x : Σ n, AssignmentFiber n ↦ F x.2.val) :=
    (summable_sigma_of_nonneg (fun x ↦ mul_nonneg (occupationKineticEnergy_nonneg b.side _) (sq_nonneg _))).2
      ⟨fun n ↦ (hRow n).summable, by
        change Summable (fun n ↦ ∑' k : AssignmentFiber n, F k.val)
        rw [show (fun n ↦ ∑' k : AssignmentFiber n, F k.val) = G from funext (fun n ↦ (hRow n).tsum_eq)]
        exact h⟩
  exact e.summable_iff.mp hS

private def labelledGradientCoordinate (b : Box) (ψ : BosonicL2 b)
    (h : Summable (fun n ↦ occupationKineticEnergy b.side n * ‖(occupationBasis b).repr ψ n‖ ^ 2))
    (p : Direction b) : lp (fun _ : ModeAssignment b.particles ↦ ℂ) 2 := by
  let c (k : ModeAssignment b.particles) := kineticFactor b k p * (configurationFourierBasis b).repr ψ.val k
  have hSum : Summable (fun k ↦ ‖c k‖ ^ 2) := by
    apply (summable_labelled_kineticWeights b ψ h).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    intro k
    have he := configurationFourierBasis_kineticEnergy b k
    simp only [norm_smul, (configurationFourierBasis b).orthonormal.norm_eq_one k, mul_one] at he
    have hBound : ‖kineticFactor b k p‖ ^ 2 ≤ occupationKineticEnergy b.side (assignmentOccupation k) := by
      rw [← he]
      exact Finset.single_le_sum (f := fun p ↦ ‖kineticFactor b k p‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)
    simp only [c, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right hBound (sq_nonneg _)
  exact ⟨c, memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hSum)⟩

private def boundedGradientJet (b : Box) (ψ : BosonicL2 b)
    (h : Summable (fun n ↦ occupationKineticEnergy b.side n * ‖(occupationBasis b).repr ψ n‖ ^ 2)) : Jet b :=
  (ψ.val, fun p ↦ (configurationFourierBasis b).repr.symm (labelledGradientCoordinate b ψ h p))

private theorem boundedGradientJet_mem_formDomain (b : Box) (v : BoundedRepulsion) (ψ : BosonicL2 b)
    (h : Summable (fun n ↦ occupationKineticEnergy b.side n * ‖(occupationBasis b).repr ψ n‖ ^ 2)) :
    boundedGradientJet b ψ h ∈ formDomain b (.bounded v) := by
  apply (mem_formDomain_bounded_iff b v _).2
  refine ⟨?_, (mem_bosonicSubmodule b ψ.val).1 ψ.property⟩
  intro p k
  change (configurationFourierBasis b).repr
    ((configurationFourierBasis b).repr.symm (labelledGradientCoordinate b ψ h p)) k = _
  rw [(configurationFourierBasis b).repr.apply_symm_apply]
  rfl

private def boundedEigenOperatorVector (b : Box) (v : BoundedRepulsion) (i : BoundedEigenIndex b v) :
    (boundedHamiltonian b v).domain :=
  ⟨boundedEigenbasis b v i, boundedEigenbasis_mem_boundedHamiltonianDomain b v i⟩

/-- The bounded-repulsion Gibbs eigenvector and its form gradient. -/
def boundedEigenJet (b : Box) (v : BoundedRepulsion) (i : BoundedEigenIndex b v) : Jet b :=
  boundedGradientJet b (boundedEigenbasis b v i)
    (freeHamiltonian_inner_re_hasSum b (boundedEigenOperatorVector b v i)).summable

theorem boundedEigenJet_mem_formDomain (b : Box) (v : BoundedRepulsion) (i : BoundedEigenIndex b v) :
    boundedEigenJet b v i ∈ formDomain b (.bounded v) :=
  boundedGradientJet_mem_formDomain b v _ _

theorem boundedEigenJet_fst (b : Box) (v : BoundedRepulsion) (i : BoundedEigenIndex b v) :
    (boundedEigenJet b v i).1 = (boundedEigenbasis b v i).val :=
  rfl

theorem orthonormal_boundedEigenJet_fst (b : Box) (v : BoundedRepulsion) :
    Orthonormal ℂ (fun i ↦ (boundedEigenJet b v i).1) :=
  (bosonicSubmodule b).subtypeₗᵢ.orthonormal_comp_iff.mpr (boundedEigenbasis b v).orthonormal

theorem quadraticEnergy_boundedEigenJet (b : Box) (v : BoundedRepulsion) (i : BoundedEigenIndex b v) :
    quadraticEnergy b (.bounded v) (boundedEigenJet b v i) = boundedEigenenergy b v i := by
  let u := boundedEigenJet b v i
  let ψ := boundedEigenOperatorVector b v i
  let χ : (freeHamiltonian b).domain := ⟨ψ.val, ψ.property⟩
  let J : hilbertFormDomain b (.bounded v) :=
    ⟨(hilbertJetEquiv b).symm u, (mem_hilbertFormDomain b (.bounded v) _).2
      (by simpa only [ContinuousLinearEquiv.apply_symm_apply] using boundedEigenJet_mem_formDomain b v i)⟩
  have hJ : hilbertJetEquiv b J.val = u := (hilbertJetEquiv b).apply_symm_apply u
  have hW : formEmbedding b (.bounded v) J = ψ.val := by
    apply Subtype.ext
    rw [formEmbedding_val, hJ]
    rfl
  change quadraticEnergy b (.bounded v) u = _
  rw [← hJ, quadraticEnergy_eq_fourier_pairing, hW]
  change (∑' n, occupationKineticEnergy b.side n * ‖(occupationBasis b).repr χ.val n‖ ^ 2) +
    (⟪ψ.val, bosonicPairOperator b (.bounded v) ψ.val⟫_ℂ).re = _
  have hAdd := inner_add_right (𝕜 := ℂ) ψ.val (freeHamiltonian b χ)
    (bosonicPairOperator b (.bounded v) ψ.val)
  rw [(freeHamiltonian_inner_re_hasSum b χ).tsum_eq, show χ.val = ψ.val from rfl,
    ← Complex.add_re, ← hAdd]
  change (⟪ψ.val, boundedHamiltonian b v ψ⟫_ℂ).re = _
  rw [show boundedHamiltonian b v ψ = (boundedEigenenergy b v i : ℂ) • ψ.val from
    boundedHamiltonian_boundedEigenbasis b v i,
    inner_smul_right (𝕜 := ℂ) ψ.val ψ.val (boundedEigenenergy b v i : ℂ), inner_self_eq_norm_sq_to_K,
    show ‖ψ.val‖ = 1 from (boundedEigenbasis b v).orthonormal.norm_eq_one i]
  change ((boundedEigenenergy b v i : ℂ) * (1 : ℂ) ^ 2).re = boundedEigenenergy b v i
  rw [one_pow, mul_one, Complex.ofReal_re]

/-- The hard-sphere Gibbs eigenvector and its Dirichlet form gradient. -/
def hardSphereEigenJet (b : Box) (a : {a : ℝ // 0 < a}) (i : HardSphereEigenIndex b a) : Jet b :=
  hilbertJetEquiv b (hardSphereEigenform b a i).val

theorem hardSphereEigenJet_mem_formDomain (b : Box) (a : {a : ℝ // 0 < a}) (i : HardSphereEigenIndex b a) :
    hardSphereEigenJet b a i ∈ formDomain b (.hardSphere a) :=
  (mem_hilbertFormDomain b (.hardSphere a) _).1 (hardSphereEigenform b a i).property

theorem hardSphereEigenJet_fst (b : Box) (a : {a : ℝ // 0 < a}) (i : HardSphereEigenIndex b a) :
    (hardSphereEigenJet b a i).1 = (hardSphereEigenvector b a i).val :=
  congrArg (fun y : HardSphereL2 b a.val ↦ y.val.val) (hardSphereFormEmbedding_hardSphereEigenform b a i)

theorem orthonormal_hardSphereEigenJet_fst (b : Box) (a : {a : ℝ // 0 < a}) :
    Orthonormal ℂ (fun i ↦ (hardSphereEigenJet b a i).1) := by
  simp_rw [hardSphereEigenJet_fst]
  exact (bosonicSubmodule b).subtypeₗᵢ.orthonormal_comp_iff.mpr (orthonormal_hardSphereEigenvector b a)

theorem quadraticEnergy_hardSphereEigenJet (b : Box) (a : {a : ℝ // 0 < a}) (i : HardSphereEigenIndex b a) :
    quadraticEnergy b (.hardSphere a) (hardSphereEigenJet b a i) = hardSphereEigenenergy b a i := by
  let J := hardSphereEigenform b a i
  have hEmbed : formEmbedding b (.hardSphere a) J = hardSphereEigenvector b a i :=
    congrArg Subtype.val (hardSphereFormEmbedding_hardSphereEigenform b a i)
  have h := formEmbedding_kinetic_hasSum b (.hardSphere a) J
  rw [hEmbed] at h
  change quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b J.val) = _
  rw [quadraticEnergy]
  simp only [Interaction.pairEnergy, zero_mul, integral_zero, add_zero]
  exact h.unique (hardSphereEigenvector_kinetic_hasSum b a i)

end
end BoseEinstein
