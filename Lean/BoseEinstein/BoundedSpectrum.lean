import BoseEinstein.BoundedHamiltonian
import BoseEinstein.CompactSpectrum

/-!
# Spectrum of the bounded-repulsion Hamiltonian

The eigenbasis of a compact shifted resolvent is an eigenbasis of the
Hamiltonian. The Hamiltonian energies are the inverse resolvent eigenvalues
minus the shift.
-/

namespace BoseEinstein

noncomputable section

private def boundedSpectralShift (b : Box) (v : BoundedRepulsion) : ℝ :=
  ‖bosonicPairOperator b (.bounded v)‖ + 1

private theorem boundedSpectralShift_pos (b : Box) (v : BoundedRepulsion) : 0 < boundedSpectralShift b v :=
  add_pos_of_nonneg_of_pos (norm_nonneg (bosonicPairOperator b (.bounded v))) zero_lt_one

private theorem norm_bosonicPairOperator_lt_shift (b : Box) (v : BoundedRepulsion) :
    ‖bosonicPairOperator b (.bounded v)‖ < boundedSpectralShift b v :=
  lt_add_of_pos_right _ zero_lt_one

private def boundedSpectralResolvent (b : Box) (v : BoundedRepulsion) : BosonicL2 b →L[ℂ] BosonicL2 b :=
  boundedResolvent b v (boundedSpectralShift b v) (boundedSpectralShift_pos b v)

private theorem isCompactOperator_boundedSpectralResolvent (b : Box) (v : BoundedRepulsion) :
    IsCompactOperator (boundedSpectralResolvent b v) :=
  isCompactOperator_boundedResolvent b v _ _

private theorem boundedSpectralResolvent_injective (b : Box) (v : BoundedRepulsion) :
    Function.Injective (boundedSpectralResolvent b v) :=
  boundedResolvent_injective b v _ _ (norm_bosonicPairOperator_lt_shift b v)

private theorem isSelfAdjoint_boundedSpectralResolvent (b : Box) (v : BoundedRepulsion) :
    IsSelfAdjoint (boundedSpectralResolvent b v) :=
  isSelfAdjoint_boundedResolvent b v _ _ (norm_bosonicPairOperator_lt_shift b v)

abbrev BoundedEigenIndex (b : Box) (v : BoundedRepulsion) := CompactEigenIndex (boundedSpectralResolvent b v)

/-- Eigenvectors of the bounded-repulsion Hamiltonian on the bosonic space. -/
def boundedEigenbasis (b : Box) (v : BoundedRepulsion) : HilbertBasis (BoundedEigenIndex b v) ℂ (BosonicL2 b) :=
  compactEigenbasis _ (isCompactOperator_boundedSpectralResolvent b v)
    (boundedSpectralResolvent_injective b v) (isSelfAdjoint_boundedSpectralResolvent b v)

/-- Energies in the same order as the eigenvectors of `boundedEigenbasis`. -/
def boundedEigenenergy (b : Box) (v : BoundedRepulsion) (i : BoundedEigenIndex b v) : ℝ :=
  i.1.re⁻¹ - boundedSpectralShift b v

theorem boundedEigenIndex_nonempty (b : Box) (v : BoundedRepulsion) : Nonempty (BoundedEigenIndex b v) := by
  by_contra h
  let _ : IsEmpty (BoundedEigenIndex b v) := not_nonempty_iff.mp h
  let n : Occupation b.particles := assignmentOccupation (fun _ ↦ 0)
  have hs := ((boundedEigenbasis b v).hasSum_repr ((occupationBasis b) n)).tsum_eq
  rw [tsum_empty] at hs
  exact (occupationBasis b).orthonormal.ne_zero n hs.symm

private def boundedEigenvectorPreimage (b : Box) (v : BoundedRepulsion) (i : BoundedEigenIndex b v) :
    BosonicL2 b :=
  (i.1.re⁻¹ : ℝ) • boundedEigenbasis b v i

private theorem boundedSpectralResolvent_eigenvectorPreimage (b : Box) (v : BoundedRepulsion)
    (i : BoundedEigenIndex b v) :
    boundedSpectralResolvent b v (boundedEigenvectorPreimage b v i) = boundedEigenbasis b v i := by
  have h := compactEigenbasis_apply _ (isCompactOperator_boundedSpectralResolvent b v)
    (boundedSpectralResolvent_injective b v) (isSelfAdjoint_boundedSpectralResolvent b v) i
  have hn := compactEigenvalue_re_ne_zero _ (isCompactOperator_boundedSpectralResolvent b v)
    (boundedSpectralResolvent_injective b v) (isSelfAdjoint_boundedSpectralResolvent b v) i
  change boundedSpectralResolvent b v (boundedEigenbasis b v i) = (i.1.re : ℂ) • boundedEigenbasis b v i at h
  change boundedSpectralResolvent b v (((i.1.re⁻¹ : ℝ) : ℂ) • boundedEigenbasis b v i) = _
  rw [map_smul, h, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hn, Complex.ofReal_one, one_smul]

theorem boundedEigenbasis_mem_boundedHamiltonianDomain (b : Box) (v : BoundedRepulsion)
    (i : BoundedEigenIndex b v) : boundedEigenbasis b v i ∈ (boundedHamiltonian b v).domain := by
  rw [← boundedSpectralResolvent_eigenvectorPreimage b v i]
  exact boundedResolvent_mem_boundedHamiltonianDomain b v _ _ _

theorem boundedHamiltonian_boundedEigenbasis (b : Box) (v : BoundedRepulsion) (i : BoundedEigenIndex b v) :
    boundedHamiltonian b v ⟨boundedEigenbasis b v i, boundedEigenbasis_mem_boundedHamiltonianDomain b v i⟩ =
      (boundedEigenenergy b v i : ℂ) • boundedEigenbasis b v i := by
  let s := boundedSpectralShift b v
  let R := boundedSpectralResolvent b v
  let z := boundedEigenvectorPreimage b v i
  let ψ : (boundedHamiltonian b v).domain :=
    ⟨boundedEigenbasis b v i, boundedEigenbasis_mem_boundedHamiltonianDomain b v i⟩
  have hR : R z = ψ.val := boundedSpectralResolvent_eigenvectorPreimage b v i
  have hp : R z ∈ (boundedHamiltonian b v).domain := boundedResolvent_mem_boundedHamiltonianDomain b v _ _ z
  have hψ : (⟨R z, hp⟩ : (boundedHamiltonian b v).domain) = ψ := Subtype.ext hR
  have h := shiftedBoundedHamiltonian_boundedResolvent b v s (boundedSpectralShift_pos b v)
    (norm_bosonicPairOperator_lt_shift b v) z
  change boundedHamiltonian b v ⟨R z, hp⟩ + (s : ℂ) • R z = z at h
  rw [hψ, hR] at h
  have hsub := eq_sub_of_add_eq h
  change boundedHamiltonian b v ψ = ((i.1.re⁻¹ : ℝ) : ℂ) • ψ.val - (s : ℂ) • ψ.val at hsub
  change boundedHamiltonian b v ψ = ((i.1.re⁻¹ - s : ℝ) : ℂ) • ψ.val
  calc
    _ = ((i.1.re⁻¹ : ℝ) : ℂ) • ψ.val - (s : ℂ) • ψ.val := hsub
    _ = (((i.1.re⁻¹ : ℝ) : ℂ) - (s : ℂ)) • ψ.val := (sub_smul _ _ ψ.val).symm
    _ = _ := congrArg (fun c : ℂ ↦ c • ψ.val) (Complex.ofReal_sub _ _).symm

end
end BoseEinstein
