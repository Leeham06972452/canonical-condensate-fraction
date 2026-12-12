import BoseEinstein.DirichletDensity
import BoseEinstein.CompactSpectrum
import BoseEinstein.IdealGas
import BoseEinstein.TraceComparison

/-!
# Canonical occupation law for hard spheres

Strictly positive eigenvalues of the Dirichlet resolvent give the
finite-volume Dirichlet energies. Zero extension of the eigenvectors
allows the same occupation measurement as for bounded interactions.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

noncomputable section

set_option maxHeartbeats 1100000

variable (b : Box) (a : {a : ℝ // 0 < a})

/-- The hard-core Hamiltonian with Dirichlet boundary conditions. -/
def dirichletHamiltonian :=
  hardSphereHamiltonian b a (denseRange_hardSphereFormEmbedding b a)

theorem isSelfAdjoint_dirichletHamiltonian : IsSelfAdjoint (dirichletHamiltonian b a) :=
  isSelfAdjoint_hardSphereHamiltonian b a (denseRange_hardSphereFormEmbedding b a)

abbrev HardSphereEigenIndex := CompactEigenIndex (hardSphereResolvent b a)

def hardSphereEigenbasis : HilbertBasis (HardSphereEigenIndex b a) ℂ (HardSphereL2 b a.val) :=
  compactEigenbasis _ (isCompactOperator_hardSphereResolvent b a)
    (hardSphereResolvent_injective b a (denseRange_hardSphereFormEmbedding b a))
    (isSelfAdjoint_hardSphereResolvent b a)

/-- The energy obtained by inverting the eigenvalue of the shifted resolvent. -/
def hardSphereEigenenergy (i : HardSphereEigenIndex b a) : ℝ := i.1.re⁻¹ - 1

private theorem hardSphereResolvent_hardSphereEigenbasis (i : HardSphereEigenIndex b a) :
    hardSphereResolvent b a (hardSphereEigenbasis b a i) = (i.1.re : ℂ) • hardSphereEigenbasis b a i :=
  compactEigenbasis_apply _ _ _ _ i

private theorem hardSphereEigenvalue_ne_zero (i : HardSphereEigenIndex b a) : i.1.re ≠ 0 :=
  compactEigenvalue_re_ne_zero (hardSphereResolvent b a) (isCompactOperator_hardSphereResolvent b a)
    (hardSphereResolvent_injective b a (denseRange_hardSphereFormEmbedding b a))
    (isSelfAdjoint_hardSphereResolvent b a) i

def hardSphereEigenform (i : HardSphereEigenIndex b a) : hilbertFormDomain b (.hardSphere a) :=
  (i.1.re : ℂ)⁻¹ • (hardSphereFormEmbedding b a).adjoint (hardSphereEigenbasis b a i)

theorem hardSphereFormEmbedding_hardSphereEigenform (i : HardSphereEigenIndex b a) :
    hardSphereFormEmbedding b a (hardSphereEigenform b a i) = hardSphereEigenbasis b a i := by
  have hμ := Complex.ofReal_ne_zero.2 (hardSphereEigenvalue_ne_zero b a i)
  rw [hardSphereEigenform, map_smul]
  change (i.1.re : ℂ)⁻¹ • hardSphereResolvent b a (hardSphereEigenbasis b a i) = _
  rw [hardSphereResolvent_hardSphereEigenbasis, inv_smul_smul₀ hμ]

private theorem norm_sq_hardSphereEigenform (i : HardSphereEigenIndex b a) :
    ‖hardSphereEigenform b a i‖ ^ 2 = i.1.re⁻¹ := by
  let φ := hardSphereEigenbasis b a i
  let u := hardSphereEigenform b a i
  let J := hardSphereFormEmbedding b a
  have hμ := hardSphereEigenvalue_ne_zero b a i
  have hμc := Complex.ofReal_ne_zero.2 hμ
  have hφ : ‖φ‖ = 1 := (hardSphereEigenbasis b a).orthonormal.norm_eq_one i
  have hJu : J u = φ := hardSphereFormEmbedding_hardSphereEigenform b a i
  have hJφ : (i.1.re : ℂ) • u = J.adjoint φ := smul_inv_smul₀ hμc _
  have h := J.adjoint_inner_left u φ
  rw [← hJφ, hJu] at h
  have h' : (i.1.re : ℂ) * (‖u‖ : ℂ) ^ 2 = 1 := calc
    _ = conj (i.1.re : ℂ) * ⟪u, u⟫_ℂ := by
      rw [Complex.conj_ofReal]
      exact congrArg (fun z : ℂ ↦ (i.1.re : ℂ) * z)
        (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u).symm
    _ = ⟪(i.1.re : ℂ) • u, u⟫_ℂ := (inner_smul_left u u (i.1.re : ℂ)).symm
    _ = ⟪φ, φ⟫_ℂ := h
    _ = (‖φ‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) φ
    _ = 1 := by
      have h₁ : (‖φ‖ : ℂ) = 1 := by exact_mod_cast hφ
      rw [h₁, one_pow]
  have hval : i.1.re * ‖u‖ ^ 2 = 1 := by exact_mod_cast h'
  apply mul_left_cancel₀ hμ
  exact hval.trans (mul_inv_cancel₀ hμ).symm

/-- The eigenvectors in the ambient bosonic Hilbert space by zero extension. -/
def hardSphereEigenvector (i : HardSphereEigenIndex b a) : BosonicL2 b :=
  (hardSphereEigenbasis b a i).val

theorem orthonormal_hardSphereEigenvector : Orthonormal ℂ (hardSphereEigenvector b a) :=
  (hardSphereSubmodule b a.val).subtypeₗᵢ.orthonormal_comp_iff.2 (hardSphereEigenbasis b a).orthonormal

theorem hardSphereEigenvector_kinetic_hasSum (i : HardSphereEigenIndex b a) :
    HasSum (fun n ↦ occupationKineticEnergy b.side n *
      ‖(occupationBasis b).repr (hardSphereEigenvector b a i) n‖ ^ 2)
      (hardSphereEigenenergy b a i) := by
  let u := hardSphereEigenform b a i
  have hJu : hardSphereFormEmbedding b a u = hardSphereEigenbasis b a i :=
    hardSphereFormEmbedding_hardSphereEigenform b a i
  have hE := formEmbedding_kinetic_hasSum b (.hardSphere a) u
  have heq : formEmbedding b (.hardSphere a) u = hardSphereEigenvector b a i := congrArg Subtype.val hJu
  rw [heq] at hE
  have hnorm := hilbertJet_norm_sq u.val
  have h₁ : ‖(hilbertJetEquiv b u.val).1‖ = 1 := by
    have h := congrArg (fun ψ : HardSphereL2 b a.val ↦ ‖ψ‖) hJu
    exact h.trans ((hardSphereEigenbasis b a).orthonormal.norm_eq_one i)
  have h₀ : ‖u.val‖ ^ 2 = i.1.re⁻¹ := norm_sq_hardSphereEigenform b a i
  rw [h₀, h₁, one_pow] at hnorm
  have hsum : (∑ p : Direction b, ‖(hilbertJetEquiv b u.val).2 p‖ ^ 2) =
      hardSphereEigenenergy b a i := by
    unfold hardSphereEigenenergy
    linarith
  exact hsum ▸ hE

theorem hardSphereEigenenergy_nonneg (i : HardSphereEigenIndex b a) :
    0 ≤ hardSphereEigenenergy b a i :=
  (hardSphereEigenvector_kinetic_hasSum b a i).nonneg (fun n ↦
    mul_nonneg (occupationKineticEnergy_nonneg b.side n) (sq_nonneg _))

theorem hardSphereEigenvalue_pos (i : HardSphereEigenIndex b a) : 0 < i.1.re := by
  by_contra! hi
  have h := hardSphereEigenenergy_nonneg b a i
  unfold hardSphereEigenenergy at h
  linarith [inv_nonpos.mpr hi]

theorem hardSphereEigenform_weakEq (i : HardSphereEigenIndex b a)
    (w : hilbertFormDomain b (.hardSphere a)) :
    let u := hilbertJetEquiv b (hardSphereEigenform b a i).val
    let z := hilbertJetEquiv b w.val
    (∑ p : Direction b, ⟪u.2 p, z.2 p⟫_ℂ) =
      (hardSphereEigenenergy b a i : ℂ) * ⟪u.1, z.1⟫_ℂ := by
  let φ := hardSphereEigenbasis b a i
  let f := (i.1.re : ℂ)⁻¹ • φ
  let J := hardSphereFormEmbedding b a
  let U := hardSphereEigenform b a i
  let u := hilbertJetEquiv b U.val
  let z := hilbertJetEquiv b w.val
  have hAdj : J.adjoint f = U := map_smul J.adjoint _ _
  have hJu : J U = φ := hardSphereFormEmbedding_hardSphereEigenform b a i
  have hφ : ⟪φ, J w⟫_ℂ = ⟪u.1, z.1⟫_ℂ :=
    (congrArg (fun φ' ↦ ⟪φ', J w⟫_ℂ) hJu).symm
  have hsmul : ⟪f, J w⟫_ℂ = (i.1.re : ℂ)⁻¹ * ⟪u.1, z.1⟫_ℂ := calc
    _ = conj ((i.1.re : ℂ)⁻¹) * ⟪φ, J w⟫_ℂ := inner_smul_left φ (J w) _
    _ = _ := by rw [map_inv₀, Complex.conj_ofReal, hφ]
  have h := hardSphereResolvent_weak_eq b a f w
  change ⟪(hilbertJetEquiv b (J.adjoint f).val).1, z.1⟫_ℂ +
    ∑ p : Direction b, ⟪(hilbertJetEquiv b (J.adjoint f).val).2 p, z.2 p⟫_ℂ = ⟪f, J w⟫_ℂ at h
  simp only [hAdj, hsmul] at h
  change ⟪u.1, z.1⟫_ℂ + ∑ p : Direction b, ⟪u.2 p, z.2 p⟫_ℂ =
    (i.1.re : ℂ)⁻¹ * ⟪u.1, z.1⟫_ℂ at h
  change (∑ p : Direction b, ⟪u.2 p, z.2 p⟫_ℂ) =
    (hardSphereEigenenergy b a i : ℂ) * ⟪u.1, z.1⟫_ℂ
  have rearrange (r : ℝ) (x y : ℂ) (hxy : x + y = (r : ℂ)⁻¹ * x) :
      y = ((r⁻¹ - 1 : ℝ) : ℂ) * x := by
    rw [Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_one, sub_mul, one_mul]
    exact eq_sub_of_add_eq ((add_comm y x).trans hxy)
  exact rearrange i.1.re _ _ h

private theorem hardSphereResolvent_eigenvectorPreimage (i : HardSphereEigenIndex b a) :
    hardSphereResolvent b a ((i.1.re : ℂ)⁻¹ • hardSphereEigenbasis b a i) =
      hardSphereEigenbasis b a i := by
  rw [map_smul, hardSphereResolvent_hardSphereEigenbasis,
    inv_smul_smul₀ (Complex.ofReal_ne_zero.2 (hardSphereEigenvalue_ne_zero b a i))]

theorem hardSphereEigenbasis_mem_dirichletHamiltonianDomain (i : HardSphereEigenIndex b a) :
    hardSphereEigenbasis b a i ∈ (dirichletHamiltonian b a).domain :=
  ⟨_, hardSphereResolvent_eigenvectorPreimage b a i⟩

theorem dirichletHamiltonian_hardSphereEigenbasis (i : HardSphereEigenIndex b a) :
    dirichletHamiltonian b a ⟨hardSphereEigenbasis b a i,
      hardSphereEigenbasis_mem_dirichletHamiltonianDomain b a i⟩ =
        (hardSphereEigenenergy b a i : ℂ) • hardSphereEigenbasis b a i := by
  let f := (i.1.re : ℂ)⁻¹ • hardSphereEigenbasis b a i
  have hf : hardSphereResolvent b a f = hardSphereEigenbasis b a i :=
    hardSphereResolvent_eigenvectorPreimage b a i
  have heq : (⟨hardSphereResolvent b a f, ⟨f, rfl⟩⟩ : (dirichletHamiltonian b a).domain) =
      ⟨hardSphereEigenbasis b a i, hardSphereEigenbasis_mem_dirichletHamiltonianDomain b a i⟩ :=
    Subtype.ext hf
  have h := shiftedHardSphereHamiltonian_resolvent b a (denseRange_hardSphereFormEmbedding b a) f
  change dirichletHamiltonian b a ⟨hardSphereResolvent b a f, ⟨f, rfl⟩⟩ +
    hardSphereResolvent b a f = f at h
  rw [heq, hf] at h
  rw [eq_sub_of_add_eq h, hardSphereEigenenergy, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_inv, sub_smul, one_smul]

theorem hardSphereBoltzmannTrace (T : Temperature) :
    Summable (boltzmannWeight (hardSphereEigenenergy b a) T) ∧
      partitionFunction (hardSphereEigenenergy b a) T ≤
        partitionFunction (occupationKineticEnergy b.side : Occupation b.particles → ℝ) T :=
  boltzmannTraceComparison (occupationBasis b) (hardSphereEigenvector b a)
    (orthonormal_hardSphereEigenvector b a) T _ _ (summable_idealBoltzmannWeights b T)
    (fun i ↦ ⟨hardSphereEigenenergy b a i, hardSphereEigenvector_kinetic_hasSum b a i, le_rfl⟩)

theorem hardSphereEigenIndex_nonempty [Nontrivial (HardSphereL2 b a.val)] :
    Nonempty (HardSphereEigenIndex b a) := by
  by_contra h
  let _ : IsEmpty (HardSphereEigenIndex b a) := not_nonempty_iff.mp h
  obtain ⟨x, hx⟩ := exists_ne (0 : HardSphereL2 b a.val)
  have hs := ((hardSphereEigenbasis b a).hasSum_repr x).tsum_eq
  rw [tsum_empty] at hs
  exact hx hs.symm

theorem hardSpherePartitionFunction_pos [Nontrivial (HardSphereL2 b a.val)] (T : Temperature) :
    0 < partitionFunction (hardSphereEigenenergy b a) T := by
  let := hardSphereEigenIndex_nonempty b a
  exact partitionFunction_pos _ _ (hardSphereBoltzmannTrace b a T).1

/-- The hard-sphere canonical Gibbs distribution measured in the plane waves. -/
def hardSphereOccupationDistribution [Nontrivial (HardSphereL2 b a.val)] (T : Temperature) :
    ProbabilityMeasure (Occupation b.particles) := by
  let := hardSphereEigenIndex_nonempty b a
  exact bosonicSpectralOccupationDistribution b (hardSphereEigenenergy b a)
    (hardSphereEigenvector b a) (orthonormal_hardSphereEigenvector b a) T (hardSphereBoltzmannTrace b a T).1

end
end BoseEinstein
