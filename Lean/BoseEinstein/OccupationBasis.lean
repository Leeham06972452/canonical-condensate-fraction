import BoseEinstein.Fourier
import BoseEinstein.BosonicSpace
import BoseEinstein.Gibbs

/-!
# The joint plane-wave occupation basis

An occupation vector is the normalized sum of the labelled Fourier vectors
in one finite permutation orbit. These vectors form a Hilbert basis of the
position-space bosonic sector.
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section

theorem configurationWave_relabel (b : Box) (k : ModeAssignment b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b) :
    configurationWave b k (relabelConfiguration b σ X) = configurationWave b (k ∘ σ.symm) X := by
  simp only [configurationWave_apply, relabelConfiguration_apply]
  congr 1
  let e : Direction b ≃ Direction b := σ.prodCongr (Equiv.refl (Fin 3))
  let f (p : Direction b) : ℂ := fourier ((k ∘ σ.symm) p.1 p.2) (X p.1 p.2)
  calc
    (∏ p : Direction b, fourier (k p.1 p.2) (X (σ p.1) p.2)) =
        ∏ p : Direction b, f (e p) := by
      apply Finset.prod_congr rfl
      intro p _
      simp [e, f]
    _ = ∏ p : Direction b, f p := e.prod_comp f

theorem relabelL2_configurationFourierBasis (b : Box) (σ : Equiv.Perm (Fin b.particles))
    (k : ModeAssignment b.particles) :
    relabelL2 b σ (configurationFourierBasis b k) = configurationFourierBasis b (k ∘ σ.symm) := by
  apply Lp.ext
  have h := (configurationFourierBasis_ae_eq b k).comp_tendsto
    (measurePreserving_relabelConfiguration b σ).quasiMeasurePreserving.tendsto_ae
  filter_upwards [h, relabelL2_ae_eq b σ (configurationFourierBasis b k),
    configurationFourierBasis_ae_eq b (k ∘ σ.symm)] with X ha hb hc
  have hrelabel : relabelConfiguration b σ X = fun i ↦ X (σ i) :=
    funext (relabelConfiguration_apply b σ X)
  change configurationFourierBasis b k (relabelConfiguration b σ X) =
    configurationWave b k (relabelConfiguration b σ X) at ha
  rw [hb, ← hrelabel, ha, configurationWave_relabel, hc]

/-- Relabeling the particles preserves the assignments of one occupation. -/
def permuteAssignmentFiber {N : ℕ} (n : Occupation N) (σ : Equiv.Perm (Fin N)) :
    AssignmentFiber n ≃ AssignmentFiber n where
  toFun k := ⟨k.val ∘ σ, (assignmentOccupation_perm k.val σ).trans k.property⟩
  invFun k := ⟨k.val ∘ σ.symm, (assignmentOccupation_perm k.val σ.symm).trans k.property⟩
  left_inv k := Subtype.ext (funext fun i ↦ by simp)
  right_inv k := Subtype.ext (funext fun i ↦ by simp)

/-- The inverse square root of the number of assignments in an occupation orbit. -/
def occupationNormalization {N : ℕ} (n : Occupation N) : ℂ :=
  ((Real.sqrt (Fintype.card (AssignmentFiber n) : ℝ))⁻¹ : ℝ)

private theorem occupationNormalization_ne_zero {N : ℕ} (n : Occupation N) :
    occupationNormalization n ≠ 0 := by
  have hc : 0 < (Fintype.card (AssignmentFiber n) : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold occupationNormalization
  exact_mod_cast inv_ne_zero (Real.sqrt_pos.2 hc).ne'

theorem occupationNormalization_mul {N : ℕ} (n : Occupation N) :
    conj (occupationNormalization n) *
      ((Fintype.card (AssignmentFiber n) : ℂ) * occupationNormalization n) = 1 := by
  let c : ℝ := Fintype.card (AssignmentFiber n)
  have hc : 0 < c := Nat.cast_pos.mpr (Fintype.card_pos (α := AssignmentFiber n))
  have hs := Real.sqrt_pos.2 hc
  have h : (Real.sqrt c)⁻¹ * (c * (Real.sqrt c)⁻¹) = 1 := by
    calc
      (Real.sqrt c)⁻¹ * (c * (Real.sqrt c)⁻¹) =
          (Real.sqrt c)⁻¹ * ((Real.sqrt c) ^ 2 * (Real.sqrt c)⁻¹) := by
        rw [Real.sq_sqrt hc.le]
      _ = 1 := by field_simp
  simpa [occupationNormalization, c, Complex.ofReal_mul, Complex.conj_ofReal] using
    congrArg Complex.ofReal h

/-- The symmetrized, normalized wavefunction for one occupation outcome. -/
def occupationWave (b : Box) (n : Occupation b.particles) : ConfigurationL2 b :=
  occupationNormalization n • ∑ k : AssignmentFiber n, configurationFourierBasis b k.val

theorem occupationWave_isBosonic (b : Box) (n : Occupation b.particles) :
    IsBosonic b (occupationWave b n) := by
  rw [isBosonic_iff_fixed]
  intro σ
  unfold occupationWave
  simp only [map_smul, map_sum, relabelL2_configurationFourierBasis]
  congr 1
  exact (permuteAssignmentFiber n σ.symm).sum_comp
    (fun k ↦ configurationFourierBasis b k.val)

def occupationVector (b : Box) (n : Occupation b.particles) : BosonicL2 b :=
  ⟨occupationWave b n, (mem_bosonicSubmodule b _).2 (occupationWave_isBosonic b n)⟩

open Classical in
private theorem inner_fourier_occupationWave (b : Box)
    (k : ModeAssignment b.particles) (n : Occupation b.particles) :
    ⟪configurationFourierBasis b k, occupationWave b n⟫_ℂ =
      if assignmentOccupation k = n then occupationNormalization n else 0 := by
  classical
  rw [occupationWave, inner_smul_right, inner_sum]
  simp_rw [orthonormal_iff_ite.mp (configurationFourierBasis b).orthonormal]
  by_cases h : assignmentOccupation k = n
  · rw [ite_eq_left h, Fintype.sum_eq_single (⟨k, h⟩ : AssignmentFiber n)]
    · simp
    · intro l hl
      have hkl : k ≠ l.val := fun he ↦ hl (Subtype.ext he.symm)
      simp [hkl]
  · have hkl (l : AssignmentFiber n) : k ≠ l.val := by
      intro he
      exact h ((congrArg assignmentOccupation he).trans l.property)
    simp [h, hkl]

theorem orthonormal_occupationVector (b : Box) : Orthonormal ℂ (occupationVector b) := by
  classical
  rw [orthonormal_iff_ite]
  intro n m
  change ⟪occupationNormalization n • ∑ k : AssignmentFiber n, configurationFourierBasis b k.val,
    occupationWave b m⟫_ℂ = _
  rw [inner_smul_left, sum_inner]
  have hAssignment (l : AssignmentFiber n) : assignmentOccupation l.val = n := l.property
  simp_rw [inner_fourier_occupationWave, hAssignment]
  by_cases h : n = m
  · subst m
    simpa [Finset.sum_const, nsmul_eq_mul] using occupationNormalization_mul n
  · simp [h]

/-- In a symmetric state the labelled Fourier coefficients agree within each
occupation class. -/
theorem inner_fourier_eq_of_occupation_eq (b : Box) (ψ : BosonicL2 b)
    {k l : ModeAssignment b.particles} (h : assignmentOccupation k = assignmentOccupation l) :
    ⟪configurationFourierBasis b l, ψ.val⟫_ℂ = ⟪configurationFourierBasis b k, ψ.val⟫_ℂ := by
  obtain ⟨σ, rfl⟩ := (assignmentOccupation_eq_iff k l).1 h
  have hψ := (isBosonic_iff_fixed b ψ.val).1 ((mem_bosonicSubmodule b ψ.val).1 ψ.property)
  have heq := (relabelL2 b σ.symm).inner_map_map (configurationFourierBasis b k) ψ.val
  simpa only [relabelL2_configurationFourierBasis, Equiv.symm_symm, hψ] using heq

private theorem span_occupationVector_orthogonal_eq_bot (b : Box) :
    (Submodule.span ℂ (Set.range (occupationVector b)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ψ hψ
  apply Subtype.ext
  apply (configurationFourierBasis b).repr.injective
  apply lp.ext
  funext k
  let n := assignmentOccupation k
  have hn : occupationVector b n ∈ Submodule.span ℂ (Set.range (occupationVector b)) :=
    Submodule.subset_span ⟨n, rfl⟩
  have ho := (Submodule.mem_orthogonal _ _).1 hψ _ hn
  change ⟪occupationWave b n, ψ.val⟫_ℂ = 0 at ho
  rw [occupationWave, inner_smul_left, sum_inner] at ho
  have hsum : (∑ l : AssignmentFiber n, ⟪configurationFourierBasis b l.val, ψ.val⟫_ℂ) =
      (Fintype.card (AssignmentFiber n) : ℂ) * ⟪configurationFourierBasis b k, ψ.val⟫_ℂ := by
    calc
      _ = ∑ _l : AssignmentFiber n, ⟪configurationFourierBasis b k, ψ.val⟫_ℂ := by
        apply Finset.sum_congr rfl
        intro l _
        exact inner_fourier_eq_of_occupation_eq b ψ l.property.symm
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum] at ho
  have hscale : conj (occupationNormalization n) ≠ 0 := by
    rw [occupationNormalization, Complex.conj_ofReal]
    exact occupationNormalization_ne_zero n
  have hcard : (Fintype.card (AssignmentFiber n) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := AssignmentFiber n))
  have heq := (mul_eq_zero.mp ((mul_eq_zero.mp ho).resolve_left hscale)).resolve_left hcard
  simpa [HilbertBasis.repr_apply_apply] using heq

/-- The orthonormal plane-wave occupation basis of the physical bosonic space. -/
def occupationBasis (b : Box) : HilbertBasis (Occupation b.particles) ℂ (BosonicL2 b) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_occupationVector b) (span_occupationVector_orthogonal_eq_bot b)

@[simp] theorem occupationBasis_apply (b : Box) (n : Occupation b.particles) :
    occupationBasis b n = occupationVector b n :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) n

/-- The weight measured in an occupation vector equals the sum of the weights
of its labelled Fourier components in a bosonic state. -/
theorem occupationBasis_repr_norm_sq (b : Box) (ψ : BosonicL2 b) (n : Occupation b.particles) :
    ‖(occupationBasis b).repr ψ n‖ ^ 2 =
      ∑ k : AssignmentFiber n, ‖(configurationFourierBasis b).repr ψ.val k.val‖ ^ 2 := by
  classical
  let k : AssignmentFiber n := Classical.choice inferInstance
  let c : ℝ := Fintype.card (AssignmentFiber n)
  have hc : 0 < c := Nat.cast_pos.mpr (Fintype.card_pos (α := AssignmentFiber n))
  have hcoeff (l : AssignmentFiber n) :
      (configurationFourierBasis b).repr ψ.val l.val = (configurationFourierBasis b).repr ψ.val k.val := by
    simp only [HilbertBasis.repr_apply_apply]
    exact inner_fourier_eq_of_occupation_eq b ψ (k.property.trans l.property.symm)
  simp_rw [hcoeff]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [HilbertBasis.repr_apply_apply (occupationBasis b), occupationBasis_apply]
  change ‖⟪occupationWave b n, ψ.val⟫_ℂ‖ ^ 2 = c * ‖(configurationFourierBasis b).repr ψ.val k.val‖ ^ 2
  rw [occupationWave, inner_smul_left, sum_inner]
  simp_rw [← HilbertBasis.repr_apply_apply, hcoeff]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_mul, mul_pow, norm_mul, mul_pow]
  have hnorm : ‖conj (occupationNormalization n)‖ ^ 2 = c⁻¹ := by
    rw [occupationNormalization, Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hc.le]
  rw [hnorm, Complex.norm_natCast]
  change c⁻¹ * (c ^ 2 * ‖(configurationFourierBasis b).repr ψ.val k.val‖ ^ 2) = _
  field_simp

/-- Sum a Fourier expectation over the permutation orbits. -/
theorem hasSum_weightedOccupation (b : Box) (ψ : BosonicL2 b)
    (weight : Occupation b.particles → ℝ) {value : ℝ}
    (h : HasSum (fun k ↦ weight (assignmentOccupation k) *
      ‖(configurationFourierBasis b).repr ψ.val k‖ ^ 2) value) :
    HasSum (fun n ↦ weight n * ‖(occupationBasis b).repr ψ n‖ ^ 2) value := by
  refine h.tsum_fiberwise assignmentOccupation |>.congr_fun fun n ↦ ?_
  symm
  change (∑' k : AssignmentFiber n, weight (assignmentOccupation k.val) *
    ‖(configurationFourierBasis b).repr ψ.val k.val‖ ^ 2) =
      weight n * ‖(occupationBasis b).repr ψ n‖ ^ 2
  rw [tsum_fintype, occupationBasis_repr_norm_sq, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ ↦ by rw [show assignmentOccupation k.val = n from k.property])

/-- The Gibbs occupation distribution of spectral data in the actual
position-space symmetric Hilbert space. -/
def bosonicSpectralOccupationDistribution {ι : Type*} [Nonempty ι] (b : Box)
    (energy : ι → ℝ) (eigenvector : ι → BosonicL2 b) (hEigenvector : Orthonormal ℂ eigenvector)
    (T : Temperature) (h : Summable (boltzmannWeight energy T)) :
    ProbabilityMeasure (Occupation b.particles) :=
  spectralOccupationDistribution (occupationBasis b) energy eigenvector hEigenvector T h

end
end BoseEinstein
