import BoseEinstein.BoundedHeat
import BoseEinstein.HardSphereHeat
import BoseEinstein.LabelledHeat

/-!
# Partition functions in the occupation basis

The Gibbs trace can be computed by applying the labelled half-period
operator to the symmetric occupation basis and summing the squared
norms. This uses Parseval twice, including the supported hard-sphere
subspace embedded in the full bosonic space.
-/

namespace BoseEinstein

open MeasureTheory
open OAI.HardSphere
open scoped ENNReal ComplexConjugate InnerProductSpace

noncomputable section

theorem tsum_ofReal_norm_sq_inner_basis {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : HilbertBasis ι ℂ H) (x : H) :
    (∑' i, ENNReal.ofReal (‖⟪B i, x⟫_ℂ‖ ^ 2)) = ENNReal.ofReal (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (B.repr x)
  have hsum : HasSum (fun i ↦ ‖⟪B i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, B.repr_apply_apply, B.repr.norm_map] using h
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum.summable, hsum.tsum_eq]

set_option maxHeartbeats 350000 in
/-- The heat norm of one occupation vector computed from the energy eigenbasis. -/
theorem occupationHeatNorm_eq_eigenSum {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : Box) (B : HilbertBasis ι ℂ H) (J : H →ₗᵢ[ℂ] BosonicL2 b)
    (A : ConfigurationL2 b →L[ℂ] ConfigurationL2 b) (hA : IsSelfAdjoint A)
    (t : ℝ) (E : ι → ℝ) (n : Occupation b.particles)
    (hRange : ∃ x : H, (J x).val = A ((occupationBasis b) n).val)
    (hEigen : ∀ i, A (J (B i)).val = (Real.exp (-t * E i) : ℂ) • (J (B i)).val) :
    ENNReal.ofReal (‖A ((occupationBasis b) n).val‖ ^ 2) =
      ∑' i, ENNReal.ofReal (Real.exp (-(t + t) * E i) *
        ‖⟪J (B i), (occupationBasis b) n⟫_ℂ‖ ^ 2) := by
  have hSym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA
  obtain ⟨x, hx⟩ := hRange
  have hnorm : ‖A ((occupationBasis b) n).val‖ = ‖x‖ := by
    rw [← hx]
    exact J.norm_map x
  rw [hnorm, ← tsum_ofReal_norm_sq_inner_basis B x]
  apply tsum_congr
  intro i
  have hinner : ⟪B i, x⟫_ℂ = ⟪(J (B i)).val, A ((occupationBasis b) n).val⟫_ℂ := by
    rw [← hx]
    exact (J.inner_map_map (B i) x).symm
  have heq : ⟪B i, x⟫_ℂ = (Real.exp (-t * E i) : ℂ) *
      ⟪J (B i), (occupationBasis b) n⟫_ℂ := by
    have hcomm : ⟪A (J (B i)).val, ((occupationBasis b) n).val⟫_ℂ =
        ⟪(J (B i)).val, A ((occupationBasis b) n).val⟫_ℂ := hSym _ _
    rw [hinner, ← hcomm, hEigen i, inner_smul_left, Complex.conj_ofReal]
    rfl
  rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
  have hw : Real.exp (-t * E i) ^ 2 = Real.exp (-(t + t) * E i) := by
    rw [← Real.exp_nat_mul]
    congr 1
    simp only [Nat.cast_ofNat]
    ring
  rw [hw]

set_option maxHeartbeats 350000 in
private theorem occupationTrace_eq_eigenTrace {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : Box) (B : HilbertBasis ι ℂ H) (J : H →ₗᵢ[ℂ] BosonicL2 b)
    (A : ConfigurationL2 b →L[ℂ] ConfigurationL2 b) (hA : IsSelfAdjoint A)
    (t : ℝ) (E : ι → ℝ)
    (hRange : ∀ n, ∃ x : H, (J x).val = A ((occupationBasis b) n).val)
    (hEigen : ∀ i, A (J (B i)).val = (Real.exp (-t * E i) : ℂ) • (J (B i)).val)
    (hSum : Summable (fun i ↦ Real.exp (-(t + t) * E i))) :
    (∑' n, ENNReal.ofReal (‖A ((occupationBasis b) n).val‖ ^ 2)) =
      ENNReal.ofReal (∑' i, Real.exp (-(t + t) * E i)) := by
  let w (i : ι) := Real.exp (-(t + t) * E i)
  let P (i : ι) (n : Occupation b.particles) :=
    ‖⟪J (B i), (occupationBasis b) n⟫_ℂ‖ ^ 2
  have hrow (n : Occupation b.particles) :
      ENNReal.ofReal (‖A ((occupationBasis b) n).val‖ ^ 2) = ∑' i, ENNReal.ofReal (w i * P i n) :=
    occupationHeatNorm_eq_eigenSum b B J A hA t E n (hRange n) hEigen
  have hcol (i : ι) : (∑' n, ENNReal.ofReal (w i * P i n)) = ENNReal.ofReal (w i) := by
    have hw : 0 ≤ w i := (Real.exp_pos _).le
    simp_rw [ENNReal.ofReal_mul hw]
    rw [ENNReal.tsum_mul_left]
    have heq (n : Occupation b.particles) : P i n = ‖⟪(occupationBasis b) n, J (B i)⟫_ℂ‖ ^ 2 := by
      dsimp only [P]
      exact congrArg (fun r : ℝ ↦ r ^ 2) (norm_inner_symm (𝕜 := ℂ) (J (B i)) ((occupationBasis b) n))
    simp_rw [heq]
    rw [tsum_ofReal_norm_sq_inner_basis, J.norm_map, B.orthonormal.norm_eq_one, one_pow,
      ENNReal.ofReal_one, mul_one]
  simp_rw [hrow]
  rw [ENNReal.tsum_comm]
  simp_rw [hcol]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun i ↦ (Real.exp_pos _).le) hSum).symm

/-- The physical canonical partition function in the specified box. -/
def interactionPartitionFunction (b : Box) (v : Interaction) (T : Temperature) : ℝ :=
  match v with
  | .bounded w => partitionFunction (boundedEigenenergy b w) T
  | .hardSphere a => partitionFunction (hardSphereEigenenergy b a) T

theorem labelledHalfHeat_trace_eq_partitionFunction (b : Box) (v : Interaction) (T : Temperature) :
    let t := T.val⁻¹ / 2
    let ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
    (∑' n, ENNReal.ofReal (‖labelledHeat b v t ht ((occupationBasis b) n).val‖ ^ 2)) =
      ENNReal.ofReal (interactionPartitionFunction b v T) := by
  let t := T.val⁻¹ / 2
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
  have hb (e : ℝ) : Real.exp (-(t + t) * e) = Real.exp (-e / T.val) := by
    congr 1
    simp only [t, div_eq_mul_inv]
    ring
  change (∑' n, ENNReal.ofReal (‖labelledHeat b v t ht ((occupationBasis b) n).val‖ ^ 2)) =
    ENNReal.ofReal (interactionPartitionFunction b v T)
  cases v with
  | bounded v =>
    have hBol : (fun i ↦ Real.exp (-(t + t) * boundedEigenenergy b v i)) =
        boltzmannWeight (boundedEigenenergy b v) T := funext (fun i ↦ hb (boundedEigenenergy b v i))
    have hS : Summable (fun i ↦ Real.exp (-(t + t) * boundedEigenenergy b v i)) := by
      rw [hBol]
      exact (boundedBoltzmannTrace b v T).1
    have hR (n : Occupation b.particles) :
        ∃ x : BosonicL2 b, x.val = labelledHeat b (.bounded v) t ht ((occupationBasis b) n).val := by
      refine ⟨boundedHeat b v t ((occupationBasis b) n), ?_⟩
      have he := DFunLike.congr_fun (softConfigurationHeat_comp_subtypeL b v ht.le) ((occupationBasis b) n)
      change softConfigurationHeat b v t ((occupationBasis b) n).val =
        (boundedHeat b v t ((occupationBasis b) n)).val at he
      rw [softConfigurationHeat_of_nonneg b v ht.le] at he
      exact he.symm
    have hE (i : BoundedEigenIndex b v) :
        labelledHeat b (.bounded v) t ht (boundedEigenbasis b v i).val =
          (Real.exp (-t * boundedEigenenergy b v i) : ℂ) • (boundedEigenbasis b v i).val := by
      rw [labelledHeat, ← softConfigurationHeat_of_nonneg b v ht.le]
      exact softConfigurationHeat_boundedEigenbasis b v ht.le i
    let J : BosonicL2 b →ₗᵢ[ℂ] BosonicL2 b := ⟨LinearMap.id, fun _ ↦ rfl⟩
    have h := occupationTrace_eq_eigenTrace b (boundedEigenbasis b v) J
      (labelledHeat b (.bounded v) t ht) (isSelfAdjoint_labelledHeat b (.bounded v) ht)
      t (boundedEigenenergy b v) hR hE hS
    rw [hBol] at h
    exact h
  | hardSphere a =>
    let J : HardSphereL2 b a.val →ₗᵢ[ℂ] BosonicL2 b :=
      ⟨(hardSphereSubmodule b a.val).subtype, fun _ ↦ rfl⟩
    have hBol : (fun i ↦ Real.exp (-(t + t) * hardSphereEigenenergy b a i)) =
        boltzmannWeight (hardSphereEigenenergy b a) T := funext (fun i ↦ hb (hardSphereEigenenergy b a i))
    have hS : Summable (fun i ↦ Real.exp (-(t + t) * hardSphereEigenenergy b a i)) := by
      rw [hBol]
      exact (hardSphereBoltzmannTrace b a T).1
    have hR (n : Occupation b.particles) :
        ∃ x : HardSphereL2 b a.val, (J x).val = labelledHeat b (.hardSphere a) t ht ((occupationBasis b) n).val :=
      exists_hardSphereL2_killedTransition b a t ((occupationBasis b) n)
    have hE (i : HardSphereEigenIndex b a) :
        labelledHeat b (.hardSphere a) t ht (J (hardSphereEigenbasis b a i)).val =
          (Real.exp (-t * hardSphereEigenenergy b a i) : ℂ) • (J (hardSphereEigenbasis b a i)).val :=
      killedTransition_hardSphereEigenvector b a ht i
    have h := occupationTrace_eq_eigenTrace b (hardSphereEigenbasis b a) J
      (labelledHeat b (.hardSphere a) t ht) (isSelfAdjoint_labelledHeat b (.hardSphere a) ht)
      t (hardSphereEigenenergy b a) hR hE hS
    rw [hBol] at h
    exact h

end
end BoseEinstein
