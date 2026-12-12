import BoseEinstein.CanonicalLaw
import BoseEinstein.TraceFromEigen
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# The canonical occupation measurement in the heat trace

The weight of an observed occupation is the squared heat norm of its
basis vector at half the inverse temperature, divided by the physical
partition function. Nonnegative occupation observables can therefore
be inserted as weights in the occupation-basis trace.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem spectralOccupation_singleton_mul_partition
    {ι H : Type*} [Nonempty ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : Box) (B : HilbertBasis ι ℂ H) (J : H →ₗᵢ[ℂ] BosonicL2 b)
    (A : ConfigurationL2 b →L[ℂ] ConfigurationL2 b) (hA : IsSelfAdjoint A)
    (T : Temperature) (E : ι → ℝ) (hSum : Summable (boltzmannWeight E T)) (n : Occupation b.particles)
    (hRange : ∃ x : H, (J x).val = A ((occupationBasis b) n).val)
    (hEigen : ∀ i, A (J (B i)).val =
      (Real.exp (-(T.val⁻¹ / 2) * E i) : ℂ) • (J (B i)).val) :
    ENNReal.ofReal (partitionFunction E T) *
      (spectralOccupationDistribution (occupationBasis b) E (fun i ↦ J (B i))
        (J.orthonormal_comp_iff.mpr B.orthonormal) T hSum : Measure (Occupation b.particles)) {n} =
      ENNReal.ofReal (‖A ((occupationBasis b) n).val‖ ^ 2) := by
  rw [spectralOccupationDistribution_singleton, ← ENNReal.tsum_mul_left,
    occupationHeatNorm_eq_eigenSum b B J A hA _ E n hRange hEigen]
  apply tsum_congr
  intro i
  let Z := ENNReal.ofReal (partitionFunction E T)
  have hZ0 : Z ≠ 0 := (ENNReal.ofReal_pos.mpr (partitionFunction_pos E T hSum)).ne'
  have hZt : Z ≠ ∞ := ENNReal.ofReal_ne_top
  have hw : Real.exp (-(T.val⁻¹ / 2 + T.val⁻¹ / 2) * E i) = boltzmannWeight E T i := by
    unfold boltzmannWeight
    congr 1
    simp only [div_eq_mul_inv]
    ring
  rw [hw, ENNReal.ofReal_mul (boltzmannWeight_pos E T i).le, HilbertBasis.repr_apply_apply,
    norm_inner_symm (𝕜 := ℂ) (J (B i)) ((occupationBasis b) n)]
  let w := ENNReal.ofReal (boltzmannWeight E T i)
  let h := ENNReal.ofReal (‖⟪(occupationBasis b) n, J (B i)⟫_ℂ‖ ^ 2)
  change Z * (w * Z⁻¹ * h) = w * h
  calc
    _ = (Z * Z⁻¹) * (w * h) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel hZ0 hZt, one_mul]

private theorem hardSphereDomain_nonempty_of_partition_pos (b : Box) (a : {a : ℝ // 0 < a})
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T) :
    (hardSphereDomain b a.val).Nonempty := by
  by_contra h
  let _ : IsEmpty (HardSphereEigenIndex b a) := ⟨fun i ↦ by
    let ψ := hardSphereEigenbasis b a i
    have hz : ψ.val.val = 0 := by
      apply Lp.ext
      filter_upwards [(mem_hardSphereSubmodule b a.val ψ.val).mp ψ.property,
        Lp.coeFn_zero ℂ (2 : ℝ≥0∞) (volume : Measure (Configuration b))] with X hX h0
      exact (hX (fun hmem ↦ h ⟨X, hmem⟩)).trans h0.symm
    have hp : ψ = 0 := Subtype.ext (Subtype.ext hz)
    have hn : ‖ψ‖ = 1 := (hardSphereEigenbasis b a).orthonormal.norm_eq_one i
    rw [hp, norm_zero] at hn
    exact zero_ne_one hn⟩
  change 0 < ∑' i, boltzmannWeight (hardSphereEigenenergy b a) T i at hZ
  rw [tsum_empty] at hZ
  exact (lt_irrefl 0) hZ

set_option maxHeartbeats 450000 in
/-- The physical Gibbs weight of one occupation computed as a half-period
heat norm. -/
theorem canonicalOccupation_singleton_mul_partition (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) (n : Occupation b.particles) :
    let t := T.val⁻¹ / 2
    let ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
    ENNReal.ofReal (interactionPartitionFunction b v T) *
      (canonicalOccupationLaw v b T : Measure (Occupation b.particles)) {n} =
      ENNReal.ofReal (‖labelledHeat b v t ht ((occupationBasis b) n).val‖ ^ 2) := by
  let t := T.val⁻¹ / 2
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
  change ENNReal.ofReal (interactionPartitionFunction b v T) *
      (canonicalOccupationLaw v b T : Measure (Occupation b.particles)) {n} =
    ENNReal.ofReal (‖labelledHeat b v t ht ((occupationBasis b) n).val‖ ^ 2)
  cases v with
  | bounded v =>
    let _ := boundedEigenIndex_nonempty b v
    let J : BosonicL2 b →ₗᵢ[ℂ] BosonicL2 b := ⟨LinearMap.id, fun _ ↦ rfl⟩
    have hR : ∃ x : BosonicL2 b, (J x).val =
        labelledHeat b (.bounded v) t ht ((occupationBasis b) n).val := by
      refine ⟨boundedHeat b v t ((occupationBasis b) n), ?_⟩
      have he := DFunLike.congr_fun (softConfigurationHeat_comp_subtypeL b v ht.le) ((occupationBasis b) n)
      change softConfigurationHeat b v t ((occupationBasis b) n).val =
        (boundedHeat b v t ((occupationBasis b) n)).val at he
      rw [softConfigurationHeat_of_nonneg b v ht.le] at he
      exact he.symm
    have hE (i : BoundedEigenIndex b v) : labelledHeat b (.bounded v) t ht (J (boundedEigenbasis b v i)).val =
        (Real.exp (-t * boundedEigenenergy b v i) : ℂ) • (J (boundedEigenbasis b v i)).val := by
      rw [labelledHeat, ← softConfigurationHeat_of_nonneg b v ht.le]
      exact softConfigurationHeat_boundedEigenbasis b v ht.le i
    exact spectralOccupation_singleton_mul_partition b (boundedEigenbasis b v) J
      (labelledHeat b (.bounded v) t ht) (isSelfAdjoint_labelledHeat b (.bounded v) ht)
      T (boundedEigenenergy b v) (boundedBoltzmannTrace b v T).1 n hR hE
  | hardSphere a =>
    have hdom := hardSphereDomain_nonempty_of_partition_pos b a T hZ
    let _ := hardSphereL2_nontrivial_of_domain_nonempty b hdom
    let _ := hardSphereEigenIndex_nonempty b a
    let J : HardSphereL2 b a.val →ₗᵢ[ℂ] BosonicL2 b :=
      ⟨(hardSphereSubmodule b a.val).subtype, fun _ ↦ rfl⟩
    have hR : ∃ x : HardSphereL2 b a.val, (J x).val =
        labelledHeat b (.hardSphere a) t ht ((occupationBasis b) n).val :=
      exists_hardSphereL2_killedTransition b a t ((occupationBasis b) n)
    have hE (i : HardSphereEigenIndex b a) :
        labelledHeat b (.hardSphere a) t ht (J (hardSphereEigenbasis b a i)).val =
          (Real.exp (-t * hardSphereEigenenergy b a i) : ℂ) • (J (hardSphereEigenbasis b a i)).val :=
      killedTransition_hardSphereEigenvector b a ht i
    rw [canonicalOccupationLaw_hardSphere_of_nonempty b a hdom T]
    exact spectralOccupation_singleton_mul_partition b (hardSphereEigenbasis b a) J
      (labelledHeat b (.hardSphere a) t ht) (isSelfAdjoint_labelledHeat b (.hardSphere a) ht)
      T (hardSphereEigenenergy b a) (hardSphereBoltzmannTrace b a T).1 n hR hE

/-- Inserting a nonnegative function of the joint measurement into the
canonical heat trace gives its expectation times the partition function. -/
theorem canonicalOccupation_lintegral_mul_partition (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) (f : Occupation b.particles → ℝ≥0∞) :
    let t := T.val⁻¹ / 2
    let ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
    ENNReal.ofReal (interactionPartitionFunction b v T) *
      (∫⁻ n, f n ∂(canonicalOccupationLaw v b T : Measure (Occupation b.particles))) =
      ∑' n, f n * ENNReal.ofReal (‖labelledHeat b v t ht ((occupationBasis b) n).val‖ ^ 2) := by
  let _ : Countable (Occupation b.particles) := (assignmentOccupation_surjective b.particles).countable
  dsimp only
  rw [lintegral_countable', ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [mul_left_comm, canonicalOccupation_singleton_mul_partition b v T hZ n]

end
end BoseEinstein
