import BoseEinstein.FiniteModeHusimiFrame
import BoseEinstein.LocalQuantumMeasurementEntropyPOVM
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Coherent effects for finite measurable outcome partitions
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace

noncomputable section

open private integrable_finiteHusimiCoefficient_kernel integral_finiteHusimiCoefficient_mul_conj
  from BoseEinstein.FiniteModeHusimiFrame

variable {A J : Type*} [Fintype A] [Fintype J]

/-- The effect of a measurable set of Glauber outcomes on a finite number
subspace, in the physical occupation coordinates. -/
def finiteHusimiSetEffect (n : A → J → ℕ) (Q : Set (J → ℂ)) :
    EuclideanSpace ℂ A →ₗ[ℂ] EuclideanSpace ℂ A where
  toFun v := WithLp.toLp 2 (fun a ↦ ∑ d, (∫ z in Q,
    finiteHusimiCoefficient (n a) z * conj (finiteHusimiCoefficient (n d) z)) * v d)
  map_add' u v := by
    ext a
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext a
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ mul_left_comm _ _ _)

theorem finiteHusimiSetEffect_apply (n : A → J → ℕ) (Q : Set (J → ℂ)) (v : EuclideanSpace ℂ A) (a : A) :
    finiteHusimiSetEffect n Q v a = ∑ d, (∫ z in Q,
      finiteHusimiCoefficient (n a) z * conj (finiteHusimiCoefficient (n d) z)) * v d := rfl

/-- The effect is the integral of the exact coherent rank-one kernel. -/
theorem inner_finiteHusimiSetEffect (n : A → J → ℕ) (Q : Set (J → ℂ)) (u v : EuclideanSpace ℂ A) :
    ⟪u, finiteHusimiSetEffect n Q v⟫_ℂ = ∫ z in Q,
      conj (finiteHusimiAmplitude n u z) * finiteHusimiAmplitude n v z := by
  let K (a d : A) (z : J → ℂ) := (conj (u a) * v d) *
    (finiteHusimiCoefficient (n a) z * conj (finiteHusimiCoefficient (n d) z))
  have hK (a d : A) : IntegrableOn (K a d) Q :=
    ((integrable_finiteHusimiCoefficient_kernel (n a) (n d)).const_mul _).integrableOn
  have hExpand (z : J → ℂ) :
      conj (finiteHusimiAmplitude n u z) * finiteHusimiAmplitude n v z = ∑ a, ∑ d, K a d z := by
    simp only [finiteHusimiAmplitude, map_sum, map_mul, starRingEnd_self_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ ↦ Finset.sum_congr rfl (fun d _ ↦ ?_))
    unfold K
    ring
  simp_rw [hExpand]
  rw [integral_finsetSum _ (fun a _ ↦ integrable_finsetSum _ (fun d _ ↦ hK a d)), PiLp.inner_apply]
  refine Finset.sum_congr rfl (fun a _ ↦ ?_)
  rw [integral_finsetSum _ (fun d _ ↦ hK a d), RCLike.inner_apply', finiteHusimiSetEffect_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d _ ↦ ?_)
  change _ = ∫ z in Q, (conj (u a) * v d) *
    (finiteHusimiCoefficient (n a) z * conj (finiteHusimiCoefficient (n d) z))
  rw [integral_const_mul]
  ring

theorem finiteHusimiSetEffect_symmetric (n : A → J → ℕ) (Q : Set (J → ℂ)) :
    (finiteHusimiSetEffect n Q).IsSymmetric := by
  intro u v
  rw [← inner_conj_symm (finiteHusimiSetEffect n Q u) v,
    inner_finiteHusimiSetEffect, inner_finiteHusimiSetEffect, ← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall (fun z ↦ by
    change conj (conj (finiteHusimiAmplitude n v z) * finiteHusimiAmplitude n u z) = _
    rw [map_mul, starRingEnd_self_apply, mul_comm])

/-- Outcome probabilities are coherent diagonal matrix elements of the
corresponding effect. -/
theorem finiteHusimiSetEffect_probability (n : A → J → ℕ) (Q : Set (J → ℂ)) (u : EuclideanSpace ℂ A) :
    (⟪u, finiteHusimiSetEffect n Q u⟫_ℂ).re = ∫ z in Q, ‖finiteHusimiAmplitude n u z‖ ^ 2 := by
  rw [inner_finiteHusimiSetEffect]
  have heq (z : J → ℂ) : conj (finiteHusimiAmplitude n u z) * finiteHusimiAmplitude n u z =
      ((‖finiteHusimiAmplitude n u z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [heq]
  rw [integral_complex_ofReal, Complex.ofReal_re]

theorem finiteHusimiSetEffect_nonneg (n : A → J → ℕ) (Q : Set (J → ℂ)) (u : EuclideanSpace ℂ A) :
    0 ≤ (⟪u, finiteHusimiSetEffect n Q u⟫_ℂ).re := by
  rw [finiteHusimiSetEffect_probability]
  exact integral_nonneg (fun _ ↦ sq_nonneg _)

theorem finiteHusimiSetEffect_univ (n : A → J → ℕ) (hn : Function.Injective n) :
    finiteHusimiSetEffect n univ = LinearMap.id := by
  classical
  ext v a
  change finiteHusimiSetEffect n univ v a = v a
  simp only [finiteHusimiSetEffect_apply, Measure.restrict_univ, integral_finiteHusimiCoefficient_mul_conj]
  rw [Fintype.sum_eq_single a]
  · simp
  · intro d hd
    rw [ite_eq_right (fun h ↦ hd (hn h).symm), zero_mul]

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Every finite measurable readout of the continuous coherent measurement
gives a positive operator-valued measurement. -/
theorem sum_finiteHusimiPartitionEffects (n : A → J → ℕ) (hn : Function.Injective n)
    {D : (J → ℂ) → X} (hD : Measurable D) :
    (∑ x, finiteHusimiSetEffect n (D ⁻¹' {x})) = LinearMap.id := by
  have hm (x : X) : MeasurableSet (D ⁻¹' {x}) := hD (measurableSet_singleton x)
  have hDis : Pairwise (Function.onFun Disjoint (fun x : X ↦ D ⁻¹' {x})) := by
    intro x y hxy
    exact (disjoint_singleton.mpr hxy).preimage D
  have hCover : (⋃ x : X, (D ⁻¹' {x})) = univ := by
    ext z
    simp
  rw [← finiteHusimiSetEffect_univ n hn]
  ext v a
  change (∑ x, finiteHusimiSetEffect n (D ⁻¹' {x})) v a = _
  simp only [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, finiteHusimiSetEffect_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ ↦ ?_)
  rw [← Finset.sum_mul, ← integral_iUnion_fintype hm hDis (fun _ ↦
    (integrable_finiteHusimiCoefficient_kernel (n a) (n d)).integrableOn), hCover]

/-- The checked quantum measurement inequality applies to arbitrary finite
measurable readouts of the actual coherent diagonal on a finite number subspace. -/
theorem finiteHusimi_partition_relativeEntropy_le {I K : Type*} [Fintype I] [Fintype K]
    (n : A → J → ℕ) (hn : Function.Injective n) {D : (J → ℂ) → X} (hD : Measurable D)
    (e : OrthonormalBasis I ℂ (EuclideanSpace ℂ A)) (f : OrthonormalBasis K ℂ (EuclideanSpace ℂ A))
    (r : I → ℝ) (s : K → ℝ) (hr : ∀ i, 0 ≤ r i) (hs : ∀ k, 0 < s k) :
    let p x := ∑ i, r i * ∫ z in D ⁻¹' {x}, ‖finiteHusimiAmplitude n (e i) z‖ ^ 2
    let q x := ∑ k, s k * ∫ z in D ⁻¹' {x}, ‖finiteHusimiAmplitude n (f k) z‖ ^ 2
    (∑ x, p x * (Real.log (p x) - Real.log (q x))) ≤
      ∑ ik : I × K, r ik.1 * Complex.normSq ⟪f ik.2, e ik.1⟫_ℂ *
        (Real.log (r ik.1) - Real.log (s ik.2)) := by
  simpa only [finitePOVMWeight, finiteHusimiSetEffect_probability] using
    finitePOVM_relativeEntropy_le (fun x ↦ finiteHusimiSetEffect n (D ⁻¹' {x}))
      (sum_finiteHusimiPartitionEffects n hn hD) (fun x ↦ finiteHusimiSetEffect_nonneg n (D ⁻¹' {x}))
      (fun x ↦ finiteHusimiSetEffect_symmetric n (D ⁻¹' {x})) e f r s hr hs

end
end BoseEinstein
