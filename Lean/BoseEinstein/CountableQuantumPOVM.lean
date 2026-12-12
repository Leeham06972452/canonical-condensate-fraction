import BoseEinstein.CountableQuantumMeasurementEntropy
import BoseEinstein.LocalQuantumMeasurementEntropyPOVM
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Finite positive-operator measurements on the full Hilbert space
-/

namespace BoseEinstein

open scoped BigOperators InnerProductSpace

noncomputable section

open private finitePOVMObservable_inner_re finitePOVMObservable_symmetric sum_inner_re_right
  from BoseEinstein.LocalQuantumMeasurementEntropyPOVM

variable {H X I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype X]

/-- The probability weight of a bounded effect in a countable spectral mixture. -/
def spectralPOVMWeight (A : H →L[ℂ] H) (e : I → H) (r : I → ℝ) : ℝ :=
  ∑' i, r i * (⟪e i, A (e i)⟫_ℂ).re

private theorem hilbertBasis_hasSum_normSq (f : HilbertBasis J ℂ H) (x : H) :
    HasSum (fun j ↦ Complex.normSq ⟪f j, x⟫_ℂ) (‖x‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (f.hasSum_inner_mul_inner x x)
  have hNorm : Complex.reCLM ⟪x, x⟫_ℂ = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  rw [hNorm] at h
  refine h.congr_fun (fun j ↦ ?_)
  change _ = (⟪x, f j⟫_ℂ * ⟪f j, x⟫_ℂ).re
  rw [← inner_conj_symm x (f j), mul_comm, Complex.mul_conj, Complex.ofReal_re]

private theorem orthonormal_normSq_summable {e : I → H} (he : Orthonormal ℂ e) (x : H) :
    Summable (fun i ↦ Complex.normSq ⟪e i, x⟫_ℂ) := by
  simpa only [Complex.normSq_eq_norm_sq] using he.inner_products_summable x

private theorem orthonormal_tsum_normSq_le {e : I → H} (he : Orthonormal ℂ e) (x : H) :
    (∑' i, Complex.normSq ⟪e i, x⟫_ℂ) ≤ ‖x‖ ^ 2 := by
  simpa only [Complex.normSq_eq_norm_sq] using he.tsum_inner_products_le x

private theorem summable_weighted_operator_normSq (V : H →L[ℂ] H)
    (e : I → H) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i) (hR : Summable r) (he : ∀ i, ‖e i‖ = 1) :
    Summable (fun i ↦ r i * ‖V (e i)‖ ^ 2) := by
  refine (hR.mul_right (‖V‖ ^ 2)).of_nonneg_of_le (fun i ↦ mul_nonneg (hr i) (sq_nonneg _)) ?_
  intro i
  apply mul_le_mul_of_nonneg_left _ (hr i)
  have h := V.le_opNorm (e i)
  rw [he i, mul_one] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

private theorem summable_spectralPOVMWeight (V : H →L[ℂ] H)
    (e : I → H) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i) (hR : Summable r) (he : ∀ i, ‖e i‖ = 1) :
    Summable (fun i ↦ r i * (⟪e i, V (e i)⟫_ℂ).re) := by
  refine (hR.mul_right ‖V‖).of_norm_bounded (fun i ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (hr i), Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (hr i)
  have h := V.le_opNorm (e i)
  rw [he i, mul_one] at h
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by simpa only [he i, one_mul] using h))

private def boundedPOVMObservable (A : X → H →L[ℂ] H) (z : X → ℝ) : H →L[ℂ] H :=
  ∑ x, (z x : ℂ) • A x

private theorem boundedPOVMObservable_toLinearMap (A : X → H →L[ℂ] H) (z : X → ℝ) :
    (boundedPOVMObservable A z).toLinearMap = finitePOVMObservable (fun x ↦ (A x).toLinearMap) z := by
  ext v
  simp only [boundedPOVMObservable, finitePOVMObservable, FunLike.coe_sum,
    LinearMap.sum_apply, Finset.sum_apply, smul_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe]

private theorem spectralPOVMWeight_observable (A : X → H →L[ℂ] H)
    (e : I → H) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i) (hR : Summable r) (he : ∀ i, ‖e i‖ = 1) (z : X → ℝ) :
    (∑ x, spectralPOVMWeight (A x) e r * z x) =
      ∑' i, r i * (⟪e i, boundedPOVMObservable A z (e i)⟫_ℂ).re := by
  have h (x : X) : Summable (fun i ↦ (r i * (⟪e i, A x (e i)⟫_ℂ).re) * z x) :=
    (summable_spectralPOVMWeight (A x) e r hr hR he).mul_right _
  simp only [spectralPOVMWeight, ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum (fun x _ ↦ h x)]
  refine tsum_congr (fun i ↦ ?_)
  have hT := finitePOVMObservable_inner_re (fun x ↦ (A x).toLinearMap) z (e i) (e i)
  rw [← boundedPOVMObservable_toLinearMap] at hT
  simp only [ContinuousLinearMap.coe_coe] at hT
  rw [hT, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ ↦ by ring)

private theorem spectralPOVMWeight_normSq_le (A : X → H →L[ℂ] H)
    (hOne : ∑ x, (A x).toLinearMap = LinearMap.id)
    (hPos : ∀ x v, 0 ≤ (⟪v, A x v⟫_ℂ).re)
    (hSymm : ∀ x, (A x).toLinearMap.IsSymmetric)
    (e : I → H) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i) (hR : Summable r) (he : ∀ i, ‖e i‖ = 1) (z : X → ℝ) :
    (∑' i, r i * ‖boundedPOVMObservable A z (e i)‖ ^ 2) ≤
      ∑ x, spectralPOVMWeight (A x) e r * z x ^ 2 := by
  rw [spectralPOVMWeight_observable A e r hr hR he (fun x ↦ z x ^ 2)]
  have H := summable_weighted_operator_normSq (boundedPOVMObservable A z) e r hr hR he
  refine H.tsum_le_tsum (fun i ↦ ?_)
    (summable_spectralPOVMWeight (boundedPOVMObservable A (fun x ↦ z x ^ 2)) e r hr hR he)
  apply mul_le_mul_of_nonneg_left _ (hr i)
  have hT := finitePOVMObservable_inner_re (fun x ↦ (A x).toLinearMap) (fun x ↦ z x ^ 2) (e i) (e i)
  rw [← boundedPOVMObservable_toLinearMap] at hT
  simp only [ContinuousLinearMap.coe_coe] at hT
  rw [hT]
  have h := norm_sq_finitePOVMObservable_le (fun x ↦ (A x).toLinearMap) hOne hPos
    (fun x u v ↦ hSymm x u v) z (e i)
  rwa [← boundedPOVMObservable_toLinearMap] at h

set_option maxHeartbeats 950000 in
/-- Finite outcome quantum data processing on a Hilbert space. The incident
state uses its orthonormal occupied spectral family. The ideal reference
uses a complete Hilbert basis with positive summable weights. -/
theorem countablePOVM_relativeEntropy_le (A : X → H →L[ℂ] H)
    (hOne : ∑ x, (A x).toLinearMap = LinearMap.id)
    (hPos : ∀ x v, 0 ≤ (⟪v, A x v⟫_ℂ).re)
    (hSymm : ∀ x, (A x).toLinearMap.IsSymmetric)
    (e : I → H) (he : Orthonormal ℂ e) (f : HilbertBasis J ℂ H)
    (r : I → ℝ) (s : J → ℝ) (hr : ∀ i, 0 ≤ r i) (hs : ∀ j, 0 < s j)
    (hR : Summable r) (hS : Summable s)
    (hSupport : ∀ x, 0 < spectralPOVMWeight (A x) e r → 0 < spectralPOVMWeight (A x) f s)
    (hLog : Summable (fun ij : I × J ↦ r ij.1 * Complex.normSq ⟪f ij.2, e ij.1⟫_ℂ *
      (Real.log (r ij.1) - Real.log (s ij.2)))) :
    let p x := spectralPOVMWeight (A x) e r
    let q x := spectralPOVMWeight (A x) f s
    (∑ x, p x * (Real.log (p x) - Real.log (q x))) ≤
      ∑' ij : I × J, r ij.1 * Complex.normSq ⟪f ij.2, e ij.1⟫_ℂ *
        (Real.log (r ij.1) - Real.log (s ij.2)) := by
  let p x := spectralPOVMWeight (A x) e r
  let q x := spectralPOVMWeight (A x) f s
  let u (ij : I × J) := ⟪f ij.2, e ij.1⟫_ℂ
  let V := boundedPOVMObservable A
  let lift (z : X → ℝ) (ij : I × J) := ⟪f ij.2, V z (e ij.1)⟫_ℂ
  have hrW : ∀ i, ‖e i‖ = 1 := he.norm_eq_one
  have hsW : ∀ j, ‖f j‖ = 1 := f.orthonormal.norm_eq_one
  have hs₀ (j) := (hs j).le
  have hPack (w : I → H) (hU : Summable (fun i ↦ r i * ‖w i‖ ^ 2)) :
      HasSum (fun ij : I × J ↦ r ij.1 * Complex.normSq ⟪f ij.2, w ij.1⟫_ℂ)
        (∑' i, r i * ‖w i‖ ^ 2) := by
    have hRow (i : I) : HasSum (fun j ↦ r i * Complex.normSq ⟪f j, w i⟫_ℂ) (r i * ‖w i‖ ^ 2) :=
      (hilbertBasis_hasSum_normSq f (w i)).mul_left (r i)
    have hPos (ij : I × J) : 0 ≤ r ij.1 * Complex.normSq ⟪f ij.2, w ij.1⟫_ℂ :=
      mul_nonneg (hr ij.1) (Complex.normSq_nonneg _)
    have hA := (summable_prod_of_nonneg hPos).2
      ⟨fun i ↦ (hRow i).summable, hU.congr (fun i ↦ (hRow i).tsum_eq.symm)⟩
    exact (hA.tsum_prod.trans (tsum_congr (fun i ↦ (hRow i).tsum_eq))) ▸ hA.hasSum
  have hW : HasSum (fun ij : I × J ↦ r ij.1 * Complex.normSq (u ij)) (∑' i, r i) := by
    have hU : Summable (fun i ↦ r i * ‖e i‖ ^ 2) := by simpa only [hrW, one_pow, mul_one] using hR
    simpa only [u, hrW, one_pow, mul_one] using hPack e hU
  refine measurement_relativeEntropy_le_of_summable_lift (Y := I × J) p q (fun ij ↦ r ij.1) (fun ij ↦ s ij.2) u lift
    (fun x ↦ tsum_nonneg (fun i ↦ mul_nonneg (hr i) (hPos x (e i)))) hSupport
    (fun ij ↦ hr ij.1) (fun ij ↦ hs ij.2) hW.summable hLog ?_ ?_ ?_
  · rw [hW.tsum_eq]
    have hMassSummable (x : X) := summable_spectralPOVMWeight (A x) e r hr hR hrW
    simp only [p, spectralPOVMWeight, ← Summable.tsum_finsetSum (fun x _ ↦ hMassSummable x)]
    refine tsum_congr (fun i ↦ ?_)
    rw [← Finset.mul_sum, sum_inner_re_right]
    have h := congrArg (fun T : H →ₗ[ℂ] H ↦ T (e i)) hOne
    simp only [LinearMap.sum_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe] at h
    rw [h]
    change r i * RCLike.re ⟪e i, e i⟫_ℂ = r i
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ), hrW i, one_pow, mul_one]
  · intro z
    have hU := hPack (fun i ↦ V z (e i)) (summable_weighted_operator_normSq (V z) e r hr hR hrW)
    have hL : Summable (fun ij : I × J ↦ r ij.1 * (star (u ij) * lift z ij).re) := by
      refine (hW.summable.add hU.summable).of_norm_bounded (fun ij ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (hr ij.1), Real.norm_eq_abs, ← mul_add]
      change r ij.1 * _ ≤ r ij.1 * (Complex.normSq (u ij) + Complex.normSq (lift z ij))
      apply mul_le_mul_of_nonneg_left _ (hr ij.1)
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_star, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      nlinarith only [sq_nonneg (‖u ij‖ - ‖lift z ij‖), sq_nonneg ‖u ij‖, sq_nonneg ‖lift z ij‖]
    refine ⟨hL, ?_⟩
    rw [hL.tsum_prod, spectralPOVMWeight_observable A e r hr hR hrW]
    refine tsum_congr (fun i ↦ ?_)
    change r i * (⟪e i, V z (e i)⟫_ℂ).re =
      ∑' j : J, r i * (star (u (i, j)) * lift z (i, j)).re
    rw [tsum_mul_left]
    congr 1
    have hParseval := (Complex.reCLM.hasSum (f.hasSum_inner_mul_inner (e i) (V z (e i)))).tsum_eq
    simp only [Complex.reCLM_apply] at hParseval
    simpa only [u, lift, ← starRingEnd_apply, inner_conj_symm] using hParseval.symm
  · intro z t ht
    have hRz := hPack (fun i ↦ V z (e i)) (summable_weighted_operator_normSq (V z) e r hr hR hrW)
    have hSym (v w : H) : ⟪V z v, w⟫_ℂ = ⟪v, V z w⟫_ℂ := by
      have h := finitePOVMObservable_symmetric (fun x ↦ (A x).toLinearMap) (fun x ↦ hSymm x) z v w
      rwa [← boundedPOVMObservable_toLinearMap] at h
    have hFlip (i : I) (j : J) : Complex.normSq (lift z (i, j)) =
        Complex.normSq ⟪e i, V z (f j)⟫_ℂ := by
      change Complex.normSq ⟪f j, V z (e i)⟫_ℂ = _
      rw [← hSym, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_inner_symm]
    have hSb (j : J) : Summable (fun i ↦ s j * Complex.normSq (lift z (i, j))) := by
      simpa only [hFlip] using (orthonormal_normSq_summable he (V z (f j))).mul_left (s j)
    have hSle (j : J) : (∑' i, s j * Complex.normSq (lift z (i, j))) ≤ s j * ‖V z (f j)‖ ^ 2 := by
      simp only [hFlip, tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (orthonormal_tsum_normSq_le he (V z (f j))) (hs₀ j)
    have hSN (j : J) : 0 ≤ ∑' i, s j * Complex.normSq (lift z (i, j)) :=
      tsum_nonneg (fun _ ↦ mul_nonneg (hs₀ j) (Complex.normSq_nonneg _))
    have hSNorm := summable_weighted_operator_normSq (V z) f s hs₀ hS hsW
    have hSs := hSNorm.of_nonneg_of_le hSN hSle
    have hSprod := (summable_prod_of_nonneg
      (fun ji : J × I ↦ mul_nonneg (hs₀ ji.1) (Complex.normSq_nonneg (lift z (ji.2, ji.1))))).2 ⟨hSb, hSs⟩
    have hSprod' : Summable (fun ij : I × J ↦ s ij.2 * Complex.normSq (lift z ij)) :=
      (Equiv.prodComm I J).summable_iff.2 hSprod
    have hSBound : (∑' ij : I × J, s ij.2 * Complex.normSq (lift z ij)) ≤
        ∑ x, q x * z x ^ 2 := by
      rw [← (Equiv.prodComm J I).tsum_eq (fun ij : I × J ↦ s ij.2 * Complex.normSq (lift z ij))]
      change (∑' ji : J × I, s ji.1 * Complex.normSq (lift z (ji.2, ji.1))) ≤ _
      rw [hSprod.tsum_prod]
      exact (hSs.tsum_le_tsum hSle hSNorm).trans (spectralPOVMWeight_normSq_le A hOne hPos hSymm f s hs₀ hS hsW z)
    have hRBound : (∑' ij : I × J, r ij.1 * Complex.normSq (lift z ij)) ≤
        ∑ x, p x * z x ^ 2 := hRz.tsum_eq.le.trans (spectralPOVMWeight_normSq_le A hOne hPos hSymm e r hr hR hrW z)
    let U (ij : I × J) := s ij.2 * Complex.normSq (lift z ij)
    let W (ij : I × J) := r ij.1 * Complex.normSq (lift z ij)
    have hTerm (ij : I × J) : (s ij.2 + t * r ij.1) * Complex.normSq (lift z ij) =
        U ij + t * W ij := by dsimp only [U, W]; ring
    simp only [hTerm]
    refine ⟨hSprod'.add (hRz.summable.mul_left _), ?_⟩
    rw [hSprod'.tsum_add (hRz.summable.mul_left _), tsum_mul_left]
    refine (add_le_add hSBound (mul_le_mul_of_nonneg_left hRBound ht.le)).trans_eq ?_
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ ↦ by ring)

end
end BoseEinstein
