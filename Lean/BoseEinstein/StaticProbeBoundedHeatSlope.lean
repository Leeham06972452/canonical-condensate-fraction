import BoseEinstein.StaticProbeHardSphereDerivative
import BoseEinstein.ColdNativeSoftSpectral
import BoseEinstein.IdealAnnulusFormTrace

/-! # The initial physical heat slope for a bounded repulsion -/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
open private tendsto_repulsiveExpSlope abs_repulsiveExpSlope_le from BoseEinstein.StaticProbeHardSphereDerivative
open private bounded_spectralEnergy_le_form from BoseEinstein.IdealAnnulusFormTrace
open private labelledHeat_bounded_eigenvector from BoseEinstein.ColdNativeSoftSpectral

noncomputable section

private theorem boundedLabelledHeat_diagonal_hasSum (b : Box) (v : BoundedRepulsion)
    {t : ℝ} (ht : 0 < t) (x : BosonicL2 b) :
    HasSum (fun i ↦ Real.exp (-t * boundedEigenenergy b v i) * ‖(boundedEigenbasis b v).repr x i‖ ^ 2)
      (⟪x.val, labelledHeat b (.bounded v) t ht x.val⟫_ℂ).re := by
  let B := boundedEigenbasis b v
  let A := (labelledHeat b (.bounded v) t ht).comp (bosonicSubmodule b).subtypeL
  let L : ConfigurationL2 b →L[ℝ] ℝ :=
    Complex.reCLM.comp ((innerSL ℂ x.val).restrictScalars ℝ)
  have h := (B.hasSum_repr x).mapL A
  have h' := h.mapL L
  refine h'.congr_fun (fun i ↦ ?_)
  symm
  change (⟪x.val, A ((B.repr x i) • B i)⟫_ℂ).re = _
  rw [map_smul]
  have hEig : A (B i) = (Real.exp (-t * boundedEigenenergy b v i) : ℂ) • (B i).val :=
    labelledHeat_bounded_eigenvector b v ht i
  rw [hEig, inner_smul_right, inner_smul_right]
  have hC : ⟪x.val, (B i).val⟫_ℂ = conj (B.repr x i) := by
    rw [HilbertBasis.repr_apply_apply, ← inner_conj_symm]
    rfl
  rw [hC, mul_left_comm, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The right derivative of the unweighted bounded-repulsion heat diagonal
exists at every physical form state. Its energy is bounded by the quadratic form. -/
theorem exists_tendsto_boundedLabelledHeat_formSlope (b : Box) (v : BoundedRepulsion)
    (u : hilbertFormDomain b (.bounded v)) :
    let f := (formEmbedding b (.bounded v) u).val
    ∃ e ≤ quadraticEnergy b (.bounded v) (hilbertJetEquiv b u.val),
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        ((⟪f, labelledHeat b (.bounded v) t ht f⟫_ℂ).re - ‖f‖ ^ 2) / t else 0)
        (𝓝[>] 0) (𝓝 (-e)) := by
  intro f
  obtain ⟨e, hE, he⟩ := bounded_spectralEnergy_le_form b v u
  refine ⟨e, he, ?_⟩
  let x := formEmbedding b (.bounded v) u
  let B := boundedEigenbasis b v
  let E := boundedEigenenergy b v
  let P (i : BoundedEigenIndex b v) := ‖B.repr x i‖ ^ 2
  change HasSum (fun i ↦ E i * P i) e at hE
  have hP : HasSum P (‖f‖ ^ 2) := by
    change HasSum P (‖x‖ ^ 2)
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (B.repr x)
    simpa only [P, ENNReal.toReal_ofNat, Real.rpow_two, B.repr.norm_map] using h
  have hLimit := tendsto_tsum_of_dominated_convergence hE.summable
    (fun i ↦ (tendsto_repulsiveExpSlope (E i)).mul_const (P i))
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, ‖((Real.exp (-t * E i) - 1) / t) * P i‖ ≤ E i * P i by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht i
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (abs_repulsiveExpSlope_le (boundedEigenenergy_nonneg b v i) ht)
        (sq_nonneg _))
  have hLimit' : Tendsto (fun t : ℝ ↦ ∑' i, ((Real.exp (-t * E i) - 1) / t) * P i)
      (𝓝[>] 0) (𝓝 (-e)) := by
    have heq : (∑' i, -E i * P i) = -e := by
      simp only [neg_mul, tsum_neg, hE.tsum_eq]
    rwa [heq] at hLimit
  refine hLimit'.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  change 0 < t at ht
  rw [dite_eq_left ht]
  have hQuot := ((boundedLabelledHeat_diagonal_hasSum b v ht x).sub hP).div_const t
  refine (hQuot.congr_fun (fun i ↦ ?_)).tsum_eq
  change ((Real.exp (-t * E i) - 1) / t) * P i = (Real.exp (-t * E i) * P i - P i) / t
  ring

end
end BoseEinstein
