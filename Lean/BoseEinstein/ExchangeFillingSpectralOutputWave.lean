import BoseEinstein.LocalExchangeOutputMarginal
import BoseEinstein.ScatteringTrialDensityMatrixTrace

/-!
# Spectral density of exchange outputs

Square-summable spectator columns yield a compact positive density. Its
spectral resolution represents the same bounded-observable expectation.
-/

namespace BoseEinstein

open Filter InnerProductSpace MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

variable {S H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem exchangeCoeff_hasSum_norm_sq (x : OccupationAmplitudes S) :
    HasSum (fun i ↦ ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x

omit [CompleteSpace H] in
private theorem isCompactOperator_exchangeRankOne {C : Type*} [NormedAddCommGroup C]
    [InnerProductSpace ℂ C] (u : H) (v : C) : IsCompactOperator (rankOne ℂ u v) := by
  let A : ℂ →L[ℂ] H := (ContinuousLinearMap.id ℂ ℂ).smulRight u
  have hA : IsCompactOperator A := isCompactOperator_of_locallyCompactSpace_rng A
  exact hA.comp_clm (innerSL ℂ v)

private theorem exchangeFiniteSynthesis_adjoint_apply [DecidableEq S]
    (u : S → H) (s : Finset S) (x : H) (i : S) :
    (∑ j ∈ s, rankOne ℂ (u j) (lp.single 2 j (1 : ℂ))).adjoint x i =
      if i ∈ s then ⟪u i, x⟫_ℂ else 0 := by
  rw [map_sum]
  simp only [sum_apply, adjoint_rankOne, rankOne_apply,
    lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact Finset.sum_ite_eq _ _ _

/-- Square-summability of the columns suffices for compactness of the synthesis
operator, even when the target Hilbert space is infinite dimensional. -/
theorem isCompactOperator_exchangeColumnSynthesis (u : S → H)
    (hu : Summable fun i ↦ ‖u i‖ ^ 2) : IsCompactOperator (scatteringTrialSynthesis u hu) := by
  classical
  let A := scatteringTrialSynthesis u hu
  let K : Set (OccupationAmplitudes S →L[ℂ] H) := { T | IsCompactOperator T }
  have hK : IsClosed K := isClosed_setOfPred_isCompactOperator
  change A ∈ K
  rw [← hK.closure_eq]
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  have hε₂ : 0 < (ε / 2) ^ 2 := by positivity
  obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.1 hu.hasSum _ hε₂).exists
  let B : OccupationAmplitudes S →L[ℂ] H := ∑ i ∈ s, rankOne ℂ (u i) (lp.single 2 i 1)
  have hB : B ∈ K := by
    change IsCompactOperator B
    dsimp only [B]
    clear hs
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        change IsCompactOperator (0 : OccupationAmplitudes S → H)
        exact isCompactOperator_zero
    | insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact (isCompactOperator_exchangeRankOne _ _).add ih
  let a (i : S) : ℝ := if i ∈ s then 0 else ‖u i‖ ^ 2
  have ha₀ (i : S) : 0 ≤ a i := by dsimp only [a]; split <;> positivity
  have ha : Summable a := hu.of_nonneg_of_le ha₀ (fun i ↦ by
    dsimp only [a]
    split
    · positivity
    · rfl)
  have hTail : (∑' i, a i) < (ε / 2) ^ 2 := by
    have h := hu.sum_add_tsum_compl (s := s)
    rw [tsum_subtype (↑s : Set S)ᶜ (fun i : S ↦ ‖u i‖ ^ 2)] at h
    have hEq : (↑s : Set S)ᶜ.indicator (fun i : S ↦ ‖u i‖ ^ 2) = a := by
      funext i
      by_cases hi : i ∈ s <;> simp [a, hi]
    rw [hEq] at h
    rw [Real.dist_eq] at hs
    linarith only [h, (abs_lt.mp hs).1]
  refine ⟨B, hB, ?_⟩
  rw [dist_eq_norm, ← ContinuousLinearMap.adjoint.norm_map (A - B)]
  apply lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (show 0 ≤ ε / 2 by positivity) ?_)
    (by linarith)
  intro x
  have hpoint (i : S) : ‖(A - B).adjoint x i‖ ^ 2 ≤ a i * ‖x‖ ^ 2 := by
    rw [map_sub, sub_apply, lp.coeFn_sub, Pi.sub_apply,
      exchangeFiniteSynthesis_adjoint_apply, scatteringTrialSynthesis_adjoint_apply]
    by_cases hi : i ∈ s
    · simp [a, hi]
    · dsimp only [a]
      rw [ite_eq_right hi, ite_eq_right hi, sub_zero, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  have hnorm := (exchangeCoeff_hasSum_norm_sq ((A - B).adjoint x)).summable.tsum_le_tsum
    hpoint (ha.mul_right (‖x‖ ^ 2))
  rw [(exchangeCoeff_hasSum_norm_sq _).tsum_eq, tsum_mul_right] at hnorm
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [mul_pow]
  exact hnorm.trans (mul_le_mul_of_nonneg_right hTail.le (sq_nonneg _))

/-- The expectation of unnormalized columns, with their weights already included. -/
def exchangeColumnExpectation (u : S → H) : LocalExpectation H :=
  ∑' i, vectorExpectation (u i)

private theorem summable_exchangeColumnExpectation (u : S → H)
    (hu : Summable fun i ↦ ‖u i‖ ^ 2) : Summable fun i ↦ vectorExpectation (u i) :=
  Summable.of_norm_bounded hu (fun _ ↦ norm_vectorExpectation_le _)

theorem exchangeColumnExpectation_apply (u : S → H) (hu : Summable fun i ↦ ‖u i‖ ^ 2)
    (T : H →L[ℂ] H) : exchangeColumnExpectation u T = ∑' i, ⟪u i, T (u i)⟫_ℂ :=
  (ContinuousLinearMap.apply ℂ ℂ T).map_tsum (summable_exchangeColumnExpectation u hu)

private theorem exchangeExpectation_ext_of_comp_adjoint {ω φ : LocalExpectation H}
    (h : ∀ T : H →L[ℂ] H, ω (T.adjoint.comp T) = φ (T.adjoint.comp T)) : ω = φ := by
  let Δ := ω - φ
  have hΔ (T : H →L[ℂ] H) : Δ (T.adjoint.comp T) = 0 := sub_eq_zero.mpr (h T)
  let e := ContinuousLinearMap.id ℂ H
  have he : Δ e = 0 := by simpa [e, ContinuousLinearMap.adjoint_id] using hΔ e
  have hPair (T : H →L[ℂ] H) : Δ T + Δ T.adjoint = 0 := by
    have hx := hΔ (e + T)
    have he' : e.adjoint = e := ContinuousLinearMap.adjoint_id
    simp only [map_add, he', ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
      show ∀ U : H →L[ℂ] H, e.comp U = U from ContinuousLinearMap.id_comp,
      show ∀ U : H →L[ℂ] H, U.comp e = U from ContinuousLinearMap.comp_id,
      he, hΔ, zero_add, add_zero] at hx
    exact (add_comm _ _).trans hx
  apply ContinuousLinearMap.ext
  intro T
  have h₁ := hPair T
  have h₂ := hPair (Complex.I • T)
  have hAdj : (Complex.I • T).adjoint = -(Complex.I • T.adjoint) := by
    rw [map_smulₛₗ, Complex.conj_I, neg_smul]
  rw [hAdj, map_neg, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h₂
  have h₂' : Complex.I * (Δ T - Δ T.adjoint) = 0 := by linear_combination h₂
  have h₃ := (mul_eq_zero.mp h₂').resolve_left Complex.I_ne_zero
  apply sub_eq_zero.mp
  change Δ T = 0
  linear_combination h₁ / 2 + h₃ / 2

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]

open private scatteringTrialCoordinateBasis scatteringTrialCoordinateBasis_apply
  from BoseEinstein.ScatteringTrialDensityMatrixTrace

private theorem hasSum_exchangeSpectralForm_normSq (J : U →L[ℂ] H)
    (hJ : Function.Injective J) (u : S → U) (hu : Summable fun i ↦ ‖u i‖ ^ 2)
    (hA : IsCompactOperator (J.comp (scatteringTrialSynthesis u hu))) (T : H →L[ℂ] H) :
    HasSum (fun i ↦ scatteringTrialEigenvalue i * ‖T (J (scatteringTrialEigenform
      (J.comp (scatteringTrialSynthesis u hu)) hA (scatteringTrialSynthesis u hu) i))‖ ^ 2)
      (∑' i, ‖T (J (u i))‖ ^ 2) := by
  classical
  have h := scatteringTrialEigenform_map_normSq_hasSum J (scatteringTrialSynthesis u hu)
    hJ hA (scatteringTrialCoordinateBasis (ι := S)) (T.comp J) (by
      simpa using scatteringTrial_summable_map_normSq u hu (T.comp J))
  simpa only [ContinuousLinearMap.comp_apply, scatteringTrialCoordinateBasis_apply, scatteringTrialSynthesis_single] using h

/-- The positive eigenvalues sum to the squared norms of the original columns. -/
theorem hasSum_exchangeSpectralForm_eigenvalue (J : U →L[ℂ] H)
    (hJ : Function.Injective J) (u : S → U) (hu : Summable fun i ↦ ‖u i‖ ^ 2)
    (hA : IsCompactOperator (J.comp (scatteringTrialSynthesis u hu))) :
    HasSum (fun i : ScatteringTrialEigenIndex (J.comp (scatteringTrialSynthesis u hu)) ↦
      scatteringTrialEigenvalue i) (∑' i, ‖J (u i)‖ ^ 2) := by
  have h := hasSum_exchangeSpectralForm_normSq J hJ u hu hA (ContinuousLinearMap.id ℂ H)
  refine h.congr_fun (fun i ↦ ?_)
  change scatteringTrialEigenvalue i = scatteringTrialEigenvalue i *
    ‖(J ∘ scatteringTrialEigenform (J.comp (scatteringTrialSynthesis u hu)) hA
      (scatteringTrialSynthesis u hu)) i‖ ^ 2
  rw [(scatteringTrialEigenform_orthonormal J (scatteringTrialSynthesis u hu) hA).norm_eq_one i,
    one_pow, mul_one]

set_option maxHeartbeats 950000 in
/-- The spectral resolution agrees with the column mixture on every bounded
observable, including observables which are not diagonal in the eigenbasis. -/
theorem exchangeColumnExpectation_eq_spectralForm (J : U →L[ℂ] H)
    (hJ : Function.Injective J) (u : S → U) (hu : Summable fun i ↦ ‖u i‖ ^ 2)
    (hA : IsCompactOperator (J.comp (scatteringTrialSynthesis u hu))) :
    exchangeColumnExpectation (J ∘ u) = mixedLocalExpectation
      (fun i ↦ scatteringTrialEigenvalue i)
      (J ∘ scatteringTrialEigenform (J.comp (scatteringTrialSynthesis u hu)) hA
        (scatteringTrialSynthesis u hu)) := by
  let A := J.comp (scatteringTrialSynthesis u hu)
  let e := J ∘ scatteringTrialEigenform A hA (scatteringTrialSynthesis u hu)
  let r : ScatteringTrialEigenIndex A → ℝ := fun i ↦ scatteringTrialEigenvalue i
  have hr (i) : 0 ≤ r i := (scatteringTrialEigenvalue_pos A hA i).le
  have hrS : Summable r := (hasSum_exchangeSpectralForm_eigenvalue J hJ u hu hA).summable
  have he (i) : ‖e i‖ ≤ 1 :=
    ((scatteringTrialEigenform_orthonormal J (scatteringTrialSynthesis u hu) hA).norm_eq_one i).le
  change exchangeColumnExpectation (J ∘ u) = mixedLocalExpectation r e
  apply exchangeExpectation_ext_of_comp_adjoint
  intro T
  have hU := scatteringTrial_summable_map_normSq u hu (T.comp J)
  have hS := hasSum_exchangeSpectralForm_normSq J hJ u hu hA T
  change HasSum (fun i ↦ r i * ‖T (e i)‖ ^ 2) (∑' i, ‖T (J (u i))‖ ^ 2) at hS
  have hJu : Summable (fun i ↦ ‖(J ∘ u) i‖ ^ 2) := scatteringTrial_summable_map_normSq u hu J
  rw [exchangeColumnExpectation_apply (J ∘ u) hJu,
    mixedLocalExpectation_apply r e hr hrS he]
  simp_rw [ContinuousLinearMap.comp_apply, T.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Function.comp_apply]
  exact (Complex.ofRealCLM.map_tsum hU).symm.trans (hS.mapL Complex.ofRealCLM).tsum_eq.symm

end
end BoseEinstein
