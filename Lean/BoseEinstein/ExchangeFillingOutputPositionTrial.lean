import BoseEinstein.ExchangeFillingOutputTrialWave
import BoseEinstein.LocalExchangeOutputMarginalPosition
import BoseEinstein.HardSphereRealMultiplication
import BoseEinstein.SpectralObservableExpectation

/-! Exact position observables in the physical spectral exchange output. -/

namespace BoseEinstein
open MeasureTheory Filter Set
open scoped InnerProductSpace ENNReal

open private inner_boundedRealMultiplication_re from BoseEinstein.LocalExchangeOutputMarginalPosition

noncomputable section

private theorem summable_exchangePosition_pairing {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : I → H) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (A : H →L[ℂ] H)
    (hS : Summable (fun i ↦ w i * ‖v i‖ ^ 2)) :
    Summable (fun i ↦ (w i : ℂ) * ⟪v i, A (v i)⟫_ℂ) := by
  apply Summable.of_norm_bounded (hS.mul_left ‖A‖)
  intro i
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i)]
  calc
    _ ≤ w i * (‖v i‖ * ‖A (v i)‖) := mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (hw i)
    _ ≤ w i * (‖v i‖ * (‖A‖ * ‖v i‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)) (hw i)
    _ = _ := by ring

set_option maxHeartbeats 2300000 in
/-- The actual sector of the auxiliary Fock trial retains every bounded symmetric
position expectation of its physical form-domain columns, including zero-weight sectors. -/
theorem exchangeFillingFockOfColumns_weightedPositionTest {L : SideLength} {v : Interaction} {C : ℕ → Type}
    (u : ∀ n, C n → hilbertFormDomain ⟨n, L⟩ v)
    (hu : ∀ n, Summable (fun i ↦ ‖u n i‖ ^ 2))
    (hMass : HasSum (fun n ↦ scatteringTrialSectorMass (u n)) 1)
    (hNumber : Summable (fun n ↦ scatteringTrialSectorMass (u n) * (n : ℝ)))
    (n : ℕ) (g : Configuration ⟨n, L⟩ → ℝ) (hg : Measurable g)
    (hg₀ : ∀ x, 0 ≤ g x) {M : ℝ} (hgM : ∀ x, g x ≤ M)
    (hSym : ∀ (σ : Equiv.Perm (Fin n)) X, g (relabelConfiguration ⟨n, L⟩ σ X) = g X) :
    let U := exchangeFillingFockOfColumns u hu hMass hNumber
    (if h : 0 < U.numberWeight n then U.numberWeight n * ∑' i, (U.sector n h).weight i *
      ∫ X, g X * ‖(formEmbedding ⟨n, L⟩ v ((U.sector n h).state i)).val X‖ ^ 2 else 0) =
      ∑' i, ∫ X, g X * ‖(formEmbedding ⟨n, L⟩ v (u n i)).val X‖ ^ 2 := by
  intro U
  let b : Box := ⟨n, L⟩
  have : CompleteSpace (BosonicL2 b) := (isClosed_bosonicSubmodule b).isComplete.completeSpace_coe
  let m := scatteringTrialSectorMass (u n)
  let J := formEmbedding b v
  have hm : U.numberWeight n = m := rfl
  by_cases hMass₀ : 0 < m
  · rw [dite_eq_left (show 0 < U.numberWeight n from hm.symm ▸ hMass₀)]
    let S := scatteringTrialSectorSpectralTrial (u n) (hu n) hMass₀
    let a (i : S.Index) := J (S.state i)
    let z (i : C n) := J (u n i)
    change m * (∑' i, S.weight i * ∫ X, g X * ‖(a i).val X‖ ^ 2) =
      ∑' i, ∫ X, g X * ‖(z i).val X‖ ^ 2
    have hgLp : MemLp (fun x ↦ (g x : ℂ)) ∞ (volume : Measure (Configuration b)) := by
      apply memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp hg).aestronglyMeasurable M
      refine Eventually.of_forall fun x ↦ ?_
      change ‖(g x : ℂ)‖ ≤ M
      rw [Complex.norm_real, Real.norm_of_nonneg (hg₀ x)]
      exact hgM x
    let P := boundedRealMultiplication g hgLp
    let A : BosonicL2 b →L[ℂ] BosonicL2 b := (P.comp (bosonicSubmodule b).subtypeL).codRestrict
      (bosonicSubmodule b) (fun x ↦ bosonic_boundedRealMultiplication b g hgLp hSym x)
    have hEval (w : BosonicL2 b) : (⟪w, A w⟫_ℂ).re = ∫ X, g X * ‖w.val X‖ ^ 2 :=
      inner_boundedRealMultiplication_re g hgLp w.val
    have ha (i : S.Index) : ‖a i‖ = 1 := S.orthonormal_state.norm_eq_one i
    have hz : Summable (fun i ↦ ‖z i‖ ^ 2) := scatteringTrial_summable_map_normSq (u n) (hu n) J
    have haS : Summable (fun i ↦ S.weight i * ‖a i‖ ^ 2) := by simpa only [ha, one_pow, mul_one] using S.weight_sum.summable
    have hca := summable_exchangePosition_pairing a S.weight S.weight_nonneg A haS
    have hcz := summable_exchangePosition_pairing z (fun _ ↦ 1) (fun _ ↦ zero_le_one) A
      (by simpa only [one_mul] using hz)
    simp only [Complex.ofReal_one, one_mul] at hcz
    have h := exchangeFillingSectorTrial_expectation (u n) (hu n) hMass₀ A
    change (m : ℂ) * mixedLocalExpectation S.weight a A = exchangeColumnExpectation z A at h
    rw [mixedLocalExpectation_apply _ _ S.weight_nonneg S.weight_sum.summable (fun i ↦ (ha i).le),
      exchangeColumnExpectation_apply z hz] at h
    have hR := congrArg Complex.re h
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hR
    change m * Complex.reCLM (∑' i, (S.weight i : ℂ) * ⟪a i, A (a i)⟫_ℂ) =
      Complex.reCLM (∑' i, ⟪z i, A (z i)⟫_ℂ) at hR
    rw [Complex.reCLM.map_tsum hca, Complex.reCLM.map_tsum hcz] at hR
    simpa only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hEval] using hR
  · rw [dite_eq_right (show ¬ 0 < U.numberWeight n from hm.symm ▸ hMass₀)]
    have hm₀ : m = 0 := le_antisymm (le_of_not_gt hMass₀) (tsum_nonneg (fun _ ↦ sq_nonneg _))
    have hSum : HasSum (fun i ↦ ‖J (u n i)‖ ^ 2) m := (scatteringTrial_summable_map_normSq (u n) (hu n) J).hasSum
    have hZero (i : C n) : J (u n i) = 0 := by
      have hi := le_hasSum hSum i (fun j _ ↦ sq_nonneg ‖J (u n j)‖)
      rw [hm₀] at hi
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))
    have hInt (i : C n) : (∫ X, g X * ‖(J (u n i)).val X‖ ^ 2) = 0 := by
      rw [hZero]
      calc
        _ = ∫ _ : Configuration b, (0 : ℝ) := by
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Configuration b))] with X hx
          change g X * ‖((0 : ConfigurationL2 b) X)‖ ^ 2 = 0
          have hz : (0 : ConfigurationL2 b) X = 0 := hx
          rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
        _ = _ := integral_zero _ _
    change 0 = ∑' i, ∫ X, g X * ‖(J (u n i)).val X‖ ^ 2
    simp only [hInt, tsum_zero]

set_option maxHeartbeats 2100000 in
/-- When the form-domain columns are the actual spectator partial trace, the weighted
Fock position test equals the same test integrated on the joint output wave. -/
theorem exchangeFillingFockOfColumns_weightedPositionTest_eq_joint
    {L : SideLength} {v : Interaction} {C : ℕ → Type}
    (u : ∀ n, C n → hilbertFormDomain ⟨n, L⟩ v)
    (hu : ∀ n, Summable (fun i ↦ ‖u n i‖ ^ 2))
    (hMass : HasSum (fun n ↦ scatteringTrialSectorMass (u n)) 1)
    (hNumber : Summable (fun n ↦ scatteringTrialSectorMass (u n) * (n : ℝ)))
    (n : ℕ) {Y I : Type*} [MeasurableSpace Y] [Countable I] [Countable (C n)]
    {ν : Measure Y} [IsFiniteMeasure ν]
    (posBasis : HilbertBasis I ℂ (ConfigurationL2 ⟨n, L⟩))
    (spectatorBasis : HilbertBasis (C n) ℂ (Lp ℂ 2 ν))
    (F : Lp ℂ 2 ((volume : Measure (Configuration ⟨n, L⟩)).prod ν))
    (hColumn : ∀ i, (formEmbedding ⟨n, L⟩ v (u n i)).val = localExchangeOutputColumn F (spectatorBasis i))
    (g : Configuration ⟨n, L⟩ → ℝ) (hg : Measurable g)
    (hg₀ : ∀ x, 0 ≤ g x) {M : ℝ} (hgM : ∀ x, g x ≤ M)
    (hSym : ∀ (σ : Equiv.Perm (Fin n)) X, g (relabelConfiguration ⟨n, L⟩ σ X) = g X) :
    let U := exchangeFillingFockOfColumns u hu hMass hNumber
    (if h : 0 < U.numberWeight n then U.numberWeight n * ∑' i, (U.sector n h).weight i *
      ∫ X, g X * ‖(formEmbedding ⟨n, L⟩ v ((U.sector n h).state i)).val X‖ ^ 2 else 0) =
      ∫ xy, g xy.1 * ‖F xy‖ ^ 2 ∂((volume : Measure (Configuration ⟨n, L⟩)).prod ν) := by
  intro U
  let b : Box := ⟨n, L⟩
  refine (exchangeFillingFockOfColumns_weightedPositionTest u hu hMass hNumber n g hg hg₀ hgM hSym).trans ?_
  let z (i : C n) := localExchangeOutputColumn F (spectatorBasis i)
  have hgLp : MemLp (fun x ↦ (g x : ℂ)) ∞ (volume : Measure (Configuration b)) := by
    apply memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp hg).aestronglyMeasurable M
    refine Eventually.of_forall fun x ↦ ?_
    change ‖(g x : ℂ)‖ ≤ M
    rw [Complex.norm_real, Real.norm_of_nonneg (hg₀ x)]
    exact hgM x
  let P := boundedRealMultiplication g hgLp
  have hz : Summable (fun i ↦ ‖z i‖ ^ 2) := (hasSum_localExchangeOutputColumn_norm_sq posBasis spectatorBasis F).summable
  have hEval (i : C n) : (⟪z i, P (z i)⟫_ℂ).re = ∫ X, g X * ‖(z i) X‖ ^ 2 :=
    inner_boundedRealMultiplication_re g hgLp (z i)
  have hcz := summable_exchangePosition_pairing z (fun _ ↦ 1) (fun _ ↦ zero_le_one) P
    (by simpa only [one_mul] using hz)
  simp only [Complex.ofReal_one, one_mul] at hcz
  have h := localExchangeOutputMarginal_position posBasis spectatorBasis F hg hgLp hg₀ hgM
  rw [localExchangeOutputMarginal_apply posBasis] at h
  change Complex.reCLM (∑' i, ⟪z i, P (z i)⟫_ℂ) = _ at h
  rw [Complex.reCLM.map_tsum hcz] at h
  change (∑' i, ∫ X, g X * ‖(formEmbedding b v (u n i)).val X‖ ^ 2) = _
  calc
    _ = ∑' i, ∫ X, g X * ‖z i X‖ ^ 2 := by
      apply tsum_congr
      intro i
      have hi : (formEmbedding b v (u n i)).val = z i := hColumn i
      exact congrArg (fun q : ConfigurationL2 b ↦ ∫ X, g X * ‖q X‖ ^ 2) hi
    _ = _ := by simpa only [Complex.reCLM_apply, hEval] using h

end
end BoseEinstein
