import BoseEinstein.ExchangeFillingAuxiliaryRealizationWave
import BoseEinstein.ColdNativeBoundedCutState

/-! Number-sector aggregation of spectator columns over the Gibbs and occupation labels. -/
namespace BoseEinstein

open MeasureTheory
open scoped InnerProductSpace BigOperators

open private quadraticEnergy_smul_complex from BoseEinstein.ColdNativeBoundedCutState

noncomputable section

private theorem hasSum_exchangeMixedColumnRows {I : Type*} {J : I → Type*}
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (f : ∀ i, J i → ℝ)
    (hf₀ : ∀ i j, 0 ≤ f i j) (hf : ∀ i, Summable (f i))
    (hRows : Summable (fun i ↦ w i * ∑' j, f i j)) :
    HasSum (fun j : Σ i, J i ↦ w j.1 * f j.1 j.2) (∑' i, w i * ∑' j, f i j) := by
  let g (j : Σ i, J i) := w j.1 * f j.1 j.2
  have hRow (i : I) : HasSum (fun j ↦ g ⟨i, j⟩) (w i * ∑' j, f i j) :=
    (hf i).hasSum.mul_left (w i)
  have hS : Summable g := (summable_sigma_of_nonneg (fun j ↦ mul_nonneg (hw j.1) (hf₀ j.1 j.2))).2
    ⟨fun i ↦ (hRow i).summable, hRows.congr fun i ↦ (hRow i).tsum_eq.symm⟩
  exact hRows.hasSum.sigma_of_hasSum hRow hS

private def exchangeFillingMixedArmColumn {L : SideLength} {v : Interaction} {I : ℕ → Type}
    {J : ∀ n, I n → Type}
    (w : ∀ n, I n → ℝ) (f : ∀ n i, J n i → hilbertFormDomain ⟨n, L⟩ v)
    (n : ℕ) (z : Σ i, J n i) : hilbertFormDomain ⟨n, L⟩ v :=
  (Real.sqrt (w n z.1) : ℂ) • f n z.1 z.2

private theorem exchangeFillingMixedArmColumn_norm_sq {L : SideLength} {v : Interaction} {I : ℕ → Type}
    {J : ∀ n, I n → Type} (w : ∀ n, I n → ℝ) (hw : ∀ n i, 0 ≤ w n i)
    (f : ∀ n i, J n i → hilbertFormDomain ⟨n, L⟩ v) (n : ℕ) (z : Σ i, J n i) :
    ‖exchangeFillingMixedArmColumn w f n z‖ ^ 2 = w n z.1 * ‖f n z.1 z.2‖ ^ 2 := by
  rw [exchangeFillingMixedArmColumn, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (hw n z.1)]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2100000 in
/-- A countable mixture of the actual spectator columns becomes a single
number-diagonal Fock trial. Its number law, energies and every bounded
Fock test agree with the original weighted occupation-arm branches. -/
theorem exists_exchangeFillingFockOfMixedArmColumns {L : SideLength} {v : Interaction}
    {I : ℕ → Type} {J : ∀ n, I n → Type}
    (w : ∀ n, I n → ℝ) (hw : ∀ n i, 0 ≤ w n i)
    (f : ∀ n i, J n i → hilbertFormDomain ⟨n, L⟩ v)
    (hf : ∀ n i, Summable (fun j ↦ ‖f n i j‖ ^ 2))
    (hForms : ∀ n, Summable (fun i ↦ w n i * ∑' j, ‖f n i j‖ ^ 2))
    (hMass : HasSum (fun n ↦ ∑' i, w n i * scatteringTrialSectorMass (f n i)) 1)
    (hNumber : Summable (fun n ↦ (∑' i, w n i * scatteringTrialSectorMass (f n i)) * (n : ℝ)))
    (hEnergy : ∀ n i, Summable (fun j ↦ quadraticEnergy ⟨n, L⟩ v (hilbertJetEquiv ⟨n, L⟩ (f n i j).val)))
    (hEnergyRows : ∀ n, Summable (fun i ↦ w n i *
      ∑' j, quadraticEnergy ⟨n, L⟩ v (hilbertJetEquiv ⟨n, L⟩ (f n i j).val))) :
    ∃ U : FockSpectralTrial L v,
      (∀ n, U.numberWeight n = ∑' i, w n i * scatteringTrialSectorMass (f n i)) ∧
      (∀ n, U.weightedSectorEnergy n = ∑' i, w n i *
        ∑' j, quadraticEnergy ⟨n, L⟩ v (hilbertJetEquiv ⟨n, L⟩ (f n i j).val)) ∧
      ∀ A : PeriodicBosonicFock L →L[ℂ] PeriodicBosonicFock L,
        U.exchangeFillingExpectation A =
          ∑' n, ∑' i, (w n i : ℂ) *
            exchangeColumnExpectation (formEmbedding ⟨n, L⟩ v ∘ f n i) (exchangeFillingSectorObservable L n A) := by
  let C (n : ℕ) := Σ i, J n i
  let g := exchangeFillingMixedArmColumn w f
  have hg (n : ℕ) : Summable (fun z : C n ↦ ‖g n z‖ ^ 2) :=
    (hasSum_exchangeMixedColumnRows (w n) (hw n) (fun i j ↦ ‖f n i j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (hf n) (hForms n)).summable.congr
        (fun z ↦ (exchangeFillingMixedArmColumn_norm_sq w hw f n z).symm)
  have hWave (n : ℕ) (i : I n) :
      Summable (fun j ↦ ‖formEmbedding ⟨n, L⟩ v (f n i j)‖ ^ 2) :=
    scatteringTrial_summable_map_normSq (f n i) (hf n i) _
  have hMixWave (n : ℕ) :
      Summable (fun z : C n ↦ ‖formEmbedding ⟨n, L⟩ v (g n z)‖ ^ 2) :=
    scatteringTrial_summable_map_normSq (g n) (hg n) _
  have hScalar (n : ℕ) (i : I n) : ‖(Real.sqrt (w n i) : ℂ)‖ ^ 2 = w n i := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hw n i)]
  have hW (n : ℕ) (z : C n) :
      ‖formEmbedding ⟨n, L⟩ v (g n z)‖ ^ 2 = w n z.1 * ‖formEmbedding ⟨n, L⟩ v (f n z.1 z.2)‖ ^ 2 := by
    dsimp only [g, exchangeFillingMixedArmColumn]
    rw [map_smul, norm_smul, mul_pow, hScalar]
  have hM (n : ℕ) : scatteringTrialSectorMass (g n) = ∑' i, w n i * scatteringTrialSectorMass (f n i) := by
    unfold scatteringTrialSectorMass
    refine (tsum_congr (hW n)).trans ?_
    rw [(hMixWave n).congr (hW n) |>.tsum_sigma' (fun i ↦ (hWave n i).mul_left (w n i))]
    simp only [tsum_mul_left]
  have hGmass : HasSum (fun n ↦ scatteringTrialSectorMass (g n)) 1 := hMass.congr_fun hM
  have hGnum : Summable (fun n ↦ scatteringTrialSectorMass (g n) * (n : ℝ)) :=
    hNumber.congr fun n ↦ congrArg (· * (n : ℝ)) (hM n).symm
  let U := exchangeFillingFockOfColumns g hg hGmass hGnum
  refine ⟨U, hM, ?_, ?_⟩
  · intro n
    rw [show U.weightedSectorEnergy n = _ from exchangeFillingFockOfColumns_weightedSectorEnergy g hg hGmass hGnum n]
    refine (tsum_congr (fun z : C n ↦ ?_)).trans
      (hasSum_exchangeMixedColumnRows (w n) (hw n)
        (fun i j ↦ quadraticEnergy ⟨n, L⟩ v (hilbertJetEquiv ⟨n, L⟩ (f n i j).val))
        (fun _ _ ↦ quadraticEnergy_nonneg _ _ _) (hEnergy n) (hEnergyRows n)).tsum_eq
    change quadraticEnergy ⟨n, L⟩ v (hilbertJetEquiv ⟨n, L⟩
      ((Real.sqrt (w n z.1) : ℂ) • (f n z.1 z.2).val)) = _
    rw [map_smul, quadraticEnergy_smul_complex, hScalar]
  · intro A
    rw [show U.exchangeFillingExpectation A = _ from exchangeFillingFockOfColumns_expectation g hg hGmass hGnum A]
    apply tsum_congr
    intro n
    let _ : CompleteSpace (BosonicL2 ⟨n, L⟩) := (isClosed_bosonicSubmodule ⟨n, L⟩).isComplete.completeSpace_coe
    let T := exchangeFillingSectorObservable L n A
    let Q (z : C n) := formEmbedding ⟨n, L⟩ v (g n z)
    let P (i : I n) (j : J n i) := formEmbedding ⟨n, L⟩ v (f n i j)
    have hTerm (z : C n) : ⟪Q z, T (Q z)⟫_ℂ = (w n z.1 : ℂ) * ⟪P z.1 z.2, T (P z.1 z.2)⟫_ℂ := by
      have hQP : Q z = (Real.sqrt (w n z.1) : ℂ) • P z.1 z.2 := map_smul (formEmbedding ⟨n, L⟩ v) _ _
      rw [hQP, map_smul]
      let r : ℂ := Real.sqrt (w n z.1)
      let x := P z.1 z.2
      change ⟪r • x, r • T x⟫_ℂ = (w n z.1 : ℂ) * ⟪x, T x⟫_ℂ
      calc
        _ = star r * ⟪x, r • T x⟫_ℂ := inner_smul_left (𝕜 := ℂ) x (r • T x) r
        _ = star r * (r * ⟪x, T x⟫_ℂ) := congrArg (star r * ·) (inner_smul_right (𝕜 := ℂ) x (T x) r)
        _ = _ := by
          dsimp only [r]
          rw [Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw n z.1)]
    have hBound {D : Type} (u : D → BosonicL2 ⟨n, L⟩) (hU : Summable (fun z ↦ ‖u z‖ ^ 2)) :
        Summable (fun z ↦ ⟪u z, T (u z)⟫_ℂ) := by
      apply Summable.of_norm_bounded (hU.mul_left ‖T‖)
      intro z
      calc
        _ ≤ ‖u z‖ * ‖T (u z)‖ := norm_inner_le_norm _ _
        _ ≤ ‖u z‖ * (‖T‖ * ‖u z‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
        _ = _ := by ring
    change exchangeColumnExpectation Q T = ∑' i, (w n i : ℂ) * exchangeColumnExpectation (P i) T
    rw [exchangeColumnExpectation_apply Q (hMixWave n)]
    refine (tsum_congr hTerm).trans ?_
    rw [((hBound Q (hMixWave n)).congr hTerm).tsum_sigma'
      (fun i ↦ (hBound (P i) (hWave n i)).mul_left (w n i : ℂ))]
    apply tsum_congr
    intro i
    change (∑' j : J n i, (w n i : ℂ) * ⟪P i j, T (P i j)⟫_ℂ) = _
    rw [tsum_mul_left, exchangeColumnExpectation_apply (P i) (hWave n i)]

end
end BoseEinstein
