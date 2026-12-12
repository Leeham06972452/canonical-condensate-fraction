import BoseEinstein.ExchangeFillingAuxiliaryAverageWave
import BoseEinstein.LocalNumberTailFreeEnergy

/-! # Energy linearity of the periodic auxiliary mixture -/

namespace BoseEinstein

open ContinuousLinearMap InnerProductSpace MeasureTheory
open scoped BigOperators InnerProductSpace

noncomputable section

open private exchangeFillingExpectation_rankOne mul_card_exchangeFillingExpectation_re from
  BoseEinstein.ExchangeFillingAuxiliaryAverageWave
open private FockSpectralTrial.fullSpectralOverlap_hasSum from BoseEinstein.FockHusimiSpectralCost
open private mixedLocalExpectation_summable from BoseEinstein.LocalStateCompactness

variable {L : SideLength} {v : Interaction}

private theorem mixedLocalExpectation_hasSum_re {J H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ψ : J → H) (p : J → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hP : Summable p) (hψ : ∀ a, ‖ψ a‖ ≤ 1) (A : H →L[ℂ] H) :
    HasSum (fun a ↦ p a * (⟪ψ a, A (ψ a)⟫_ℂ).re) ((mixedLocalExpectation p ψ A).re) := by
  let R : LocalExpectation H →L[ℝ] ℝ := Complex.reCLM.comp ((apply ℂ ℂ A).restrictScalars ℝ)
  have h : HasSum (fun a ↦ R ((p a : ℂ) • vectorExpectation (ψ a))) (R (mixedLocalExpectation p ψ)) :=
    R.hasSum (mixedLocalExpectation_summable p ψ hp hP hψ).hasSum
  simpa only [R, comp_apply, Complex.reCLM_apply, coe_restrictScalars', apply_apply, smul_apply,
    smul_eq_mul, vectorExpectation_apply, Complex.re_ofReal_mul] using h

private theorem exchangeFillingExpectation_modeProbability (s : FockSpectralTrial L v) (k : GrandOccupation) :
    (s.exchangeFillingExpectation (rankOne ℂ (periodicOccupationBasis L k) (periodicOccupationBasis L k))).re =
      s.modeProbability k := by
  rw [exchangeFillingExpectation_rankOne, ← (FockSpectralTrial.fullSpectralOverlap_hasSum s k).tsum_eq]
  apply tsum_congr
  intro a
  simp only [HilbertBasis.repr_apply_apply, Complex.normSq_eq_norm_sq]

private def exchangeFillingPairOperator (L : SideLength) (v : Interaction) (k : ℕ) :
    PeriodicBosonicFock L →L[ℂ] PeriodicBosonicFock L :=
  (lp.singleContinuousLinearMap ℂ (fun n : ℕ ↦ BosonicL2 ⟨n, L⟩) 2 k).comp
    ((bosonicPairOperator ⟨k, L⟩ v).comp (lp.evalCLM ℂ (fun n : ℕ ↦ BosonicL2 ⟨n, L⟩) 2 k))

set_option maxHeartbeats 400000 in
private theorem fullSpectralVector_inner_exchangeFillingPairOperator (s : FockSpectralTrial L v)
    (k : ℕ) (a : s.FullSpectralIndex) :
    (⟪s.fullSpectralVector a, exchangeFillingPairOperator L v k (s.fullSpectralVector a)⟫_ℂ).re =
      if a.1.1 = k then ∫ X, v.pairEnergy ⟨a.1.1, L⟩ X *
        ‖(formEmbedding ⟨a.1.1, L⟩ v ((s.sector a.1.1 a.1.2).state a.2)).val X‖ ^ 2 else 0 := by
  obtain ⟨n, a⟩ := a
  let u := formEmbedding ⟨n.1, L⟩ v ((s.sector n.1 n.2).state a)
  change (⟪lp.single (E := fun n : ℕ ↦ BosonicL2 ⟨n, L⟩) 2 n.1 u,
    lp.single 2 k (bosonicPairOperator ⟨k, L⟩ v ((lp.single 2 n.1 u : PeriodicBosonicFock L) k))⟫_ℂ).re =
      if n.1 = k then ∫ X, v.pairEnergy ⟨n.1, L⟩ X * ‖u.val X‖ ^ 2 else 0
  rw [lp.inner_single_left]
  by_cases h : n.1 = k
  · subst k
    rw [lp.single_apply_self, lp.single_apply_self, ite_eq_left rfl]
    change (⟪u.val, pairInteractionOperator ⟨n.1, L⟩ v u.val⟫_ℂ).re = _
    exact pairInteractionOperator_inner_re ⟨n.1, L⟩ v u.val
  · rw [lp.single_apply_ne _ _ _ h, inner_zero_right, Complex.zero_re, ite_eq_right h]

set_option maxHeartbeats 600000 in
private theorem exchangeFillingExpectation_weightedPairEnergy (s : FockSpectralTrial L v) (k : ℕ) :
    (s.exchangeFillingExpectation (exchangeFillingPairOperator L v k)).re =
      s.weightedSectorObservable (fun _ t ↦ t.pairEnergyMean) k := by
  let q (a : s.FullSpectralIndex) := s.fullSpectralWeight a *
    (⟪s.fullSpectralVector a, exchangeFillingPairOperator L v k (s.fullSpectralVector a)⟫_ℂ).re
  have hQ : HasSum q ((s.exchangeFillingExpectation (exchangeFillingPairOperator L v k)).re) :=
    mixedLocalExpectation_hasSum_re _ _ s.fullSpectralWeight_nonneg s.fullSpectralWeight_hasSum.summable
      (fun a ↦ (s.orthonormal_fullSpectralVector.norm_eq_one a).le) _
  rw [← hQ.tsum_eq, hQ.summable.tsum_sigma' (fun n ↦ hQ.summable.sigma_factor n)]
  have hRow (n : {n : ℕ // 0 < s.numberWeight n}) :
      (∑' a, q ⟨n, a⟩) = if n.1 = k then s.numberWeight n * (s.sector n.1 n.2).pairEnergyMean else 0 := by
    by_cases h : n.1 = k
    · simpa only [q, fullSpectralVector_inner_exchangeFillingPairOperator, h, ite_true,
        FockSpectralTrial.fullSpectralWeight, mul_assoc] using
        (((s.sector n.1 n.2).pairEnergyMean_hasSum.1).mul_left (s.numberWeight n)).tsum_eq
    · simp only [q, fullSpectralVector_inner_exchangeFillingPairOperator, h, ite_false, mul_zero, tsum_zero]
  simp_rw [hRow]
  by_cases hk : 0 < s.numberWeight k
  · rw [tsum_eq_single (⟨k, hk⟩ : {n : ℕ // 0 < s.numberWeight n})]
    · simp only [FockSpectralTrial.weightedSectorObservable, hk, dite_true, ite_true]
    · intro n hn
      exact ite_eq_right (fun h ↦ hn (Subtype.ext h))
  · simp only [FockSpectralTrial.weightedSectorObservable, hk, dite_false,
      show ∀ n : {n : ℕ // 0 < s.numberWeight n}, n.1 ≠ k from fun n hn ↦ hk (hn ▸ n.2), ite_false, tsum_zero]

/-- Energy is affine in the finite spectral mixture. Kinetic energy is
measured in the occupation basis and pair energy in its bounded sector
operators before the summable contributions are added. -/
theorem exchangeFilling_totalEnergy_average_eq {I : Type*} (tori : Finset I)
    (averaged : FockSpectralTrial L v) (auxiliary : I → FockSpectralTrial L v)
    (hAverage : Summable averaged.weightedSectorEnergy)
    (hAuxiliary : ∀ i ∈ tori, Summable (auxiliary i).weightedSectorEnergy)
    (hState : (tori.card : ℂ) • averaged.exchangeFillingExpectation =
      ∑ i ∈ tori, (auxiliary i).exchangeFillingExpectation) :
    (tori.card : ℝ) * (∑' n, averaged.weightedSectorEnergy n) =
      ∑ i ∈ tori, ∑' n, (auxiliary i).weightedSectorEnergy n := by
  let K (s : FockSpectralTrial L v) := ∑' k : GrandOccupation, s.modeProbability k * occupationKineticEnergy L k.2
  have hKinetic : (tori.card : ℝ) * K averaged = ∑ i ∈ tori, K (auxiliary i) := by
    have hWeight (k : GrandOccupation) :
        (tori.card : ℝ) * averaged.modeProbability k = ∑ i ∈ tori, (auxiliary i).modeProbability k := by
      simpa only [exchangeFillingExpectation_modeProbability] using
        mul_card_exchangeFillingExpectation_re tori averaged auxiliary hState
          (rankOne ℂ (periodicOccupationBasis L k) (periodicOccupationBasis L k))
    simp only [K, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun i hi ↦ (auxiliary i).modeMeanKinetic_summable (hAuxiliary i hi))]
    exact tsum_congr (fun k ↦ by rw [← mul_assoc, hWeight k, Finset.sum_mul])
  have hPair : (tori.card : ℝ) * averaged.pairEnergyMean = ∑ i ∈ tori, (auxiliary i).pairEnergyMean := by
    have hWeight (k : ℕ) : (tori.card : ℝ) * averaged.weightedSectorObservable (fun _ t ↦ t.pairEnergyMean) k =
        ∑ i ∈ tori, (auxiliary i).weightedSectorObservable (fun _ t ↦ t.pairEnergyMean) k := by
      simpa only [exchangeFillingExpectation_weightedPairEnergy] using
        mul_card_exchangeFillingExpectation_re tori averaged auxiliary hState (exchangeFillingPairOperator L v k)
    simp only [FockSpectralTrial.pairEnergyMean, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun i hi ↦ ((auxiliary i).pairEnergyMean_hasSum (hAuxiliary i hi)).summable)]
    exact tsum_congr hWeight
  have hSplit (s : FockSpectralTrial L v) (hs : Summable s.weightedSectorEnergy) :
      (∑' n, s.weightedSectorEnergy n) = K s + s.pairEnergyMean := by
    have h := s.rescaledEnergyAboveKinetic_eq_pairEnergyMean hs
    change rescaledKineticCoefficient * ((∑' n, s.weightedSectorEnergy n) - K s) = _ at h
    exact sub_eq_iff_eq_add'.mp (mul_left_cancel₀ rescaledKineticCoefficient_pos.ne' h)
  rw [hSplit averaged hAverage, mul_add, hKinetic, hPair, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i hi ↦ (hSplit (auxiliary i) (hAuxiliary i hi)).symm)

/-- Finite energy of the auxiliary marginals implies finite energy of their
exact mixture, because both nonnegative energy contributions are summable. -/
theorem exchangeFilling_weightedSectorEnergy_summable_of_average {I : Type*} (tori : Finset I)
    (hTori : tori.Nonempty) (averaged : FockSpectralTrial L v) (auxiliary : I → FockSpectralTrial L v)
    (hAuxiliary : ∀ i ∈ tori, Summable (auxiliary i).weightedSectorEnergy)
    (hState : (tori.card : ℂ) • averaged.exchangeFillingExpectation =
      ∑ i ∈ tori, (auxiliary i).exchangeFillingExpectation) :
    Summable averaged.weightedSectorEnergy := by
  have hCard : 0 < (tori.card : ℝ) := Nat.cast_pos.mpr hTori.card_pos
  let f (k : GrandOccupation) := averaged.modeProbability k * occupationKineticEnergy L k.2
  have hF : Summable f := by
    have hWeight (k : GrandOccupation) :
        (tori.card : ℝ) * averaged.modeProbability k = ∑ i ∈ tori, (auxiliary i).modeProbability k := by
      simpa only [exchangeFillingExpectation_modeProbability] using
        mul_card_exchangeFillingExpectation_re tori averaged auxiliary hState
          (rankOne ℂ (periodicOccupationBasis L k) (periodicOccupationBasis L k))
    have hSum := summable_sum (s := tori) (fun i hi ↦ (auxiliary i).modeMeanKinetic_summable (hAuxiliary i hi))
    refine (hSum.mul_left (tori.card : ℝ)⁻¹).congr (fun k ↦ ?_)
    rw [← Finset.sum_mul, ← hWeight k, ← mul_assoc, inv_mul_cancel_left₀ hCard.ne']
  let U := averaged.weightedSectorObservable (fun _ t ↦ t.pairEnergyMean)
  have hU : Summable U := by
    have hWeight (k : ℕ) : (tori.card : ℝ) * U k =
        ∑ i ∈ tori, (auxiliary i).weightedSectorObservable (fun _ t ↦ t.pairEnergyMean) k := by
      simpa only [U, exchangeFillingExpectation_weightedPairEnergy] using
        mul_card_exchangeFillingExpectation_re tori averaged auxiliary hState (exchangeFillingPairOperator L v k)
    have hSum := summable_sum (s := tori) (fun i hi ↦ ((auxiliary i).pairEnergyMean_hasSum (hAuxiliary i hi)).summable)
    exact (hSum.mul_left (tori.card : ℝ)⁻¹).congr (fun k ↦ by rw [← hWeight k, inv_mul_cancel_left₀ hCard.ne'])
  have hK : Summable (fun n ↦ ∑' k : Occupation n, f ⟨n, k⟩) :=
    (hF.hasSum.sigma (fun n ↦ (hF.sigma_factor n).hasSum)).summable
  refine (hK.add hU).congr (fun n ↦ ?_)
  change (∑' k : Occupation n, f ⟨n, k⟩) + U n = _
  by_cases hn : 0 < averaged.numberWeight n
  · simp only [U, f, FockSpectralTrial.modeProbability, FockSpectralTrial.conditionalModeProbability,
      FockSpectralTrial.weightedSectorObservable, FockSpectralTrial.weightedSectorEnergy, dite_eq_left hn,
      mul_assoc, tsum_mul_left, ← mul_add, (averaged.sector n hn).modeMeanKinetic_add_pairEnergyMean_eq_energy]
  · have hz := le_antisymm (not_lt.1 hn) (averaged.numberWeight_nonneg n)
    simp [U, f, FockSpectralTrial.modeProbability, FockSpectralTrial.weightedSectorObservable,
      FockSpectralTrial.weightedSectorEnergy, hz]

/-- A number-adapted spectral representation of the exact finite mixture
supplies the free-energy inequality and the particle-count equality. -/
theorem exchangeFilling_freeEnergy_and_meanParticles_of_spectral_average {I : Type*}
    (tori : Finset I) (hTori : tori.Nonempty) (averaged : FockSpectralTrial L v)
    (auxiliary : I → FockSpectralTrial L v) {β : ℝ} (hβ : 0 < β)
    (hAuxiliary : ∀ i ∈ tori, Summable (auxiliary i).weightedSectorEnergy)
    (hState : (tori.card : ℂ) • averaged.exchangeFillingExpectation =
      ∑ i ∈ tori, (auxiliary i).exchangeFillingExpectation) :
    (tori.card : ℝ) * averaged.rescaledFreeEnergy hβ ≤ ∑ i ∈ tori, (auxiliary i).rescaledFreeEnergy hβ ∧
      (tori.card : ℝ) * averaged.meanParticles = ∑ i ∈ tori, (auxiliary i).meanParticles := by
  have hAverage := exchangeFilling_weightedSectorEnergy_summable_of_average tori hTori averaged auxiliary hAuxiliary hState
  exact exchangeFilling_freeEnergy_and_meanParticles_average tori hTori averaged auxiliary hβ hAverage hAuxiliary hState
    (exchangeFilling_totalEnergy_average_eq tori averaged auxiliary hAverage hAuxiliary hState)

end
end BoseEinstein
