import BoseEinstein.ExchangeFillingManyChartLowerBoundedOutputFamily

/-! Exact original pair and kinetic means of the independent bounded factors. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical ENNReal BigOperators
noncomputable section

open private GibbsProductIndex from BoseEinstein.ExchangeFillingManyChartGibbsSpectrum
open private fullSpectral_weightedEnergy_hasSum from BoseEinstein.ExchangeFillingManyChartLowerKineticMoments

private theorem fullSpectral_weightedPairEnergy_hasSum {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (hE : Summable s.weightedSectorEnergy) :
    HasSum (fun j : s.FullSpectralIndex ↦ s.fullSpectralWeight j *
      ∫ x, v.pairEnergy ⟨j.1.val, L⟩ x * ‖(formEmbedding ⟨j.1.val, L⟩ v
        ((s.sector j.1.val j.1.property).state j.2)).val x‖ ^ 2)
      s.pairEnergyMean := by
  let P := s.weightedSectorObservable (fun _ z ↦ z.pairEnergyMean)
  have hP : HasSum P s.pairEnergyMean := s.pairEnergyMean_hasSum hE
  have hKeep : Function.support P ⊆ Set.range (fun n : {n : ℕ // 0 < s.numberWeight n} ↦ n.val) := by
    intro n hn
    by_cases h : 0 < s.numberWeight n
    · exact ⟨⟨n, h⟩, rfl⟩
    · exact (hn (by simp [P, FockSpectralTrial.weightedSectorObservable, h])).elim
  have hOuter : HasSum (fun n : {n : ℕ // 0 < s.numberWeight n} ↦ P n.val) s.pairEnergyMean := by
    rw [← hP.tsum_eq, ← Subtype.val_injective.tsum_eq hKeep]
    exact (hP.summable.subtype (fun n ↦ 0 < s.numberWeight n)).hasSum
  refine hasSum_sigma_of_nonneg_rows (fun j ↦ mul_nonneg (s.fullSpectralWeight_nonneg j)
    (integral_nonneg (fun x ↦ mul_nonneg (v.pairEnergy_nonneg _ x) (sq_nonneg _)))) (fun n ↦ ?_) hOuter
  simpa only [P, FockSpectralTrial.weightedSectorObservable, dite_eq_left n.property, FockSpectralTrial.fullSpectralWeight,
    mul_assoc] using ((s.sector n.val n.property).pairEnergyMean_hasSum.1.mul_left (s.numberWeight n.val))

variable {C : Type} [Fintype C] {L M : SideLength}
variable (v : Option C → Interaction) (input : ∀ s, FockSpectralTrial (inputSpeciesSide L M s) (v s))
local notation "Ω" => GibbsProductIndex L M v input

/-- Pair energy evaluated on an original single spectral factor. -/
def nativeGibbsIncidentPairEnergy (s : Option C) (j : (input s).FullSpectralIndex) : ℝ :=
  let b : Box := ⟨j.1.val, inputSpeciesSide L M s⟩
  ∫ x, (v s).pairEnergy b x * ‖(formEmbedding b (v s) ((input s).sector j.1.val j.1.property |>.state j.2)).val x‖ ^ 2

set_option backward.isDefEq.respectTransparency false in
/-- The incident Gibbs product has exactly the sum of the original pair means. -/
theorem hasSum_nativeGibbsIncidentPairEnergy (hE : ∀ s, Summable (input s).weightedSectorEnergy) :
    HasSum (fun x : Ω ↦ (∏ s, (input s).fullSpectralWeight (x s)) *
      ∑ s, nativeGibbsIncidentPairEnergy v input s (x s)) (∑ s, (input s).pairEnergyMean) :=
  hasSum_exchangeFillingFiniteProductWeight_mul_sum (fun s ↦ (input s).fullSpectralWeight)
    (fun s ↦ (input s).fullSpectralWeight_nonneg) (fun s ↦ (input s).fullSpectralWeight_hasSum)
    (nativeGibbsIncidentPairEnergy v input)
    (fun s _ ↦ integral_nonneg (fun x ↦ mul_nonneg ((v s).pairEnergy_nonneg _ x) (sq_nonneg _)))
    (fun s ↦ (input s).pairEnergyMean) (fun s ↦ fullSpectral_weightedPairEnergy_hasSum (input s) (hE s))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1350000 in
/-- Precisely the original sector energies less their pair means form the
weighted input kinetic term in the simultaneous native exchange envelope. -/
theorem hasSum_nativeGibbsInputKinetic_eq_energy_sub_pair (hE : ∀ s, Summable (input s).weightedSectorEnergy) :
    HasSum (fun x : Ω ↦ (∏ s, (input s).fullSpectralWeight (x s)) *
      nativeGibbsInputKineticAtSector v input (nativeGibbsTotalIndexEquiv L M v input x).1
        (nativeGibbsTotalIndexEquiv L M v input x).2)
      ((∑ s, ∑' n, (input s).weightedSectorEnergy n) - ∑ s, (input s).pairEnergyMean) := by
  let p (x : Ω) := ∏ s, (input s).fullSpectralWeight (x s)
  let E (s : Option C) (j : (input s).FullSpectralIndex) :=
    let b : Box := ⟨j.1.val, inputSpeciesSide L M s⟩
    quadraticEnergy b (v s) (hilbertJetEquiv b (((input s).sector j.1.val j.1.property).state j.2).val)
  have hTotal := hasSum_exchangeFillingFiniteProductWeight_mul_sum (fun s ↦ (input s).fullSpectralWeight)
    (fun s ↦ (input s).fullSpectralWeight_nonneg) (fun s ↦ (input s).fullSpectralWeight_hasSum)
    E (fun _ _ ↦ quadraticEnergy_nonneg _ _ _) (fun s ↦ ∑' n, (input s).weightedSectorEnergy n)
    (fun s ↦ fullSpectral_weightedEnergy_hasSum (input s) (hE s))
  refine (hTotal.sub (hasSum_nativeGibbsIncidentPairEnergy v input hE)).congr_fun (fun x ↦ ?_)
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  apply congrArg (p x * ·)
  apply Finset.sum_congr rfl
  intro s _
  unfold E quadraticEnergy nativeGibbsIncidentPairEnergy
  simp only [formEmbedding_val, add_sub_cancel_right]
  rfl

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
