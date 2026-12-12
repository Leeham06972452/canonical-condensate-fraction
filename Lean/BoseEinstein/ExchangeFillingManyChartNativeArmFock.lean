import BoseEinstein.ExchangeFillingManyChartMixedProbe

/-! Spectral Fock realization of an actual simultaneous native occupation arm. -/
namespace BoseEinstein

open MeasureTheory
open scoped Classical InnerProductSpace
noncomputable section

variable {S : Type} [Fintype S] (L : S → SideLength)
local notation "μ" => fun s ↦ (volume : Measure (Torus (L s)))
local notation "Rest[" s "]" => ({t : S // t ≠ s} → ℕ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Actual true-arm form columns furnish one periodic Fock marginal, with
exact number and energy weights and all intrinsic rank-one measurements. -/
theorem exists_exchangeFillingNativeArmFock {J : Type} (s : S) (v : Interaction)
    (ψ : J → ExchangeFillingOccupationAmbient μ) (p : J → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hP : Summable p) (hψ : ∀ a, ‖ψ a‖ ≤ 1)
    {K : ℕ → J → Rest[s] → Type}
    (B : ∀ n a (d : Rest[s]), HilbertBasis (K n a d) ℂ
      (Lp ℂ 2 (exchangeSectorSpectatorMeasure μ (exchangeFillingGradedArmCounts s n d) s)))
    (f : ∀ n a d, K n a d → hilbertFormDomain ⟨n, L s⟩ v)
    (hCol : ∀ n a d j, (formEmbedding ⟨n, L s⟩ v (f n a d j)).val = localExchangeOutputColumn
      (exchangeFillingSelectedArmWave L s (ψ a) (exchangeFillingGradedArmCounts s n d) n
        (exchangeFillingGradedArmCounts_self s n d)) (B n a d j))
    (hf : ∀ n a d, Summable (fun j ↦ ‖f n a d j‖ ^ 2))
    (hForms : ∀ n, Summable (fun ad : J × Rest[s] ↦ p ad.1 * ∑' j, ‖f n ad.1 ad.2 j‖ ^ 2))
    (hMass : HasSum (fun n ↦ ∑' ad : J × Rest[s], p ad.1 * scatteringTrialSectorMass (f n ad.1 ad.2)) 1)
    (hNumber : Summable (fun n ↦ (∑' ad : J × Rest[s], p ad.1 * scatteringTrialSectorMass (f n ad.1 ad.2)) * (n : ℝ)))
    (hEnergy : ∀ n a d, Summable (fun j ↦ quadraticEnergy ⟨n, L s⟩ v
      (hilbertJetEquiv ⟨n, L s⟩ (f n a d j).val)))
    (hEnergyRows : ∀ n, Summable (fun ad : J × Rest[s] ↦ p ad.1 * ∑' j, quadraticEnergy ⟨n, L s⟩ v
      (hilbertJetEquiv ⟨n, L s⟩ (f n ad.1 ad.2 j).val))) :
    ∃ out : FockSpectralTrial (L s) v,
      (∀ n, out.numberWeight n = ∑' ad : J × Rest[s], p ad.1 * scatteringTrialSectorMass (f n ad.1 ad.2)) ∧
      (∀ n, out.weightedSectorEnergy n = ∑' ad : J × Rest[s], p ad.1 * ∑' j,
        quadraticEnergy ⟨n, L s⟩ v (hilbertJetEquiv ⟨n, L s⟩ (f n ad.1 ad.2 j).val)) ∧
      ∀ n (u : ConfigurationL2 ⟨n, L s⟩),
        (out.exchangeFillingExpectation (exchangeFillingFockSectorProbe n u)).re =
          ∑' a, p a * ∑' d, exchangeFillingGradedArmProbe μ s (ψ a) n u d := by
  obtain ⟨out, hOutN, hOutE, hOutState⟩ := exists_exchangeFillingFockOfMixedArmColumns
    (fun _ (ad : J × Rest[s]) ↦ p ad.1) (fun _ ad ↦ hp ad.1)
    (fun n ad ↦ f n ad.1 ad.2) (fun n ad ↦ hf n ad.1 ad.2) hForms hMass hNumber
    (fun n ad ↦ hEnergy n ad.1 ad.2) hEnergyRows
  let z n a d := formEmbedding ⟨n, L s⟩ v ∘ f n a d
  have hZ (n : ℕ) (a : J) (d : Rest[s]) : Summable (fun j ↦ ‖z n a d j‖ ^ 2) :=
    scatteringTrial_summable_map_normSq (f n a d) (hf n a d) _
  refine ⟨out, hOutN, hOutE, ?_⟩
  exact exchangeFillingExpectation_eq_mixedArmProbe L ψ p hp hP hψ B z hZ hCol out hOutState

end
end BoseEinstein
