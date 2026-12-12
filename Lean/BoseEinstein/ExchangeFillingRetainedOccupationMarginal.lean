import BoseEinstein.ExchangeFillingRetainedArmReadout
import BoseEinstein.ExchangeFillingMixedArmColumns
import BoseEinstein.ExchangeFillingMixedOccupationMass

/-! The physical Fock marginal of the Gibbs-weighted retained occupation output. -/
namespace BoseEinstein

open MeasureTheory
open scoped ENNReal

noncomputable section

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
/-- Assemble the actual retained occupation arm into its normalized Fock
marginal. Form and energy summability specify the kinetic and bounded pair
moments; normalization and the number law follow from the physical occupation
wave, and every bounded Fock test is computed by its true spectator columns. -/
theorem exists_exchangeFillingFockOfRetainedOccupationColumns {L M : SideLength}
    {I : Type} (N : I → ℕ) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hpSum : HasSum p 1)
    (hInputNumber : Summable (fun i ↦ p i * (N i : ℝ)))
    (W : ∀ i, ExchangeOccupationHilbertSum (I := Fin (N i)) (exchangeFillingOutputSpeciesVolume L M))
    (hW : ∀ i, ‖W i‖ = 1) (v : Interaction) :
    let F (n : ℕ) := ExchangeMixedArmFiber N (some true : Option Bool) n
    let k (n : ℕ) (z : F n) := z.val.2.val
    let f (n : ℕ) (z : F n) := (W z.val.1 z.val.2).val
    let qWeight (n : ℕ) (z : F n) := p z.val.1
    let μ := exchangeFillingOutputSpeciesVolume L M
    ∀ {K : ℕ → Type} [∀ n, Countable (K n)] {J : ∀ n, F n → Type},
    ∀ (_A : ∀ n, HilbertBasis (K n) ℂ (ConfigurationL2 ⟨n, M⟩))
      (B : ∀ n (z : F n), HilbertBasis (J n z) ℂ
        (Lp ℂ 2 (exchangeSectorSpectatorMeasure μ (k n z) (some true))))
      (C : ∀ n z, J n z → hilbertFormDomain ⟨n, M⟩ v),
      (∀ n z j, (formEmbedding ⟨n, M⟩ v (C n z j)).val =
        localExchangeOutputColumn (exchangeFillingRetainedArmWave (k n z) n z.property (f n z)) (B n z j)) →
      (∀ n z, Summable (fun j ↦ ‖C n z j‖ ^ 2)) →
      (∀ n, Summable (fun z ↦ qWeight n z * ∑' j, ‖C n z j‖ ^ 2)) →
      (∀ n z, Summable (fun j ↦ quadraticEnergy ⟨n, M⟩ v (hilbertJetEquiv ⟨n, M⟩ (C n z j).val))) →
      (∀ n, Summable (fun z ↦ qWeight n z *
        ∑' j, quadraticEnergy ⟨n, M⟩ v (hilbertJetEquiv ⟨n, M⟩ (C n z j).val))) →
      ∃ U : FockSpectralTrial M v,
        (∀ n, U.numberWeight n = ∑' z : F n, qWeight n z * ‖f n z‖ ^ 2) ∧
        (∀ n, U.weightedSectorEnergy n = ∑' z : F n, qWeight n z *
          ∑' j, quadraticEnergy ⟨n, M⟩ v (hilbertJetEquiv ⟨n, M⟩ (C n z j).val)) ∧
        ∀ T : PeriodicBosonicFock M →L[ℂ] PeriodicBosonicFock M,
          U.exchangeFillingExpectation T =
            ∑' n, ∑' z : F n, (qWeight n z : ℂ) *
              exchangeColumnExpectation (formEmbedding ⟨n, M⟩ v ∘ C n z) (exchangeFillingSectorObservable M n T) := by
  intro F k f qWeight μ K _ J A B C hC hForm₁ hForm₂ hEnergy₁ hEnergy₂
  have h := exchangeFillingMixedArm_occupationMass μ N (some true) p hp hpSum W hW
  have hCol (n : ℕ) (z : F n) : scatteringTrialSectorMass (C n z) = ‖f n z‖ ^ 2 :=
    exchangeFillingRetainedArmColumn_mass (k n z) n z.property (f n z) v (A n) (B n z) (C n z) (hC n z)
  have hNorm (n : ℕ) : (∑' z, qWeight n z * scatteringTrialSectorMass (C n z)) =
      ∑' z, qWeight n z * ‖f n z‖ ^ 2 :=
    tsum_congr (fun z ↦ congrArg (qWeight n z * ·) (hCol n z))
  have hMass := h.2.1.congr_fun hNorm
  have hNum := (h.2.2 (fun n ↦ (n : ℝ)) (fun _ _ hn ↦ Nat.cast_le.mpr hn) (fun n ↦ Nat.cast_nonneg n)
    hInputNumber).congr (fun n ↦ congrArg (· * (n : ℝ)) (hNorm n).symm)
  obtain ⟨U, hU, hE, hT⟩ := exists_exchangeFillingFockOfMixedArmColumns qWeight
    (fun _ z ↦ hp z.val.1) C hForm₁ hForm₂ hMass hNum hEnergy₁ hEnergy₂
  exact ⟨U, fun n ↦ (hU n).trans (hNorm n), hE, hT⟩

end
end BoseEinstein
