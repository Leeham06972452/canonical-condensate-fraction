import BoseEinstein.ExchangeFillingManyChartMixedKineticColumns

/-! The actual mixed live or discarded auxiliary trials have finite form energy. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory
open scoped Classical ENNReal BigOperators

open private exchangeFillingMixedArmColumn from BoseEinstein.ExchangeFillingMixedArmColumns

noncomputable section

variable {C : Type} [Fintype C] {L M : SideLength}

local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume L M (C := C)

set_option maxHeartbeats 1650000 in
/-- The actual normalized form-column mixture inherits any nonnegative
monotone number moment of the incoming normalized native states. -/
theorem auxiliaryMixedColumns_numberMoment
    (c : C) (d : Bool) {I : Type} (N : I → ℕ) (p : I → ℝ)
    (hp₀ : ∀ i, 0 ≤ p i) (hp : HasSum p 1)
    (W : ∀ i, ExchangeOccupationHilbertSum (I := Fin (N i)) μ) (hW : ∀ i, ‖W i‖ = 1)
    (v : Interaction) :
    let s : S := some (c, d)
    let F (n : ℕ) := ExchangeMixedArmFiber N s n
    let w (n : ℕ) (z : F n) := p z.val.1
    ∀ {J : ∀ n, F n → Type} (D : ∀ n z, J n z → hilbertFormDomain ⟨n, M⟩ v),
      (∀ n z, scatteringTrialSectorMass (D n z) = ‖W z.val.1 z.val.2‖ ^ 2) →
      (∀ n z, Summable (fun j ↦ ‖D n z j‖ ^ 2)) →
      let g : ∀ n, (Σ z : F n, J n z) → hilbertFormDomain ⟨n, M⟩ v := exchangeFillingMixedArmColumn w D
      (∀ n, Summable (fun j ↦ ‖g n j‖ ^ 2)) →
      ∀ (G : ℕ → ℝ), Monotone G → (∀ n, 0 ≤ G n) → Summable (fun i ↦ p i * G (N i)) →
        Summable (fun n ↦ scatteringTrialSectorMass (g n) * G n) := by
  intro s F w J D hMass hD g hForm G hG hG₀ hGSum
  have hw (n : ℕ) (z : F n) : 0 ≤ w n z := hp₀ z.val.1
  have hMix (n : ℕ) : scatteringTrialSectorMass (g n) = ∑' z : F n, w n z * ‖W z.val.1 z.val.2‖ ^ 2 := by
    have hNorm (z : Σ z : F n, J n z) : ‖formEmbedding ⟨n, M⟩ v (g n z)‖ ^ 2 =
        w n z.1 * ‖formEmbedding ⟨n, M⟩ v (D n z.1 z.2)‖ ^ 2 := by
      dsimp only [g, exchangeFillingMixedArmColumn]
      rw [map_smul, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hw n z.1)]
    have hMixWave := scatteringTrial_summable_map_normSq (g n) (hForm n) (formEmbedding ⟨n, M⟩ v)
    have hWave (z : F n) := scatteringTrial_summable_map_normSq (D n z) (hD n z) (formEmbedding ⟨n, M⟩ v)
    unfold scatteringTrialSectorMass
    rw [tsum_congr hNorm, (hMixWave.congr hNorm).tsum_sigma' (fun z ↦ (hWave z).mul_left (w n z))]
    simp only [tsum_mul_left]
    exact tsum_congr (fun z ↦ congrArg (w n z * ·) (hMass n z))
  have h := exchangeFillingMixedArm_occupationMass μ N s p hp₀ hp W hW
  exact (h.2.2 G hG hG₀ hGSum).congr (fun n ↦ congrArg (· * G n) (hMix n).symm)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
