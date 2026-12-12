import BoseEinstein.ExchangeFillingManyChartMixedGridCount

/-! Normalize the true mixed multichart Fock marginal using its actual partial trace columns. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private exchangeFillingMixedArmColumn exchangeFillingMixedArmColumn_norm_sq hasSum_exchangeMixedColumnRows
  from BoseEinstein.ExchangeFillingMixedArmColumns

noncomputable section

variable {C : Type} [Fintype C] {L M : SideLength}

local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume L M (C := C)

set_option maxHeartbeats 1800000 in
/-- Every selected actual multichart arm has total unit mass and inherits
the incoming total-number moment, after mixing the true spectator columns. -/
theorem auxiliaryMixedColumns_mass_number
    (c : C) (d : Bool) {I : Type} (N : I → ℕ) (p : I → ℝ)
    (hp₀ : ∀ i, 0 ≤ p i) (hp : HasSum p 1) (hN : Summable (fun i ↦ p i * (N i : ℝ)))
    (W : ∀ i, ExchangeOccupationHilbertSum (I := Fin (N i)) μ) (hW : ∀ i, ‖W i‖ = 1)
    (v : Interaction) :
    let s : S := some (c, d)
    let F (n : ℕ) := ExchangeMixedArmFiber N s n
    let w (n : ℕ) (z : F n) := p z.val.1
    ∀ {K : ℕ → Type} [∀ n, Countable (K n)] {J : ∀ n, F n → Type},
    ∀ (_A : ∀ n, HilbertBasis (K n) ℂ (ConfigurationL2 ⟨n, M⟩))
      (B : ∀ n (z : F n), HilbertBasis (J n z) ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure μ z.val.2.val s)))
      (D : ∀ n z, J n z → hilbertFormDomain ⟨n, M⟩ v),
      (∀ n z j, (formEmbedding ⟨n, M⟩ v (D n z j)).val =
        localExchangeOutputColumn (auxiliaryArmWave c d z.val.2.val n z.property (W z.val.1 z.val.2).val) (B n z j)) →
      (∀ n z, Summable (fun j ↦ ‖D n z j‖ ^ 2)) →
      (∀ n, Summable (fun z ↦ w n z * ∑' j, ‖D n z j‖ ^ 2)) →
      let g : ∀ n, (Σ z : F n, J n z) → hilbertFormDomain ⟨n, M⟩ v := exchangeFillingMixedArmColumn w D
      (∀ n, Summable (fun z ↦ ‖g n z‖ ^ 2)) ∧
        HasSum (fun n ↦ scatteringTrialSectorMass (g n)) 1 ∧
        Summable (fun n ↦ scatteringTrialSectorMass (g n) * (n : ℝ)) := by
  intro s F w K _ J A B D hD hDsum hDrows g
  have hw (n : ℕ) (z : F n) : 0 ≤ w n z := hp₀ z.val.1
  have hg (n : ℕ) : Summable (fun z ↦ ‖g n z‖ ^ 2) :=
    (hasSum_exchangeMixedColumnRows (w n) (hw n) (fun i j ↦ ‖D n i j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (hDsum n) (hDrows n)).summable.congr
        (fun z ↦ (exchangeFillingMixedArmColumn_norm_sq w hw D n z).symm)
  have hCol (n : ℕ) (z : F n) : scatteringTrialSectorMass (D n z) = ‖W z.val.1 z.val.2‖ ^ 2 :=
    auxiliaryArmColumn_mass c d z.val.2.val n z.property (W z.val.1 z.val.2).val v (A n) (B n z) (D n z) (hD n z)
  have hMix (n : ℕ) : scatteringTrialSectorMass (g n) = ∑' z : F n, w n z * ‖W z.val.1 z.val.2‖ ^ 2 := by
    have hNorm (z : Σ z : F n, J n z) : ‖formEmbedding ⟨n, M⟩ v (g n z)‖ ^ 2 =
        w n z.1 * ‖formEmbedding ⟨n, M⟩ v (D n z.1 z.2)‖ ^ 2 := by
      dsimp only [g, exchangeFillingMixedArmColumn]
      rw [map_smul, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hw n z.1)]
    have hMixWave := scatteringTrial_summable_map_normSq (g n) (hg n) (formEmbedding ⟨n, M⟩ v)
    have hWave (z : F n) := scatteringTrial_summable_map_normSq (D n z) (hDsum n z) (formEmbedding ⟨n, M⟩ v)
    unfold scatteringTrialSectorMass
    rw [tsum_congr hNorm, (hMixWave.congr hNorm).tsum_sigma' (fun z ↦ (hWave z).mul_left (w n z))]
    simp only [tsum_mul_left]
    exact tsum_congr (fun z ↦ congrArg (w n z * ·) (hCol n z))
  have h := exchangeFillingMixedArm_occupationMass μ N s p hp₀ hp W hW
  exact ⟨hg, h.2.1.congr_fun hMix, (h.2.2 (fun n ↦ (n : ℝ)) (fun _ _ h ↦ Nat.cast_le.mpr h)
    (fun n ↦ Nat.cast_nonneg n) hN).congr (fun n ↦ congrArg (· * (n : ℝ)) (hMix n).symm)⟩

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
