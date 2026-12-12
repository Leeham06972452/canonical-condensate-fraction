import BoseEinstein.ExchangeFillingManyChartOccupationComparison
import BoseEinstein.ExchangeFillingMixedPlateauColumns
import BoseEinstein.ExchangeFillingMixedArmColumns

/-! The actual mixed upper auxiliary states carry zero comparison energy on the plateaus. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private exchangeFillingMixedArmColumn from BoseEinstein.ExchangeFillingMixedArmColumns

noncomputable section

variable {C : Type*} [Fintype C] {L M : SideLength}

local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume L M (C := C)

/-- The actual number-sector spectator columns inherit every retained auxiliary support condition. -/
theorem auxiliaryArmColumn_ae_support (c : C) (d : Bool) (k : S → ℕ) (n : ℕ) (hn : k (some (c, d)) = n)
    (W : ExchangeSectorL2 μ k) (B : Lp ℂ 2 (exchangeSectorSpectatorMeasure μ k (some (c, d))))
    (P : Configuration ⟨n, M⟩ → Prop)
    (hW : ∀ᵐ x ∂exchangeSectorMeasure μ k, W x = 0 ∨ P (fun i ↦ x (some (c, d)) (Fin.cast hn.symm i))) :
    ∀ᵐ x ∂(volume : Measure (Configuration ⟨n, M⟩)), localExchangeOutputColumn (auxiliaryArmWave c d k n hn W) B x = 0 ∨ P x := by
  subst n
  exact ae_localExchangeOutputColumn_support ⟨k (some (c, d)), M⟩ P _ B
    (exchangeSectorArmWave_ae_support μ k (some (c, d)) W P hW)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Mixture of any countable actual auxiliary columns with the comparison-core
support property has zero local comparison pair energy in the spectral Fock trial. -/
theorem auxiliaryMixedColumns_localGridPairEnergyMean_eq_zero
    {I : ℕ → Type} {J : ∀ n, I n → Type} (v : BoundedRepulsion) (w : ∀ n, I n → ℝ)
    (D : ∀ n i, J n i → hilbertFormDomain ⟨n, M⟩ (.bounded v))
    (hForm : ∀ n, Summable (fun z : Σ i, J n i ↦ ‖exchangeFillingMixedArmColumn w D n z‖ ^ 2))
    (hMass : HasSum (fun n ↦ scatteringTrialSectorMass (exchangeFillingMixedArmColumn w D n)) 1)
    (hNumber : Summable (fun n ↦ scatteringTrialSectorMass (exchangeFillingMixedArmColumn w D n) * (n : ℝ)))
    (base : Fin 3 → ℝ) (l : ℝ) (cells : Finset (Fin 3 → ℤ))
    (hCore : ∀ n i j, ∀ᵐ x ∂(volume : Measure (Configuration ⟨n, M⟩)),
      (formEmbedding ⟨n, M⟩ (.bounded v) (D n i j)).val x = 0 ∨
        ∀ a b : Fin n, a ≠ b → x ∈ localTorusGridPairSupport ⟨n, M⟩ base l cells a b →
          v.range < torusDistance M (x a) (x b)) :
    (exchangeFillingFockOfColumns (exchangeFillingMixedArmColumn w D) hForm hMass hNumber).localGridPairEnergyMean
      base l cells = 0 := by
  apply exchangeFillingFockOfColumns_localGridPairEnergyMean_eq_zero_of_columns
  intro n z
  let a : ℂ := Real.sqrt (w n z.1)
  let q := (formEmbedding ⟨n, M⟩ (.bounded v) (D n z.1 z.2)).val
  have hWave : (formEmbedding ⟨n, M⟩ (.bounded v) (exchangeFillingMixedArmColumn w D n z)).val = a • q := by
    change (formEmbedding ⟨n, M⟩ (.bounded v) (a • D n z.1 z.2)).val = _
    rw [map_smul]
    rfl
  rw [hWave]
  filter_upwards [hCore n z.1 z.2, Lp.coeFn_smul a q] with x hx hScale
  rcases hx with hx | hx
  · exact Or.inl (by rw [hScale, Pi.smul_apply, show q x = 0 from hx, smul_zero])
  · exact Or.inr hx

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
