import BoseEinstein.ExchangeFillingNativeManyChartOccupations
import BoseEinstein.ExchangeFillingRetainedArmReadout

/-! Spectator partial traces of each true live or discarded many-chart auxiliary arm. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory
open scoped Classical ENNReal BigOperators

noncomputable section

variable {C : Type*} [Fintype C] {L M : SideLength}

local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume L M (C := C)

/-- The Cartesian split of the actual selected auxiliary volume and all other tori. -/
def auxiliaryArmWave
    (c : C) (b : Bool) (k : S → ℕ) (n : ℕ) (hn : k (some (c, b)) = n)
    (u : ExchangeSectorL2 μ k) : Lp ℂ 2 ((volume : Measure (Configuration ⟨n, M⟩)).prod
      (exchangeSectorSpectatorMeasure μ k (some (c, b)))) := by
  subst n
  exact exchangeSectorArmWave μ k (some (c, b)) u

theorem norm_auxiliaryArmWave (c : C) (b : Bool) (k : S → ℕ) (n : ℕ) (hn : k (some (c, b)) = n)
    (u : ExchangeSectorL2 μ k) : ‖auxiliaryArmWave c b k n hn u‖ = ‖u‖ := by
  subst n
  exact (exchangeSectorArmWave μ k (some (c, b))).norm_map u

set_option backward.isDefEq.respectTransparency false in
/-- The selected-arm columns recover exactly the true grouped occupation mass. -/
theorem auxiliaryArmColumn_mass (c : C) (b : Bool) (k : S → ℕ) (n : ℕ) (hn : k (some (c, b)) = n)
    (u : ExchangeSectorL2 μ k) (v : Interaction) {I J : Type} [Countable I]
    (A : HilbertBasis I ℂ (ConfigurationL2 ⟨n, M⟩))
    (B : HilbertBasis J ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure μ k (some (c, b)))))
    (q : J → hilbertFormDomain ⟨n, M⟩ v)
    (hCol : ∀ j, (formEmbedding ⟨n, M⟩ v (q j)).val = localExchangeOutputColumn (auxiliaryArmWave c b k n hn u) (B j)) :
    scatteringTrialSectorMass q = ‖u‖ ^ 2 := by
  unfold scatteringTrialSectorMass
  have hNorm (j : J) : ‖formEmbedding ⟨n, M⟩ v (q j)‖ = ‖(formEmbedding ⟨n, M⟩ v (q j)).val‖ := rfl
  calc
    _ = ∑' j, ‖localExchangeOutputColumn (auxiliaryArmWave c b k n hn u) (B j)‖ ^ 2 := by
      apply tsum_congr
      intro j
      rw [hNorm, hCol]
    _ = ‖auxiliaryArmWave c b k n hn u‖ ^ 2 := (hasSum_localExchangeOutputColumn_norm_sq A B _).tsum_eq
    _ = _ := by rw [norm_auxiliaryArmWave]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
