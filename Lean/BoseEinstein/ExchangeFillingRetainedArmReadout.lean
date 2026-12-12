import BoseEinstein.ExchangeFillingOccupationArmSymmetry
import BoseEinstein.ExchangeFillingOutputTrialWave

/-! Trace and number-sector normalization of the actual retained occupation arm. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

variable {L M : SideLength}

local notation "SpeciesVolume" => exchangeFillingOutputSpeciesVolume L M

/-- Retained occupation-arm factorization with an explicitly supplied number
sector. This is the same physical wave after transporting along the number equality. -/
def exchangeFillingRetainedArmWave (k : Option Bool → ℕ) (n : ℕ)
    (hn : k (some true) = n) (u : ExchangeSectorL2 SpeciesVolume k) :
    Lp ℂ 2 ((volume : Measure (Configuration ⟨n, M⟩)).prod
      (exchangeSectorSpectatorMeasure SpeciesVolume k (some true))) := by
  subst n
  exact exchangeSectorArmWave SpeciesVolume k (some true) u

theorem norm_exchangeFillingRetainedArmWave (k : Option Bool → ℕ) (n : ℕ)
    (hn : k (some true) = n) (u : ExchangeSectorL2 SpeciesVolume k) :
    ‖exchangeFillingRetainedArmWave k n hn u‖ = ‖u‖ := by
  subst n
  exact (exchangeSectorArmWave SpeciesVolume k (some true)).norm_map u

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The retained-arm columns preserve exactly the actual occupation mass. -/
theorem exchangeFillingRetainedArmColumn_mass
    (k : Option Bool → ℕ) (n : ℕ) (hn : k (some true) = n)
    (u : ExchangeSectorL2 SpeciesVolume k) (v : Interaction)
    {I J : Type} [Countable I]
    (A : HilbertBasis I ℂ (ConfigurationL2 ⟨n, M⟩))
    (B : HilbertBasis J ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure SpeciesVolume k (some true))))
    (q : J → hilbertFormDomain ⟨n, M⟩ v)
    (hCol : ∀ j, (formEmbedding ⟨n, M⟩ v (q j)).val =
        localExchangeOutputColumn (exchangeFillingRetainedArmWave k n hn u) (B j)) :
    scatteringTrialSectorMass q = ‖u‖ ^ 2 := by
  unfold scatteringTrialSectorMass
  have hNorm (j : J) : ‖formEmbedding ⟨n, M⟩ v (q j)‖ = ‖(formEmbedding ⟨n, M⟩ v (q j)).val‖ := rfl
  calc
    _ = ∑' j, ‖localExchangeOutputColumn (exchangeFillingRetainedArmWave k n hn u) (B j)‖ ^ 2 := by
      apply tsum_congr
      intro j
      rw [hNorm, hCol]
    _ = ‖exchangeFillingRetainedArmWave k n hn u‖ ^ 2 :=
      (hasSum_localExchangeOutputColumn_norm_sq A B (exchangeFillingRetainedArmWave k n hn u)).tsum_eq
    _ = _ := by rw [norm_exchangeFillingRetainedArmWave]

/-- The selected occupation-arm support becomes support of the actual Cartesian
wave placed in the specified retained number sector. -/
theorem exchangeFillingRetainedArmWave_ae_support
    (k : Option Bool → ℕ) (n : ℕ) (hn : k (some true) = n)
    (u : ExchangeSectorL2 SpeciesVolume k) (P : Configuration ⟨n, M⟩ → Prop)
    (hU : ∀ᵐ z ∂exchangeSectorMeasure SpeciesVolume k, u z = 0 ∨ P (fun i ↦ z (some true) (Fin.cast hn.symm i))) :
    ∀ᵐ z ∂((volume : Measure (Configuration ⟨n, M⟩)).prod
      (exchangeSectorSpectatorMeasure SpeciesVolume k (some true))),
      exchangeFillingRetainedArmWave k n hn u z = 0 ∨ P z.1 := by
  subst n
  exact exchangeSectorArmWave_ae_support SpeciesVolume k (some true) u P hU

end
end BoseEinstein
