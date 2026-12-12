import BoseEinstein.ExchangeFillingManyChartArmColumns

/-! Genuine kinetic diagonals of actual multichart output arms give the bounded form columns. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory
open scoped Classical ENNReal BigOperators

noncomputable section

variable {C : Type} [Fintype C] {L M : SideLength}

local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume L M (C := C)

set_option backward.isDefEq.respectTransparency false in
/-- The normalized native auxiliary arm is bosonic in every true split. -/
theorem auxiliaryArmWave_ae_relabel (c : C) (d : Bool) (k : S → ℕ)
    (W : exchangeBosonicSector μ k) (σ : Equiv.Perm (Fin (k (some (c, d))))) :
    let f := auxiliaryArmWave c d k (k (some (c, d))) rfl W.val
    ∀ᵐ x ∂((volume : Measure (Configuration ⟨k (some (c, d)), M⟩)).prod
      (exchangeSectorSpectatorMeasure μ k (some (c, d)))),
      f (relabelConfiguration ⟨k (some (c, d)), M⟩ σ x.1, x.2) = f x := by
  intro f
  have h := exchangeSectorArmWave_ae_relabel μ k (some (c, d)) W σ
  filter_upwards [h] with x hx
  have he : relabelConfiguration ⟨k (some (c, d)), M⟩ σ x.1 = x.1 ∘ σ :=
    funext (relabelConfiguration_apply ⟨k (some (c, d)), M⟩ σ x.1)
  rw [he]
  exact hx

set_option maxHeartbeats 1800000 in
/-- The true Cartesian auxiliary arm with finite kinetic diagonal realizes
each spectator coefficient as an actual bosonic bounded form-domain vector. -/
theorem exists_auxiliaryArmBoundedFormColumns (c : C) (d : Bool) (k : S → ℕ)
    (W : exchangeBosonicSector μ k) (v : BoundedRepulsion) :
    let n := k (some (c, d))
    let B : Box := ⟨n, M⟩
    let η := exchangeSectorSpectatorMeasure μ k (some (c, d))
    let f := auxiliaryArmWave c d k n rfl W.val
    ∀ {I J : Type} [Countable I] (_H : HilbertBasis I ℂ (ConfigurationL2 B))
      (G : HilbertBasis J ℂ (Lp ℂ 2 η)),
      Summable (fun a : Occupation n ↦ occupationKineticEnergy M a *
        (localExchangeOutputMarginal G f (localExchangeRankOne ((occupationBasis B) a).val)).re) →
      ∃ D : J → hilbertFormDomain B (.bounded v), Summable (fun j ↦ ‖D j‖ ^ 2) ∧
        ∀ j, (formEmbedding B (.bounded v) (D j)).val = localExchangeOutputColumn f (G j) := by
  intro n B η f I J _ H G hDiag
  have hSym (j : J) : IsBosonic B (localExchangeOutputColumn f (G j)) := by
    apply isBosonic_localExchangeOutputColumn
    intro σ
    exact auxiliaryArmWave_ae_relabel (L := L) (M := M) c d k W σ
  exact exists_exchangeFillingBoundedFormColumns (ν := η) B v H G f hSym hDiag

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
