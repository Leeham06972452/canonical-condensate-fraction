import BoseEinstein.ExchangeFillingManyChartSymmetricInputGridCount
import BoseEinstein.ExchangeFillingNativeManyChartOccupations

/-! The actual canonical upper occupations of a general bosonic product form jet. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory
open scoped Classical BigOperators

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

set_option maxHeartbeats 200000 in
/-- The canonical upper action on an actual symmetrized product of sector form jets. -/
def upperProductOccupations (K r : ℝ) {m : ℕ}
    (q : Option C → ℕ) (E : (Σ s, Fin (q s)) ≃ Fin (m + 1))
    (V : ∀ t, Jet (inputSpeciesBox L M q t)) :
    ExchangeOccupationHilbertSum (I := Fin (m + 1)) (outputSpeciesVolume L M (C := C)) := by
  let U := symmetricProductInputRepresentative L M q E V
  let ψ := (symmetricProductJetAt L M q E V).1
  have hU : Measurable U := measurable_symmetricProductInputRepresentative L M q E V
  have hRep : ψ =ᵐ[Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)] U :=
    symmetricProductInputRepresentative_ae L M q E V
  have hSym : ∀ (σ : Equiv.Perm (Fin (m + 1))) x, U (x ∘ σ) = U x :=
    symmetricProductInputRepresentative_symmetric L M q E V
  exact F.upperOccupations K r ψ U hU hRep hSym

set_option maxHeartbeats 650000 in
/-- The canonical upper action preserves the product of the physical and auxiliary masses. -/
theorem norm_upperProductOccupations (K r : ℝ) {m : ℕ}
    (q : Option C → ℕ) (E : (Σ s, Fin (q s)) ≃ Fin (m + 1)) (V : ∀ t, Jet (inputSpeciesBox L M q t))
    (hSym : ∀ t, IsBosonic (inputSpeciesBox L M q t) (V t).1) :
    ‖F.upperProductOccupations K r q E V‖ = ∏ t, ‖(V t).1‖ := by
  let ψ := (symmetricProductJetAt L M q E V).1
  let U := symmetricProductInputRepresentative L M q E V
  have hU : Measurable U := measurable_symmetricProductInputRepresentative L M q E V
  have hRep : ψ =ᵐ[Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)] U :=
    symmetricProductInputRepresentative_ae L M q E V
  have hRepSym : ∀ (σ : Equiv.Perm (Fin (m + 1))) x, U (x ∘ σ) = U x :=
    symmetricProductInputRepresentative_symmetric L M q E V
  change ‖F.upperOccupations K r ψ U hU hRep hRepSym‖ = _
  unfold upperOccupations
  calc
    _ = ‖ψ‖ := F.norm_jointOccupations (F.upperScreenAngle K r) (F.measurable_upperScreenAngle K r)
      (F.upperScreenAngle_physical_zero K r) (F.upperScreenAngle_relabel K r) ψ U hU hRep hRepSym
    _ = _ := norm_symmetricProductJetAt_wave L M q E V hSym

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
