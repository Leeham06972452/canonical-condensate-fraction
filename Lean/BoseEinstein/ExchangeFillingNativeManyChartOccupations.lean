import BoseEinstein.ExchangeFillingNativeManyChartSymmetry
import BoseEinstein.ExchangeCoarseUpperNativeChartFamily

/-! The actual simultaneous joint upper exchange in bosonic occupation coordinates. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
variable {m : ℕ}

local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "ν" => Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)
local notation "Θ" => Fin (m + 1) → (Fin (m + 1) → InputPoint) → ℝ
local notation "SpeciesVolume" => outputSpeciesVolume L M (C := C)
local notation "Occupations" => ExchangeOccupationHilbertSum (I := Fin (m + 1)) SpeciesVolume

/-- The actual labelled output disintegrated into its species assignments. -/
def jointLabelled (θ : Θ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a t, x a = Sum.inl t → θ a x = 0)
    (hEqv : ∀ (σ : Equiv.Perm (Fin (m + 1))) x a, θ a (x ∘ σ) = θ (σ a) x)
    (u : Lp ℂ 2 ν) (U : (Fin (m + 1) → InputPoint) → ℂ) (hU : Measurable U)
    (hRep : u =ᵐ[ν] U) (hSym : ∀ (σ : Equiv.Perm (Fin (m + 1))) x, U (x ∘ σ) = U x) :
    exchangeBosonicLabelled (I := Fin (m + 1)) SpeciesVolume :=
  let v := F.jointIsometry θ hθ hPhysical u
  let w := outputTagging v
  ⟨exchangeFillingAssignmentIsometry SpeciesVolume w,
    exchangeFillingAssignmentIsometry_mem_bosonic SpeciesVolume w
      (outputTagging_preserves_symmetry v (F.jointIsometry_preserves_symmetry θ hθ hPhysical hEqv u U hU hRep hSym))⟩

/-- Reblock the true simultaneously exchanged wave into physical, live
auxiliary, and discarded bosonic occupation sectors for every chart. -/
def jointOccupations (θ : Θ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a t, x a = Sum.inl t → θ a x = 0)
    (hEqv : ∀ (σ : Equiv.Perm (Fin (m + 1))) x a, θ a (x ∘ σ) = θ (σ a) x)
    (u : Lp ℂ 2 ν) (U : (Fin (m + 1) → InputPoint) → ℂ) (hU : Measurable U)
    (hRep : u =ᵐ[ν] U) (hSym : ∀ (σ : Equiv.Perm (Fin (m + 1))) x, U (x ∘ σ) = U x) : Occupations :=
  exchangeBosonicReblock SpeciesVolume (F.jointLabelled θ hθ hPhysical hEqv u U hU hRep hSym)

theorem norm_jointOccupations (θ : Θ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a t, x a = Sum.inl t → θ a x = 0)
    (hEqv : ∀ (σ : Equiv.Perm (Fin (m + 1))) x a, θ a (x ∘ σ) = θ (σ a) x)
    (u : Lp ℂ 2 ν) (U : (Fin (m + 1) → InputPoint) → ℂ) (hU : Measurable U)
    (hRep : u =ᵐ[ν] U) (hSym : ∀ (σ : Equiv.Perm (Fin (m + 1))) x, U (x ∘ σ) = U x) :
    ‖F.jointOccupations θ hθ hPhysical hEqv u U hU hRep hSym‖ = ‖u‖ := by
  unfold jointOccupations
  rw [(exchangeBosonicReblock SpeciesVolume).norm_map]
  change ‖exchangeFillingAssignmentIsometry SpeciesVolume (outputTagging (F.jointIsometry θ hθ hPhysical u))‖ = ‖u‖
  rw [(exchangeFillingAssignmentIsometry SpeciesVolume).norm_map, outputTagging.norm_map,
    (F.jointIsometry θ hθ hPhysical).norm_map]

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- The canonical upper screen, evaluated on the actual native independent positions. -/
theorem upperScreenAngle_physical_zero (K r : ℝ) (x : Fin (m + 1) → InputPoint)
    (a : Fin (m + 1)) (t : Torus L) (h : x a = Sum.inl t) : F.upperScreenAngle K r a x = 0 := by
  simp only [upperScreenAngle, h]

/-- Occupations of the simultaneous exchange with the exact canonical upper screen. -/
def upperOccupations (K r : ℝ)
    (u : Lp ℂ 2 ν) (U : (Fin (m + 1) → InputPoint) → ℂ) (hU : Measurable U)
    (hRep : u =ᵐ[ν] U) (hSym : ∀ (σ : Equiv.Perm (Fin (m + 1))) x, U (x ∘ σ) = U x) : Occupations :=
  F.jointOccupations (F.upperScreenAngle K r) (F.measurable_upperScreenAngle K r)
    (F.upperScreenAngle_physical_zero K r) (F.upperScreenAngle_relabel K r) u U hU hRep hSym

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
