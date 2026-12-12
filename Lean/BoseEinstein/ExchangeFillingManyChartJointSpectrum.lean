import BoseEinstein.ExchangeFillingManyChartOccupationAmbient
import BoseEinstein.ExchangeFillingNativeManyChartOccupations

/-! Orthonormal spectral waves remain orthonormal under the actual simultaneous exchange. -/
namespace BoseEinstein

open Filter MeasureTheory
open scoped Classical InnerProductSpace
noncomputable section

namespace ExchangeFillingNativeChartFamily

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) {m : ℕ}

local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "ν" => Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)
local notation "Θ" => Fin (m + 1) → (Fin (m + 1) → InputPoint) → ℝ
local notation "SpeciesVolume" => outputSpeciesVolume L M (C := C)

set_option backward.isDefEq.respectTransparency false in
/-- The genuine native exchange and occupation reblock preserve the full
inner product for two symmetric inputs of the same total particle number. -/
theorem inner_jointOccupations (θ : Θ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a t, x a = Sum.inl t → θ a x = 0)
    (hEqv : ∀ (σ : Equiv.Perm (Fin (m + 1))) x a, θ a (x ∘ σ) = θ (σ a) x)
    (u w : Lp ℂ 2 ν) (U W : (Fin (m + 1) → InputPoint) → ℂ) (hU : Measurable U) (hW : Measurable W)
    (hRepU : u =ᵐ[ν] U) (hRepW : w =ᵐ[ν] W)
    (hSymU : ∀ (σ : Equiv.Perm (Fin (m + 1))) x, U (x ∘ σ) = U x)
    (hSymW : ∀ (σ : Equiv.Perm (Fin (m + 1))) x, W (x ∘ σ) = W x) :
    ⟪F.jointOccupations θ hθ hPhysical hEqv u U hU hRepU hSymU,
      F.jointOccupations θ hθ hPhysical hEqv w W hW hRepW hSymW⟫_ℂ = ⟪u, w⟫_ℂ := by
  simp only [jointOccupations, LinearIsometry.inner_map_map]
  change ⟪exchangeFillingAssignmentIsometry SpeciesVolume (outputTagging (F.jointIsometry θ hθ hPhysical u)),
    exchangeFillingAssignmentIsometry SpeciesVolume (outputTagging (F.jointIsometry θ hθ hPhysical w))⟫_ℂ = _
  simp only [LinearIsometry.inner_map_map]

end ExchangeFillingNativeChartFamily

variable {S : Type*} [Fintype S] {X : S → Type*} [∀ s, MeasurableSpace (X s)]
variable (μ : ∀ s, Measure (X s)) [∀ s, IsFiniteMeasure (μ s)]

/-- Embed a labelled spectral wave in the joint Fock space at its conserved
total particle number, retaining every distinct occupation coordinate. -/
def exchangeFillingOccupationSpectralWave {J : ℕ → Type*}
    (W : ∀ n, J n → ExchangeOccupationHilbertSum (I := Fin n) μ) (a : Σ n, J n) :
    ExchangeFillingOccupationAmbient μ :=
  exchangeFillingOccupationFockToAmbient μ (lp.single 2 a.1 (W a.1 a.2))

set_option backward.isDefEq.respectTransparency false in
/-- Assembling the exact exchanged waves over particle-number sectors
preserves their spectral orthonormality. -/
theorem orthonormal_exchangeFillingOccupationSpectralWave {J : ℕ → Type*}
    (W : ∀ n, J n → ExchangeOccupationHilbertSum (I := Fin n) μ)
    (hW : ∀ n, Orthonormal ℂ (W n)) : Orthonormal ℂ (exchangeFillingOccupationSpectralWave μ W) := by
  rw [orthonormal_iff_ite]
  rintro ⟨n, i⟩ ⟨m, j⟩
  simp only [exchangeFillingOccupationSpectralWave, LinearIsometry.inner_map_map, lp.inner_single_left]
  by_cases h : n = m
  · subst m
    rw [lp.single_apply_self, orthonormal_iff_ite.mp (hW n)]
    simp
  · rw [lp.single_apply_ne _ _ _ h, inner_zero_right, ite_eq_right (fun e ↦ h (congrArg Sigma.fst e))]

end
end BoseEinstein
