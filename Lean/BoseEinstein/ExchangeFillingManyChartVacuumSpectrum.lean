import BoseEinstein.ExchangeFillingNativeManyChartOccupations

/-! Empty input sectors follow the exact vacuum exchange. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable (L M : SideLength)

local notation "ν" => Measure.pi (fun _ : Fin 0 ↦ inputVolume C L M)
local notation "SpeciesVolume" => outputSpeciesVolume L M (C := C)
local notation "TaggedPoint" => Σ s, outputTorus L M (C := C) s
local notation "μ" => Measure.pi (fun _ : Fin 0 ↦ exchangeSpeciesSumMeasure SpeciesVolume)

omit [DecidableEq C] [MeasurableSingletonClass C] in
private theorem measurePreserving_manyChartVacuum :
    MeasurePreserving (fun _ : Fin 0 → TaggedPoint ↦ fun a ↦ Fin.elim0 a) μ ν := by
  refine ⟨measurable_const, ?_⟩
  rw [Measure.pi_of_empty _ (fun a ↦ Fin.elim0 a), Measure.pi_of_empty _ (fun a ↦ Fin.elim0 a)]
  exact Measure.map_dirac' measurable_const _

/-- The vacuum exchange has no coordinates to move and preserves its full
complex amplitude through the same occupation reblock. -/
def manyChartVacuumOccupations (u : Lp ℂ 2 ν) :
    ExchangeOccupationHilbertSum (I := Fin 0) SpeciesVolume :=
  let V : Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_manyChartVacuum L M) u
  exchangeBosonicReblock SpeciesVolume
    ⟨exchangeFillingAssignmentIsometry SpeciesVolume V,
      exchangeFillingAssignmentIsometry_mem_bosonic SpeciesVolume V fun σ ↦ Eventually.of_forall fun x ↦
        congrArg V (Subsingleton.elim (x ∘ σ) x)⟩

set_option backward.isDefEq.respectTransparency false in
omit [MeasurableSingletonClass C] in
theorem inner_manyChartVacuumOccupations (u w : Lp ℂ 2 ν) :
    ⟪manyChartVacuumOccupations L M u, manyChartVacuumOccupations L M w⟫_ℂ = ⟪u, w⟫_ℂ := by
  simp only [manyChartVacuumOccupations, LinearIsometry.inner_map_map]
  change ⟪exchangeFillingAssignmentIsometry SpeciesVolume
      (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_manyChartVacuum L M) u),
    exchangeFillingAssignmentIsometry SpeciesVolume
      (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_manyChartVacuum L M) w)⟫_ℂ = _
  simp only [LinearIsometry.inner_map_map]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
