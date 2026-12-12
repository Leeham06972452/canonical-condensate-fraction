import BoseEinstein.ExchangeFillingNativeManyChartOccupations
import BoseEinstein.ExchangeFillingNativeManyChartLowerMeasurable

/-! The actual simultaneous lower exchange in native bose occupation coordinates. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) {m : ℕ}

local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "Idx" => Fin (m + 1)
local notation "ν" => Measure.pi (fun _ : Idx ↦ inputVolume C L M)
local notation "SpeciesVolume" => outputSpeciesVolume L M (C := C)

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- Lower input physical coordinates never enter discarded species. -/
theorem lowerScreenAngle_physical_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (H K r : ℝ)
    (x : ι → InputPoint) (a : ι) (t : Torus L) (h : x a = Sum.inl t) : F.lowerScreenAngle H K r a x = 0 := by
  rw [lowerScreenAngle, h]

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- The simultaneous lower angle tests depend on physical labels only through their positions. -/
theorem lowerScreenAngle_relabel {ι : Type*} [Fintype ι] [DecidableEq ι] (H K r : ℝ)
    (σ : Equiv.Perm ι) (x : ι → InputPoint) (a : ι) : F.lowerScreenAngle H K r a (x ∘ σ) =
      F.lowerScreenAngle H K r (σ a) x := by
  simp only [lowerScreenAngle, Function.comp_apply]
  split
  · rfl
  · unfold exchangeScreenAngle
    congr 2
    exact Fintype.prod_equiv σ _ _ (fun i ↦ by simp [σ.apply_eq_iff_eq])

/-- Occupations of the true simultaneous exchange with the canonical lower screen. -/
def lowerOccupations (H K r : ℝ) (u : Lp ℂ 2 ν) (U : (Idx → InputPoint) → ℂ) (hU : Measurable U)
    (hRep : u =ᵐ[ν] U) (hSym : ∀ (σ : Equiv.Perm Idx) x, U (x ∘ σ) = U x) :
    ExchangeOccupationHilbertSum (I := Idx) SpeciesVolume :=
  F.jointOccupations (F.lowerScreenAngle H K r) (F.measurable_lowerScreenAngle H K r)
    (F.lowerScreenAngle_physical_zero H K r) (F.lowerScreenAngle_relabel H K r) u U hU hRep hSym

theorem norm_lowerOccupations (H K r : ℝ) (u : Lp ℂ 2 ν) (U : (Idx → InputPoint) → ℂ) (hU : Measurable U)
    (hRep : u =ᵐ[ν] U) (hSym : ∀ (σ : Equiv.Perm Idx) x, U (x ∘ σ) = U x) :
    ‖F.lowerOccupations H K r u U hU hRep hSym‖ = ‖u‖ :=
  F.norm_jointOccupations (F.lowerScreenAngle H K r) (F.measurable_lowerScreenAngle H K r)
    (F.lowerScreenAngle_physical_zero H K r) (F.lowerScreenAngle_relabel H K r) u U hU hRep hSym

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- The canonical lower family on genuinely disjoint physical cells. -/
def canonicalLowerChartFamily (H K : ℝ) (hK : 0 < K) (hL : H ≤ L.val) (hM : H ≤ M.val)
    (physicalOrigin : C → Torus L) (auxiliaryOrigin : C → Torus M)
    (hDisjoint : Pairwise (fun c e ↦ Disjoint (localExchangeCell L (physicalOrigin c) H)
      (localExchangeCell L (physicalOrigin e) H))) : ExchangeFillingNativeChartFamily C L M where
  H := fun _ ↦ H
  margin := fun _ ↦ K
  physicalOrigin := physicalOrigin
  auxiliaryOrigin := auxiliaryOrigin
  angle := fun _ ↦ canonicalExchangeRotationAngle H K (3 * K)
  physicalFits := fun _ ↦ hL
  auxiliaryFits := fun _ ↦ hM
  margin_pos := fun _ ↦ hK
  smooth_angle := fun _ ↦ contDiff_canonicalExchangeRotationAngle H K (3 * K)
  support_angle := fun _ ↦ support_canonicalExchangeRotationAngle_subset (by linarith : K < 3 * K)
  physicalDisjoint := hDisjoint

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem canonicalLowerChartFamily_isCanonical (H K : ℝ) (hK : 0 < K) (hL : H ≤ L.val) (hM : H ≤ M.val)
    (physicalOrigin : C → Torus L) (auxiliaryOrigin : C → Torus M)
    (hDisjoint : Pairwise (fun c e ↦ Disjoint (localExchangeCell L (physicalOrigin c) H)
      (localExchangeCell L (physicalOrigin e) H))) :
    (canonicalLowerChartFamily H K hK hL hM physicalOrigin auxiliaryOrigin hDisjoint).IsCanonicalLower H K :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
