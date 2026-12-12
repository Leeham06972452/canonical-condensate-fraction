import BoseEinstein.ExchangeFillingNativeManyChartUpperNumberDeviation
import BoseEinstein.ExchangeFillingNativeManyChartGradientLaw

/-! Exact physical particle number of the original symmetrized native input. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) (k : Option C → ℕ) {N : ℕ}

local notation "Label" => Fin N
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "Config" => InputSpeciesConfigurations L M k
local notation "ν" => Measure.pi (fun _ : Label ↦ inputVolume C L M)
local notation "B" => inputSpeciesBox L M k

omit [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem taggedPhysicalCount_eq (E : (Σ s, Fin (k s)) ≃ Label) (z : Label → InputPoint)
    (h : z ∈ nativeAssignmentBranch (orderedInputAssignment k E)) :
    localExchangePhysicalCount (inputPhysicalTag ∘ z) = k none := by
  rw [localExchangePhysicalCount, ← Equiv.sum_comp E, Fintype.sum_sigma, Fintype.sum_option]
  have hTag (i : Σ s, Fin (k s)) : inputTag L M (z (E i)) = i.1 := by
    have hh := congrFun h (E i)
    simpa only [orderedInputAssignment, Function.comp_apply, E.symm_apply_apply] using hh
  have hIndicator (i : Σ s, Fin (k s)) :
      (if inputPhysicalTag (z (E i)) then (0 : ℕ) else 1) = if i.1 = none then 1 else 0 := by
    rcases hz : z (E i) with _ | ⟨c, y⟩
    · have hi : i.1 = none := by simpa [hz, inputTag] using (hTag i).symm
      simp [inputPhysicalTag, hi]
    · have hi : i.1 = some c := by simpa [hz, inputTag] using (hTag i).symm
      simp [inputPhysicalTag, hi]
  simp only [Function.comp_apply, hIndicator, ↓reduceIte, reduceCtorEq, Finset.sum_const_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, add_zero, Nat.cast_id]

omit [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem symmetricProductInputRepresentative_fixedPhysicalNumber (E : (Σ s, Fin (k s)) ≃ Label) (u : ∀ s, Jet (B s))
    (z : Label → InputPoint) (hz : localExchangePhysicalCount (inputPhysicalTag ∘ z) ≠ k none) :
    symmetricProductInputRepresentative L M k E u z = 0 := by
  unfold symmetricProductInputRepresentative symmetrizeInputValue
  rw [Finset.sum_eq_zero (fun p _ ↦ ?_), mul_zero]
  have hp : localExchangePhysicalCount (inputPhysicalTag ∘ (z ∘ p)) = localExchangePhysicalCount (inputPhysicalTag ∘ z) :=
    Equiv.sum_comp p (fun a ↦ if inputPhysicalTag (z a) then (0 : ℕ) else 1)
  have hOff : ¬ (z ∘ p) ∘ E ∈ inputSpeciesBranch L M k := fun h ↦ hz (hp.symm.trans
    (taggedPhysicalCount_eq k E _ ((comp_mem_inputSpeciesBranch_iff L M k E _).mp h)))
  exact indicator_of_notMem hOff _


end
end ExchangeFillingNativeChartFamily
end BoseEinstein
