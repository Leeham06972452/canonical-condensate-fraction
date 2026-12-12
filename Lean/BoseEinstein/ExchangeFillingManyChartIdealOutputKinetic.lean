import BoseEinstein.ExchangeFillingManyChartIdealInputKinetic
import BoseEinstein.ExchangeFillingManyChartIdealNumberMoment
import BoseEinstein.ExchangeFillingManyChartAuxiliaryWeightedKinetic

/-! Finite true kinetic moments of the actual simultaneous canonical-ideal exchange. -/
namespace BoseEinstein

open MeasureTheory Set ExchangeFillingNativeChartFamily
open scoped Classical ENNReal BigOperators

noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {b : Box} {M : SideLength} {v : Interaction}

local notation "S" => Option (C × Bool)
local instance manyChartIdealOutputKineticOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations S n) :=
  Fintype.ofFinite _

set_option maxHeartbeats 2100000 in
/-- Any polynomial bound on the excess of the pure actual output kinetic
over the original pure input kinetic yields summability in the Gibbs mixture. -/
theorem summable_manyChartIdealUpperOutput_auxiliaryKinetic
    (F : ExchangeFillingNativeChartFamily C b.side M) (K r : ℝ)
    (s : SectorSpectralTrial b v) (w : BoundedRepulsion) (hb : 0 < b.particles)
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (c : C) (d : Bool) (B : ℝ) (m : ℕ) :
    let I := ManyChartIdealInputLabel s C
    let N (j : I) := manyChartIdealInputLastLabel (b := b) j.2 + 1
    let Occ (j : I) := ExchangeOccupations S (Fintype.card (Fin (N j)))
    let W := manyChartIdealUpperOutput F K r s w hb
    let P := manyChartIdealInputWeight (C := C) s M β u
    let T (z : Σ j, Occ j) := ∑' a, auxiliaryArmKineticDiagonal c d z.2.val (W z.1 z.2).val a
    let E (j : I) := ∑ t : Option C, ∑ q : Direction (inputSpeciesBox b.side M (manyChartIdealInputNumberBySpecies (b := b) j.2) t),
      ‖(manyChartIdealInputJet s M w j t).2 q‖ ^ 2
    (∀ j, ∑ z : Occ j, T ⟨j, z⟩ ≤ E j + B * (N j : ℝ) ^ m) →
    Summable (fun z : Σ j, Occ j ↦ P z.1 * T z) := by
  intro I N Occ W P T E hPure
  have hE : Summable (fun j ↦ P j * E j) := (hasSum_manyChartIdealInput_kinetic (C := C) s M w hβ hu).summable
  have hN : Summable (fun j ↦ P j * (N j : ℝ) ^ m) :=
    (summable_manyChartIdealInput_totalNumber_pow (C := C) s M hβ hu m).congr (fun j ↦ by
      rw [show N j = manyChartIdealInputTotalNumber (b := b) j.2 from manyChartIdealInputLastLabel_add_one hb j.2])
  have hM : Summable (fun j ↦ P j * (E j + B * (N j : ℝ) ^ m)) :=
    (hE.add (hN.mul_left B)).congr (fun j ↦ by ring)
  exact (summable_auxiliaryArmKineticDiagonal_weighted c d N P (manyChartIdealInputWeight_nonneg s M β u) W
    (fun j ↦ E j + B * (N j : ℝ) ^ m) hPure hM).1

end
end BoseEinstein
