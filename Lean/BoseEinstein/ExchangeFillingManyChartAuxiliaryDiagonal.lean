import BoseEinstein.ExchangeFillingManyChartAuxiliaryFromDiagonal
import BoseEinstein.SharpScatteringCutBasis

/-! Fixed Hilbert bases and measured kinetic diagonals for actual auxiliary arms. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Filter Set
open scoped Classical ENNReal BigOperators

noncomputable section

variable {C : Type} [Fintype C] {L M : SideLength}

local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume L M (C := C)

instance manyChartOutputTorus_countablyGenerated (s : S) : MeasurableSpace.CountablyGenerated (outputTorus L M s) := by
  cases s with
  | none => exact inferInstanceAs (MeasurableSpace.CountablyGenerated (Torus L))
  | some _ => exact inferInstanceAs (MeasurableSpace.CountablyGenerated (Torus M))

private theorem manyChartCountablyGenerated_pi {I : Type} [Countable I] (X : I → Type)
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace.CountablyGenerated (X i)] :
    MeasurableSpace.CountablyGenerated (∀ i, X i) := by
  choose T hT hGen using fun i : I ↦
    (inferInstance : MeasurableSpace.CountablyGenerated (X i)).isCountablyGenerated
  let sets (i : I) := Set.preimage (Function.eval i : (∀ j, X j) → X i) '' T i
  refine ⟨⋃ i, sets i, Set.countable_iUnion (fun i ↦ (hT i).image _), ?_⟩
  rw [← MeasurableSpace.iSup_generateFrom]
  change (⨆ i, MeasurableSpace.comap (Function.eval i : (∀ j, X j) → X i) inferInstance) =
    ⨆ i, MeasurableSpace.generateFrom (sets i)
  congr 1
  funext i
  rw [hGen i, MeasurableSpace.comap_generateFrom]

instance manyChartSpectators_countablyGenerated (k : S → ℕ) (s : S) :
    MeasurableSpace.CountablyGenerated (ExchangeSectorSpectators (X := outputTorus L M) k s) := by
  let (j : {j : S // j ≠ s}) : MeasurableSpace.CountablyGenerated (Fin (k j.val) → outputTorus L M j.val) :=
    manyChartCountablyGenerated_pi (fun _ ↦ outputTorus L M j.val)
  exact manyChartCountablyGenerated_pi (fun j : {j : S // j ≠ s} ↦ Fin (k j.val) → outputTorus L M j.val)

/-- A fixed countable basis on the complete spectator configuration space. -/
def auxiliaryArmSpectatorBasis (c : C) (d : Bool) (k : S → ℕ) :
    HilbertBasis (finiteMeasureL2BasisIndex (exchangeSectorSpectatorMeasure μ k (some (c, d)))) ℂ
      (Lp ℂ 2 (exchangeSectorSpectatorMeasure μ k (some (c, d)))) :=
  finiteMeasureL2HilbertBasis _

/-- The exact canonical free kinetic measurement in the selected output arm. -/
def auxiliaryArmKineticDiagonal (c : C) (d : Bool) (k : S → ℕ) (W : ExchangeSectorL2 μ k)
    (a : Occupation (k (some (c, d)))) : ℝ :=
  occupationKineticEnergy M a *
    (localExchangeOutputMarginal (auxiliaryArmSpectatorBasis c d k)
      (auxiliaryArmWave c d k (k (some (c, d))) rfl W)
      (localExchangeRankOne ((occupationBasis ⟨k (some (c, d)), M⟩) a).val)).re

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
