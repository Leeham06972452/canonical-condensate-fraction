import BoseEinstein.FiniteHusimiGeometricReference
import BoseEinstein.CanonicalSelectedHusimiSplit

/-!
# Disjoint geometric Husimi modes in split Weyl coordinates
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Splitting the ideal coherent law on disjoint sets of retained modes
gives the product of their two Euclidean outcome laws. -/
theorem geometricHusimiProduct_map_splitSelectedHusimiOutcome
    (S U : Finset Mode) (hSU : Disjoint S U) (p : Mode → unitInterval)
    (hp : ∀ k, p k ≠ 0) :
    (geometricHusimiProduct (fun j : (S ∪ U : Finset Mode) ↦ p j)).map
        (splitSelectedHusimiOutcome S U) =
      ((geometricHusimiProduct (fun j : S ↦ p j)).map (MeasurableEquiv.toLp 2 (S → ℂ))).prod
        ((geometricHusimiProduct (fun j : U ↦ p j)).map (MeasurableEquiv.toLp 2 (U → ℂ))) := by
  let ν (k : Mode) := diagonalHusimiMeasure (fun n ↦ geometricMeasure (p k) {n})
  let e := MeasurableEquiv.piFinsetUnion (fun _ : Mode ↦ ℂ) hSU
  let _ (k : Mode) : IsProbabilityMeasure (ν k) := isProbabilityMeasure_geometricHusimi (hp k)
  let _ (k : Mode) : SigmaFinite (ν k) := inferInstance
  have hPi : MeasurePreserving e.symm
      (Measure.pi (fun j : (S ∪ U : Finset Mode) ↦ ν j))
      ((Measure.pi (fun j : S ↦ ν j)).prod (Measure.pi (fun j : U ↦ ν j))) :=
    (measurePreserving_piFinsetUnion hSU ν).symm _
  let E₁ := MeasurableEquiv.toLp 2 (S → ℂ)
  let E₂ := MeasurableEquiv.toLp 2 (U → ℂ)
  change (Measure.pi (fun j : (S ∪ U : Finset Mode) ↦ ν j)).map (splitSelectedHusimiOutcome S U) =
    ((Measure.pi (fun j : S ↦ ν j)).map E₁).prod ((Measure.pi (fun j : U ↦ ν j)).map E₂)
  rw [Measure.map_prod_map _ _ E₁.measurable E₂.measurable, ← hPi.map_eq,
    Measure.map_map (E₁.measurable.prodMap E₂.measurable) e.symm.measurable]
  rfl

/-- The physical low band and upper annulus are disjoint at the same
momentum threshold. -/
theorem disjoint_weylLowModes_thermalAnnulusModes (L : SideLength) (r R : ℝ) :
    Disjoint (weylLowModes L r) (thermalAnnulusModes L r R) := by
  refine Finset.disjoint_left.mpr (fun k hlo hhi ↦ ?_)
  exact not_lt_of_ge ((mem_weylLowModes L r k).mp hlo)
    (((mem_thermalAnnulusModes L r R k).mp hhi).1)

end
end BoseEinstein
