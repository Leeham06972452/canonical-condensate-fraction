import BoseEinstein.CanonicalSelectedHusimiLowFactorization
import BoseEinstein.CanonicalSelectedHusimiGauge

/-!
# Probability law of the physical low Husimi field
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped BigOperators ComplexConjugate ENNReal

noncomputable section

variable {b : Box} {v : Interaction}

/-- The pushforward of the actual simultaneous canonical measurement to
the complex low field, retaining the measured upper block in the source. -/
def SectorSpectralTrial.husimiLowFieldMeasure (s : SectorSpectralTrial b v) (S T : Finset Mode) : Measure ℂ :=
  (s.selectedHusimiSplitMeasure S T).fst.map (husimiLowField b.side S)

theorem continuous_husimiLowField (L : SideLength) (S : Finset Mode) : Continuous (husimiLowField L S) :=
  continuous_const.mul (continuous_finsetSum _ (fun j _ ↦ PiLp.continuous_apply 2 (fun _ : S ↦ ℂ) j))

instance (s : SectorSpectralTrial b v) (S T : Finset Mode) : IsProbabilityMeasure (s.husimiLowFieldMeasure S T) where
  measure_univ := by rw [SectorSpectralTrial.husimiLowFieldMeasure, Measure.map_apply
    (continuous_husimiLowField b.side S).measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]

private def extendLowWeights (S T : Finset Mode) (v : ℂ) (j : (S ∪ T : Finset Mode)) : ℂ :=
  if j.val ∈ S then v else 0

private theorem lowField_split_eq_sum (L : SideLength) (S T : Finset Mode) (z : (S ∪ T : Finset Mode) → ℂ) :
    husimiLowField L S (splitSelectedHusimiOutcome S T z).1 =
      ∑ j : (S ∪ T : Finset Mode), extendLowWeights S T ((Real.sqrt (L.val ^ 3))⁻¹ : ℝ) j * z j := by
  classical
  let A : Finset Mode := S ∪ T
  let inc : S ↪ A := ⟨fun j ↦ ⟨j.val, Finset.mem_union_left T j.property⟩,
    fun j k h ↦ Subtype.ext (congrArg (fun j : A ↦ j.val) h)⟩
  let D : Finset A := Finset.univ.map inc
  have hD (j : A) : j ∈ D ↔ j.val ∈ S := by
    simp only [D, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      exact k.property
    · intro hj
      exact ⟨⟨j.val, hj⟩, Subtype.ext rfl⟩
  rw [← Finset.sum_subset (Finset.subset_univ D)
    (fun j _ hj ↦ by simp [extendLowWeights, (hD j).not.mp hj]), Finset.sum_map]
  unfold husimiLowField
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hj : (inc j).val ∈ S := j.property
  simp only [extendLowWeights, ite_eq_left hj]
  rfl

private theorem SectorSpectralTrial.husimiLowFieldMeasure_eq_map (s : SectorSpectralTrial b v) (S T : Finset Mode) :
    s.husimiLowFieldMeasure S T = (s.selectedHusimiMeasure (S ∪ T)).map
      (fun z ↦ ∑ j : (S ∪ T : Finset Mode), extendLowWeights S T ((Real.sqrt (b.side.val ^ 3))⁻¹ : ℝ) j * z j) := by
  unfold SectorSpectralTrial.husimiLowFieldMeasure Measure.fst SectorSpectralTrial.selectedHusimiSplitMeasure
  rw [Measure.map_map measurable_fst (measurable_splitSelectedHusimiOutcome S T),
    Measure.map_map (continuous_husimiLowField b.side S).measurable
      (measurable_fst.comp (measurable_splitSelectedHusimiOutcome S T))]
  congr 1
  exact funext (lowField_split_eq_sum b.side S T)

/-- The law of the rescaled physical low block is circular because the
actual canonical state belongs to a fixed particle sector. -/
theorem SectorSpectralTrial.husimiLowFieldMeasure_map_rotate (s : SectorSpectralTrial b v) (S T : Finset Mode)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) : (s.husimiLowFieldMeasure S T).map (ζ * ·) = s.husimiLowFieldMeasure S T := by
  rw [s.husimiLowFieldMeasure_eq_map]
  exact s.selectedHusimiMeasure_map_sum_circular (S ∪ T) _ hζ

/-- The low marginal factor in the physical factorization is the
characteristic of its full complex field law. -/
theorem SectorSpectralTrial.integral_husimiLowFieldMeasure_characteristic (s : SectorSpectralTrial b v)
    (S T : Finset Mode) (a : ℂ) :
    (∫ z, Complex.exp (Complex.I * (2 * (conj z * a).im : ℝ)) ∂s.husimiLowFieldMeasure S T) =
      ∫ z, husimiLowFieldCharacteristic b.side S a z ∂(s.selectedHusimiSplitMeasure S T).fst := by
  rw [SectorSpectralTrial.husimiLowFieldMeasure, integral_map (continuous_husimiLowField b.side S).measurable.aemeasurable]
  · rfl
  · have h : Continuous (fun z : ℂ ↦ Complex.exp (Complex.I * (2 * (conj z * a).im : ℝ))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul (Complex.continuous_im.comp (Complex.continuous_conj.mul continuous_const)))))
    exact h.measurable.aestronglyMeasurable

end
end BoseEinstein

