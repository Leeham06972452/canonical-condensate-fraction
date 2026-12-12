import BoseEinstein.CanonicalSelectedHusimiGauge
import BoseEinstein.CanonicalSelectedHusimiSplit

/-!
# Joint Husimi measurement of physical number-diagonal Fock states
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

open private splitSelectedHusimiOutcome_rotate from BoseEinstein.CanonicalSelectedHusimiSplit

variable {L : SideLength} {v : Interaction}

/-- The simultaneous Husimi measurement of a number-diagonal physical
Fock state, mixing the canonical laws with the actual sector probabilities. -/
def FockSpectralTrial.selectedHusimiMeasure (s : FockSpectralTrial L v) (S : Finset Mode) : Measure (S → ℂ) :=
  Measure.sum (fun n : ℕ ↦ if h : 0 < s.numberWeight n then
    ENNReal.ofReal (s.numberWeight n) • (s.sector n h).selectedHusimiMeasure S else 0)

instance (s : FockSpectralTrial L v) (S : Finset Mode) : IsProbabilityMeasure (s.selectedHusimiMeasure S) where
  measure_univ := by
    rw [FockSpectralTrial.selectedHusimiMeasure, Measure.sum_apply _ MeasurableSet.univ]
    have h (n : ℕ) : (if h : 0 < s.numberWeight n then ENNReal.ofReal (s.numberWeight n) •
        (s.sector n h).selectedHusimiMeasure S else (0 : Measure (S → ℂ))) Set.univ =
        ENNReal.ofReal (s.numberWeight n) := by
      split_ifs with hn
      · rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      · rw [le_antisymm (not_lt.mp hn) (s.numberWeight_nonneg n), ENNReal.ofReal_zero]
        simp
    simp_rw [h]
    rw [← ENNReal.ofReal_tsum_of_nonneg s.numberWeight_nonneg s.numberWeight_sum.summable,
      s.numberWeight_sum.tsum_eq, ENNReal.ofReal_one]

private theorem FockSpectralTrial.selectedHusimiMeasure_map_eq_of_sector (s : FockSpectralTrial L v)
    (S : Finset Mode) {T : (S → ℂ) → (S → ℂ)} (hT : Measurable T)
    (hs : ∀ n hn, ((s.sector n hn).selectedHusimiMeasure S).map T = (s.sector n hn).selectedHusimiMeasure S) :
    (s.selectedHusimiMeasure S).map T = s.selectedHusimiMeasure S := by
  rw [FockSpectralTrial.selectedHusimiMeasure, Measure.map_sum hT.aemeasurable]
  apply congrArg Measure.sum
  funext n
  split_ifs with hn
  · rw [Measure.map_smul _ hT.aemeasurable, hs n hn]
  · exact Measure.map_zero T

/-- Translation invariance passes from the physical canonical sectors to
the actual joint number-diagonal Fock outcome law. -/
theorem FockSpectralTrial.selectedHusimiMeasure_map_rotate (s : FockSpectralTrial L v)
    (hs : ∀ n hn, (s.sector n hn).selectedHusimiWaveStationary) (S : Finset Mode) (x : Torus L) :
    (s.selectedHusimiMeasure S).map (selectedHusimiRotate L S x) = s.selectedHusimiMeasure S :=
  s.selectedHusimiMeasure_map_eq_of_sector S
    (Measurable.of_eval (fun _ ↦ measurable_const.mul (measurable_pi_apply _)))
    (fun n hn ↦ (s.sector n hn).selectedHusimiMeasure_map_rotate (hs n hn) S x)

/-- Global gauge invariance is automatic for the number-diagonal state. -/
theorem FockSpectralTrial.selectedHusimiMeasure_map_gauge (s : FockSpectralTrial L v)
    (S : Finset Mode) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    (s.selectedHusimiMeasure S).map (fun z : S → ℂ ↦ fun j ↦ ζ * z j) = s.selectedHusimiMeasure S :=
  s.selectedHusimiMeasure_map_eq_of_sector S
    (Measurable.of_eval (fun _ ↦ measurable_const.mul (measurable_pi_apply _)))
    (fun n hn ↦ (s.sector n hn).selectedHusimiMeasure_map_gauge S hζ)

/-- The measured Fock law in the low and upper Euclidean coordinate vectors. -/
def FockSpectralTrial.selectedHusimiSplitMeasure (s : FockSpectralTrial L v) (S T : Finset Mode) :
    Measure (EuclideanSpace ℂ S × EuclideanSpace ℂ T) :=
  (s.selectedHusimiMeasure (S ∪ T)).map (splitSelectedHusimiOutcome S T)

instance (s : FockSpectralTrial L v) (S T : Finset Mode) : IsProbabilityMeasure (s.selectedHusimiSplitMeasure S T) where
  measure_univ := by
    rw [FockSpectralTrial.selectedHusimiSplitMeasure,
      Measure.map_apply (measurable_splitSelectedHusimiOutcome S T) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

/-- The actual joint Fock law has a regular conditional upper law. -/
theorem FockSpectralTrial.selectedHusimiSplitMeasure_compProd (s : FockSpectralTrial L v)
    (S T : Finset Mode) : (s.selectedHusimiSplitMeasure S T).fst ⊗ₘ
      (s.selectedHusimiSplitMeasure S T).condKernel = s.selectedHusimiSplitMeasure S T :=
  Measure.disintegrate _ _

/-- The actual low and upper Fock outcomes satisfy the unit-torus
stationarity condition of the finite Weyl replacement. -/
theorem FockSpectralTrial.selectedHusimiSplitMeasure_stationary (s : FockSpectralTrial L v)
    (hs : ∀ n hn, (s.sector n hn).selectedHusimiWaveStationary) (S T : Finset Mode) (x : UnitAddTorus (Fin 3)) :
    (s.selectedHusimiSplitMeasure S T).map (fun z ↦
      (weylOutcomeTranslate (fun k : S ↦ k.val) x z.1, weylOutcomeTranslate (fun k : T ↦ k.val) x z.2)) =
      s.selectedHusimiSplitMeasure S T := by
  let A := (S ∪ T : Finset Mode)
  let F := splitSelectedHusimiOutcome S T
  let R := selectedHusimiRotate L A (fun j ↦ (circleToUnit L).symm (x j))
  let U := Prod.map (weylOutcomeTranslate (fun k : S ↦ k.val) x) (weylOutcomeTranslate (fun k : T ↦ k.val) x)
  have hF : Measurable F := measurable_splitSelectedHusimiOutcome S T
  have hU : Measurable U := (measurable_weylOutcomeTranslate (fun k : S ↦ k.val) x).prodMap
    (measurable_weylOutcomeTranslate (fun k : T ↦ k.val) x)
  have hR : Measurable R := Measurable.of_eval (fun _ ↦ measurable_const.mul (measurable_pi_apply _))
  have h : U ∘ F = F ∘ R := funext (fun z ↦ (splitSelectedHusimiOutcome_rotate L S T x z).symm)
  change ((s.selectedHusimiMeasure A).map F).map U = (s.selectedHusimiMeasure A).map F
  rw [Measure.map_map hU hF, h, ← Measure.map_map hF hR,
    (show (s.selectedHusimiMeasure A).map R = s.selectedHusimiMeasure A from s.selectedHusimiMeasure_map_rotate hs A _)]

end
end BoseEinstein
