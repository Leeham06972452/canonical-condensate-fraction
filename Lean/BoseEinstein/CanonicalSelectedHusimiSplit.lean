import BoseEinstein.CanonicalSelectedHusimiTranslation
import BoseEinstein.LocalStateWeylIdealStationarity
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# The actual low and upper Husimi outcomes in Euclidean coordinates
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

/-- The physical modes at or below the low momentum threshold. -/
def weylLowModes (L : SideLength) (r : ℝ) : Finset Mode :=
  (momentumCube L r).filter (fun k ↦ momentumNorm L k ≤ r)

@[simp] theorem mem_weylLowModes (L : SideLength) (r : ℝ) (k : Mode) :
    k ∈ weylLowModes L r ↔ momentumNorm L k ≤ r := by
  rw [weylLowModes, Finset.mem_filter]
  exact ⟨And.right, fun h ↦ ⟨mem_momentumCube_of_momentumNorm_le L k h, h⟩⟩

theorem weylLowModes_union_thermalAnnulusModes (L : SideLength) {r R : ℝ} (h : r ≤ R) :
    weylLowModes L r ∪ thermalAnnulusModes L r R = weylLowModes L R := by
  ext k
  simp only [Finset.mem_union, mem_weylLowModes, mem_thermalAnnulusModes]
  constructor
  · rintro (hk | ⟨_, hk⟩)
    · exact hk.trans h
    · exact hk
  · intro hk
    exact (le_or_gt (momentumNorm L k) r).elim Or.inl (fun hkr ↦ Or.inr ⟨hkr, hk⟩)

/-- Split the retained coherent outcomes into their two Euclidean coordinate
vectors. The canonical measurement itself is performed jointly on the union. -/
def splitSelectedHusimiOutcome (S T : Finset Mode) (z : (S ∪ T : Finset Mode) → ℂ) :
    EuclideanSpace ℂ S × EuclideanSpace ℂ T :=
  (WithLp.toLp 2 (fun k : S ↦ z ⟨k.val, Finset.mem_union_left T k.property⟩),
   WithLp.toLp 2 (fun k : T ↦ z ⟨k.val, Finset.mem_union_right S k.property⟩))

theorem measurable_splitSelectedHusimiOutcome (S T : Finset Mode) :
    Measurable (splitSelectedHusimiOutcome S T) := by
  exact ((MeasurableEquiv.toLp 2 (S → ℂ)).measurable.comp (Measurable.of_eval
    (fun _ ↦ measurable_pi_apply _))).prodMk
    ((MeasurableEquiv.toLp 2 (T → ℂ)).measurable.comp (Measurable.of_eval
      (fun _ ↦ measurable_pi_apply _)))

variable {b : Box} {v : Interaction}

/-- The joint canonical outcome law, in the coordinates used by the
conditional Gaussian replacement. -/
def SectorSpectralTrial.selectedHusimiSplitMeasure (s : SectorSpectralTrial b v) (S T : Finset Mode) :
    Measure (EuclideanSpace ℂ S × EuclideanSpace ℂ T) :=
  (s.selectedHusimiMeasure (S ∪ T)).map (splitSelectedHusimiOutcome S T)

instance (s : SectorSpectralTrial b v) (S T : Finset Mode) : IsProbabilityMeasure (s.selectedHusimiSplitMeasure S T) where
  measure_univ := by
    rw [SectorSpectralTrial.selectedHusimiSplitMeasure,
      Measure.map_apply (measurable_splitSelectedHusimiOutcome S T) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

private theorem splitSelectedHusimiOutcome_rotate (L : SideLength) (S T : Finset Mode)
    (x : UnitAddTorus (Fin 3)) (z : (S ∪ T : Finset Mode) → ℂ) :
    splitSelectedHusimiOutcome S T (selectedHusimiRotate L (S ∪ T)
      (fun j ↦ (circleToUnit L).symm (x j)) z) =
      (weylOutcomeTranslate (fun k : S ↦ k.val) x (splitSelectedHusimiOutcome S T z).1,
       weylOutcomeTranslate (fun k : T ↦ k.val) x (splitSelectedHusimiOutcome S T z).2) := by
  have h (k : Mode) : physicalMomentumCharacter L k (fun j ↦ (circleToUnit L).symm (x j)) =
      UnitAddTorus.mFourier k x := by
    rw [physicalMomentumCharacter_eq_unit]
    simp only [ContinuousAddEquiv.apply_symm_apply]
  apply Prod.ext
  · ext k
    change physicalMomentumCharacter L k (fun j ↦ (circleToUnit L).symm (x j)) * _ =
      UnitAddTorus.mFourier k.val x * _
    rw [h k]
    rfl
  · ext k
    change physicalMomentumCharacter L k (fun j ↦ (circleToUnit L).symm (x j)) * _ =
      UnitAddTorus.mFourier k.val x * _
    rw [h k]
    rfl

/-- The actual low and upper canonical outcomes are stationary under the
unit-torus Fourier rotations of the Weyl test. -/
theorem SectorSpectralTrial.selectedHusimiSplitMeasure_stationary (s : SectorSpectralTrial b v)
    (hs : s.selectedHusimiWaveStationary) (S T : Finset Mode) (x : UnitAddTorus (Fin 3)) :
    (s.selectedHusimiSplitMeasure S T).map (fun z ↦
      (weylOutcomeTranslate (fun k : S ↦ k.val) x z.1, weylOutcomeTranslate (fun k : T ↦ k.val) x z.2)) =
      s.selectedHusimiSplitMeasure S T := by
  let A := (S ∪ T : Finset Mode)
  let F := splitSelectedHusimiOutcome S T
  let R := selectedHusimiRotate b.side A (fun j ↦ (circleToUnit b.side).symm (x j))
  let U := Prod.map (weylOutcomeTranslate (fun k : S ↦ k.val) x) (weylOutcomeTranslate (fun k : T ↦ k.val) x)
  have hF : Measurable F := measurable_splitSelectedHusimiOutcome S T
  have hU : Measurable U := (measurable_weylOutcomeTranslate (fun k : S ↦ k.val) x).prodMap
    (measurable_weylOutcomeTranslate (fun k : T ↦ k.val) x)
  have hR : Measurable R := by
    apply Measurable.of_eval
    exact fun _ ↦ measurable_const.mul (measurable_pi_apply _)
  have h : U ∘ F = F ∘ R := funext (fun z ↦ (splitSelectedHusimiOutcome_rotate b.side S T x z).symm)
  change ((s.selectedHusimiMeasure A).map F).map U = (s.selectedHusimiMeasure A).map F
  rw [Measure.map_map hU hF, h, ← Measure.map_map hF hR,
    (show (s.selectedHusimiMeasure A).map R = s.selectedHusimiMeasure A from s.selectedHusimiMeasure_map_rotate hs A _)]

/-- The actual low-mode marginal and its regular conditional upper law
reconstruct the simultaneous canonical Husimi measurement. -/
theorem SectorSpectralTrial.selectedHusimiSplitMeasure_compProd (s : SectorSpectralTrial b v)
    (S T : Finset Mode) : (s.selectedHusimiSplitMeasure S T).fst ⊗ₘ
      (s.selectedHusimiSplitMeasure S T).condKernel = s.selectedHusimiSplitMeasure S T :=
  Measure.disintegrate _ _

/-- The joint stationarity required by the conditional entropy replacement,
specialized to the actual measured law and its regular conditional kernel. -/
theorem SectorSpectralTrial.selectedHusimiSplitCondKernel_stationary (s : SectorSpectralTrial b v)
    (hs : s.selectedHusimiWaveStationary) (S T : Finset Mode) (x : UnitAddTorus (Fin 3)) :
    ((s.selectedHusimiSplitMeasure S T).fst ⊗ₘ (s.selectedHusimiSplitMeasure S T).condKernel).map (fun z ↦
      (weylOutcomeTranslate (fun k : S ↦ k.val) x z.1, weylOutcomeTranslate (fun k : T ↦ k.val) x z.2)) =
      (s.selectedHusimiSplitMeasure S T).fst ⊗ₘ (s.selectedHusimiSplitMeasure S T).condKernel := by
  rw [s.selectedHusimiSplitMeasure_compProd]
  exact s.selectedHusimiSplitMeasure_stationary hs S T x

end
end BoseEinstein
