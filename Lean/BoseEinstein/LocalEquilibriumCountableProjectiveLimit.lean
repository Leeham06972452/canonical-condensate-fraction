import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Countable projective limits of finite-dimensional laws

Padding the finite prefixes by a fixed value gives probability laws on the
whole product. Tightness of the one-coordinate laws gives a common compact
product after distributing the error over the countably many coordinates.
Each finite marginal is eventually constant, so its value passes to a
weak cluster point of the padded measures.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

private def padFiniteCoordinates {ι X : Type*} [DecidableEq ι]
    (x₀ : X) (I : Finset ι) (x : I → X) (i : ι) : X :=
  if hi : i ∈ I then x ⟨i, hi⟩ else x₀

private theorem continuous_padFiniteCoordinates {ι X : Type*} [DecidableEq ι]
    [TopologicalSpace X] (x₀ : X) (I : Finset ι) : Continuous (padFiniteCoordinates x₀ I) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i ∈ I
  · simpa only [padFiniteCoordinates, dite_eq_left hi] using
      (continuous_apply (⟨i, hi⟩ : I) : Continuous (fun x : I → X ↦ x ⟨i, hi⟩))
  · simpa only [padFiniteCoordinates, dite_eq_right hi] using
      (continuous_const : Continuous (fun _ : I → X ↦ x₀))

private theorem continuous_restrict {ι X : Type*} [TopologicalSpace X] (I : Finset ι) :
    Continuous (I.restrict (π := fun _ ↦ X)) :=
  continuous_pi fun i ↦ continuous_apply i.val

/-- A consistent family of probability laws on the finite subsets of a
countable index set has a unique probability law on the full product. -/
theorem existsUnique_countable_isProjectiveLimit {ι X : Type*} [Countable ι]
    [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (x₀ : X) (P : ∀ I : Finset ι, Measure (I → X)) [∀ I, IsProbabilityMeasure (P I)]
    (hP : IsProjectiveMeasureFamily (α := fun _ ↦ X) P) :
    ∃! μ : ProbabilityMeasure (ι → X), IsProjectiveLimit (α := fun _ ↦ X) (μ : Measure (ι → X)) P := by
  classical
  let _ := Encodable.ofCountable ι
  let indices (n : ℕ) : Finset ι := (Finset.range n).preimage Encodable.encode Encodable.encode_injective.injOn
  let padded (n : ℕ) : ProbabilityMeasure (ι → X) :=
    ProbabilityMeasure.map (⟨P (indices n), inferInstance⟩ : ProbabilityMeasure (indices n → X))
      (padFiniteCoordinates x₀ (indices n))
  have hEventually (I : Finset ι) : ∀ᶠ n in atTop, I ⊆ indices n := by
    filter_upwards [eventually_gt_atTop (I.sup Encodable.encode)] with n hn i hi
    exact Finset.mem_preimage.mpr (Finset.mem_range.mpr ((Finset.le_sup hi).trans_lt hn))
  have hMarginal (n : ℕ) (I : Finset ι) (hI : I ⊆ indices n) :
      (padded n : Measure (ι → X)).map I.restrict = P I := by
    change ((P (indices n)).map (padFiniteCoordinates x₀ (indices n))).map I.restrict = P I
    rw [Measure.map_map (continuous_restrict I).measurable
      (continuous_padFiniteCoordinates x₀ (indices n)).measurable, hP _ _ hI]
    congr 1
    funext x i
    exact dite_eq_left (hI i.property)
  let singletonLaw (i : ι) : Measure X :=
    (P {i}).map (fun x ↦ x ⟨i, Finset.mem_singleton_self i⟩)
  have hSingleton (i : ι) : IsProbabilityMeasure (singletonLaw i) :=
    Measure.isProbabilityMeasure_map_iff (measurable_pi_apply _).aemeasurable |>.2 inferInstance
  have hCoordinate (n : ℕ) (i : ι) (hi : i ∈ indices n) :
      (padded n : Measure (ι → X)).map (fun x ↦ x i) = singletonLaw i := by
    let j : ({i} : Finset ι) := ⟨i, Finset.mem_singleton_self i⟩
    have hCompose : (fun x : ({i} : Finset ι) → X ↦ x j) ∘ ({i} : Finset ι).restrict =
        (fun x : ι → X ↦ x i) := rfl
    rw [← hCompose, ← Measure.map_map (measurable_pi_apply j) (continuous_restrict {i}).measurable,
      hMarginal n {i} (Finset.singleton_subset_iff.mpr hi)]
  have hTight : IsTightMeasureSet ((fun μ : ProbabilityMeasure (ι → X) ↦ (μ : Measure (ι → X))) ''
      range padded) := by
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε hε
    obtain ⟨δ, hδ, hBudget⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable hε.ne'
      (fun _ : ι ↦ (1 : ℝ≥0∞)) (fun _ ↦ ENNReal.one_ne_top)
    simp only [one_mul] at hBudget
    have hCompact (i : ι) : ∃ K : Set X, IsCompact K ∧ x₀ ∈ K ∧ singletonLaw i Kᶜ ≤ δ i := by
      let _ := hSingleton i
      obtain ⟨K, hK, hSmall⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        (isTightMeasureSet_singleton (μ := singletonLaw i)) (δ i) (by exact_mod_cast hδ i)
      refine ⟨insert x₀ K, hK.insert x₀, mem_insert _ _, ?_⟩
      exact (measure_mono (compl_subset_compl.mpr (subset_insert x₀ K))).trans
        (hSmall _ (mem_singleton _))
    choose K hK hBase hMass using hCompact
    refine ⟨Set.pi univ K, isCompact_univ_pi hK, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    have hComplement : (Set.pi (univ : Set ι) K)ᶜ =
        ⋃ i, (fun x : ι → X ↦ x i) ⁻¹' (K i)ᶜ := by
      ext x
      simp
    have hOutside (i : ι) : (padded n : Measure (ι → X))
        ((fun x : ι → X ↦ x i) ⁻¹' (K i)ᶜ) ≤ δ i := by
      have hMeas := (hK i).isClosed.measurableSet.compl
      by_cases hi : i ∈ indices n
      · rw [← Measure.map_apply (measurable_pi_apply i) hMeas, hCoordinate n i hi]
        exact hMass i
      · change ((P (indices n)).map (padFiniteCoordinates x₀ (indices n)))
          ((fun x : ι → X ↦ x i) ⁻¹' (K i)ᶜ) ≤ δ i
        rw [Measure.map_apply (continuous_padFiniteCoordinates x₀ (indices n)).measurable
          (hMeas.preimage (measurable_pi_apply i))]
        have hEmpty : padFiniteCoordinates x₀ (indices n) ⁻¹'
            ((fun x : ι → X ↦ x i) ⁻¹' (K i)ᶜ) = ∅ := by
          ext x
          simp [padFiniteCoordinates, hi, hBase i]
        rw [hEmpty, measure_empty]
        exact zero_le
    rw [hComplement]
    exact (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hOutside).trans hBudget.le)
  have hClosure : IsCompact (closure (range padded)) := isCompact_closure_of_isTightMeasureSet hTight
  obtain ⟨μ, _, hμ⟩ := hClosure.exists_mapClusterPt_of_frequently
    (f := padded) (l := atTop) (Frequently.of_forall fun n ↦ subset_closure (mem_range_self n))
  have hLimit : IsProjectiveLimit (α := fun _ ↦ X) (μ : Measure (ι → X)) P := by
    intro I
    let target : ProbabilityMeasure (I → X) := ⟨P I, inferInstance⟩
    let good : Set (ProbabilityMeasure (ι → X)) :=
      (fun ν : ProbabilityMeasure (ι → X) ↦ ProbabilityMeasure.map ν I.restrict) ⁻¹' {target}
    have hClosed : IsClosed good := isClosed_singleton.preimage
      (ProbabilityMeasure.continuous_map (continuous_restrict I))
    have hGood : good ∈ Filter.map padded atTop :=
      (hEventually I).mono fun n hn ↦ mem_singleton_iff.mpr (Subtype.ext (hMarginal n I hn))
    have hMem : μ ∈ good := hClosed.closure_subset (hμ.mem_closure_of_mem good hGood)
    exact congrArg Subtype.val (mem_singleton_iff.mp hMem)
  exact ⟨μ, hLimit, fun ν hν ↦ Subtype.ext (hν.unique hLimit)⟩

end
end BoseEinstein
