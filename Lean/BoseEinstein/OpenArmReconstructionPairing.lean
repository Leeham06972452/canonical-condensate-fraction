import BoseEinstein.OpenArmReconstruction

/-!
# Exposing the pairing of the free arms

With the pairing exposed, every free position is indexed by its incoming
arm. The original names form a separate bijection. The position law in the
incoming-arm coordinates is independent of that bijection.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

variable {M I O X : Type*}

/-- Exposing the pairing leaves a separate bijection between the original
names and the incoming arms. -/
def openArmExposePairing : ((M ≃ I) × (M ≃ O)) ≃ ((I ≃ O) × (M ≃ I)) where
  toFun ab := (ab.1.symm.trans ab.2, ab.1)
  invFun pa := (pa.2, pa.2.trans pa.1)
  left_inv ab := by ext <;> simp
  right_inv pa := by ext <;> simp

/-- Transport the free mark positions to the incoming arms' index set. -/
def openArmPairedPositions [MeasurableSpace X] (a : M ≃ I) : (M → X) ≃ᵐ (I → X) :=
  MeasurableEquiv.piCongrLeft (fun _ ↦ X) a

@[simp] theorem openArmPairedPositions_apply [MeasurableSpace X]
    (a : M ≃ I) (u : M → X) (i : I) :
    openArmPairedPositions a u i = u (a.symm i) := by
  simp [openArmPairedPositions, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

/-- The phase-zero tests on all closed free positions. The same cut
exclusion applies to every free position. -/
def openArmClosedAllowed (fixedAllowed : Set X) (separated : Set (X × X)) :
    Set (I → X) :=
  {u | (∀ i, u i ∈ fixedAllowed) ∧ ∀ i j, i ≠ j → (u i, u j) ∈ separated}

theorem measurableSet_openArmClosedAllowed [Finite I] [MeasurableSpace X]
    {fixedAllowed : Set X} {separated : Set (X × X)} (hFixed : MeasurableSet fixedAllowed)
    (hSep : MeasurableSet separated) :
    MeasurableSet (openArmClosedAllowed (I := I) fixedAllowed separated) := by
  classical
  have hSingle : MeasurableSet {u : I → X | ∀ i, u i ∈ fixedAllowed} := by
    have hSet : {u : I → X | ∀ i, u i ∈ fixedAllowed} =
        ⋂ i : I, (fun u : I → X ↦ u i) ⁻¹' fixedAllowed := by
      ext u
      simp
    rw [hSet]
    exact MeasurableSet.iInter (fun i ↦ measurable_pi_apply i hFixed)
  have hPair : MeasurableSet {u : I → X | ∀ i j, i ≠ j → (u i, u j) ∈ separated} := by
    have hSet : {u : I → X | ∀ i j, i ≠ j → (u i, u j) ∈ separated} =
        ⋂ i : I, ⋂ j : I, ⋂ _ : i ≠ j, (fun u : I → X ↦ (u i, u j)) ⁻¹' separated := by
      ext u
      simp
    rw [hSet]
    exact MeasurableSet.iInter (fun i ↦ MeasurableSet.iInter (fun j ↦
      MeasurableSet.iInter (fun _ ↦ ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hSep)))
  exact hSingle.inter hPair

theorem openArmPairedPositions_mem_closedAllowed_iff [MeasurableSpace X] (a : M ≃ I)
    (fixedAllowed : Set X) (separated : Set (X × X)) (u : M → X) :
    openArmPairedPositions a u ∈ openArmClosedAllowed fixedAllowed separated ↔
      u ∈ openArmClosedAllowed fixedAllowed separated := by
  simp only [openArmClosedAllowed, Set.mem_ofPred_eq, openArmPairedPositions_apply]
  constructor
  · intro h
    refine ⟨fun j ↦ ?_, fun j k hjk ↦ ?_⟩
    · simpa using h.1 (a j)
    · simpa using h.2 (a j) (a k) (a.injective.ne hjk)
  · intro h
    exact ⟨fun i ↦ h.1 (a.symm i), fun i j hij ↦ h.2 _ _ (a.symm.injective.ne hij)⟩

variable [Fintype M] [Fintype I]

/-- Set the paired position density to zero off the cut exclusion, and
give each incoming arm the product of its two kernels at its position. -/
def openArmPairedDensity (p : I ≃ O) (fixedAllowed : Set X) (separated : Set (X × X))
    (k : I → X → ℝ≥0∞) (l : O → X → ℝ≥0∞) (u : I → X) : ℝ≥0∞ :=
  (openArmClosedAllowed fixedAllowed separated).indicator
    (fun u ↦ ∏ i, k i (u i) * l (p i) (u i)) u

theorem measurable_openArmPairedDensity [MeasurableSpace X] (p : I ≃ O)
    {fixedAllowed : Set X} {separated : Set (X × X)} (hFixed : MeasurableSet fixedAllowed)
    (hSep : MeasurableSet separated)
    (k : I → X → ℝ≥0∞) (l : O → X → ℝ≥0∞) (hk : ∀ i, Measurable (k i))
    (hl : ∀ i, Measurable (l i)) :
    Measurable (openArmPairedDensity p fixedAllowed separated k l) :=
  (Finset.measurable_prod _ (fun i _ ↦
    ((hk i).mul (hl (p i))).comp (measurable_pi_apply i))).indicator
      (measurableSet_openArmClosedAllowed hFixed hSep)

/-- The original two-assignments density agrees with the paired-position
density after the measure-preserving change of coordinates. -/
theorem openArmPairedDensity_comp_assignments [MeasurableSpace X]
    (a : M ≃ I) (b : M ≃ O) (fixedAllowed : Set X) (separated : Set (X × X))
    (k : I → X → ℝ≥0∞) (l : O → X → ℝ≥0∞) (u : M → X) :
    openArmPairedDensity (a.symm.trans b) fixedAllowed separated k l (openArmPairedPositions a u) =
      (openArmClosedAllowed fixedAllowed separated).indicator
        (fun u ↦ (∏ j, k (a j) (u j)) * (∏ j, l (b j) (u j))) u := by
  classical
  have hMem := openArmPairedPositions_mem_closedAllowed_iff a fixedAllowed separated u
  by_cases hu : u ∈ openArmClosedAllowed fixedAllowed separated
  · rw [openArmPairedDensity, Set.indicator_of_mem (hMem.mpr hu), Set.indicator_of_mem hu,
      ← Finset.prod_mul_distrib]
    simpa using (a.prod_comp (fun i ↦ k i (u (a.symm i)) *
      l (b (a.symm i)) (u (a.symm i)))).symm
  · exact (Set.indicator_of_notMem (hMem.not.mpr hu) _).trans (Set.indicator_of_notMem hu _).symm

/-- At a fixed pairing, every choice of the original names pushes forward
to the same position law on incoming arms. -/
theorem map_openArmAssignedClosedMeasure [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (a : M ≃ I) (p : I ≃ O) {fixedAllowed : Set X} {separated : Set (X × X)}
    (hFixed : MeasurableSet fixedAllowed) (hSep : MeasurableSet separated)
    (k : I → X → ℝ≥0∞) (l : O → X → ℝ≥0∞) (hk : ∀ i, Measurable (k i)) (hl : ∀ i, Measurable (l i)) :
    ((Measure.pi (fun _ : M ↦ μ)).withDensity
      ((openArmClosedAllowed fixedAllowed separated).indicator
        (fun u ↦ (∏ j, k (a j) (u j)) * (∏ j, l ((a.trans p) j) (u j))))).map
        (openArmPairedPositions a) =
      (Measure.pi (fun _ : I ↦ μ)).withDensity (openArmPairedDensity p fixedAllowed separated k l) := by
  have ha : MeasurePreserving (openArmPairedPositions (X := X) a)
      (Measure.pi (fun _ : M ↦ μ)) (Measure.pi (fun _ : I ↦ μ)) :=
    measurePreserving_piCongrLeft (fun _ : I ↦ μ) a
  have hD := measurable_openArmPairedDensity p hFixed hSep k l hk hl
  have hPair : a.symm.trans (a.trans p) = p := by ext i; simp
  have hF : (openArmClosedAllowed fixedAllowed separated).indicator
      (fun u ↦ (∏ j, k (a j) (u j)) * (∏ j, l ((a.trans p) j) (u j))) =
      (openArmPairedDensity p fixedAllowed separated k l) ∘ openArmPairedPositions a := by
    funext u
    exact (hPair ▸ openArmPairedDensity_comp_assignments a (a.trans p) fixedAllowed separated k l u).symm
  rw [hF]
  exact map_withDensity_comp_of_preserving ha hD

end
end BoseEinstein
