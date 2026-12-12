import BoseEinstein.CanonicalTerminalLongCycleMass
import BoseEinstein.SparseFieldTiltedStationarity

/-!
# Retained phase-zero roots for a sparse probe

An old root can be discarded by an exterior test. Each surviving root
contributes the positive part of one minus its conditional replant error.
All counts and errors below are integrated against the original sample law.
-/

namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere OAI.HardSphere.Wiener

noncomputable section

variable {Ω ι J : Type*}

/-- Sum a marked-root weight over the labels which pass a sample test. -/
def sparseProbeRootSum (roots : Finset ι) (test : ι → Set Ω)
    (weight : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ roots, (test i).indicator (weight i) ω

/-- The number of tested old roots. -/
def sparseProbeRootCount (roots : Finset ι) (test : ι → Set Ω) : Ω → ℝ :=
  sparseProbeRootSum roots test (fun _ _ ↦ 1)

/-- The mass remaining for replanting, with the conditional survival bound
attached to each old root that passes all tests. -/
def sparseProbeRetainedSupply (roots : Finset ι) (eligible pass : ι → Set Ω)
    (error : ι → Ω → ℝ) : Ω → ℝ :=
  sparseProbeRootSum roots (fun i ↦ eligible i ∩ pass i)
    (fun i ω ↦ max 0 (1 - error i ω))

/-- A sum over actual surviving labels equals the sum with measured tests. -/
theorem sparseProbeRootSum_eq_sum_filter (roots : Finset ι) (test : ι → Set Ω)
    (weight : ι → Ω → ℝ) (ω : Ω) [DecidablePred (fun i ↦ ω ∈ test i)] :
    sparseProbeRootSum roots test weight ω = ∑ i ∈ roots.filter (fun i ↦ ω ∈ test i), weight i ω := by
  rw [sparseProbeRootSum, Finset.sum_filter]
  classical
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : ω ∈ test i <;> simp [h]

theorem sparseProbeRootCount_eq_card_filter (roots : Finset ι) (test : ι → Set Ω)
    (ω : Ω) [DecidablePred (fun i ↦ ω ∈ test i)] :
    sparseProbeRootCount roots test ω = (roots.filter (fun i ↦ ω ∈ test i)).card := by
  rw [sparseProbeRootCount, sparseProbeRootSum_eq_sum_filter]
  simp

theorem sparseProbeRootCount_nonneg (roots : Finset ι) (test : ι → Set Ω) (ω : Ω) :
    0 ≤ sparseProbeRootCount roots test ω := by
  classical
  exact Finset.sum_nonneg fun i _ ↦ by by_cases h : ω ∈ test i <;> simp [h]

/-- The tests can overlap. Charge each discarded root to the sum of all
failed-test counts and charge the replant error only on surviving roots. -/
theorem sparseProbeRootCount_le_retainedSupply_add_losses
    (roots : Finset ι) (tests : Finset J) (eligible pass : ι → Set Ω)
    (failed : J → ι → Set Ω) (error : ι → Ω → ℝ) (ω : Ω)
    (hCover : ∀ i ∈ roots, ω ∈ eligible i → ω ∉ pass i →
      ∃ j ∈ tests, ω ∈ failed j i) :
    sparseProbeRootCount roots eligible ω ≤ sparseProbeRetainedSupply roots eligible pass error ω +
      (∑ j ∈ tests, sparseProbeRootCount roots (failed j) ω) +
      sparseProbeRootSum roots (fun i ↦ eligible i ∩ pass i) error ω := by
  classical
  simp only [sparseProbeRootCount, sparseProbeRetainedSupply, sparseProbeRootSum]
  rw [Finset.sum_comm (s := tests) (t := roots), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hNonneg (j : J) (_ : j ∈ tests) : 0 ≤ (failed j i).indicator (fun _ ↦ (1 : ℝ)) ω := by
    by_cases h : ω ∈ failed j i <;> simp [h]
  have hSum := Finset.sum_nonneg hNonneg
  by_cases hEligible : ω ∈ eligible i
  · by_cases hPass : ω ∈ pass i
    · simp only [mem_inter_iff, hEligible, hPass, and_self, indicator_of_mem]
      have hSurvive := le_max_right (0 : ℝ) (1 - error i ω)
      linarith
    · have hOff : ω ∉ eligible i ∩ pass i := fun h ↦ hPass h.2
      obtain ⟨j, hj, hFail⟩ := hCover i hi hEligible hPass
      have hOne : (1 : ℝ) ≤ ∑ j ∈ tests, (failed j i).indicator (fun _ ↦ (1 : ℝ)) ω := by
        simpa only [indicator_of_mem hFail] using Finset.single_le_sum hNonneg hj
      simpa only [indicator_of_mem hEligible, indicator_of_notMem hOff, zero_add, add_zero] using hOne
  · have hOff : ω ∉ eligible i ∩ pass i := fun h ↦ hEligible h.1
    simpa only [indicator_of_notMem hEligible, indicator_of_notMem hOff, zero_add, add_zero] using hSum

section Measure

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem measurable_sparseProbeRootSum (roots : Finset ι) {test : ι → Set Ω}
    {weight : ι → Ω → ℝ} (hTest : ∀ i ∈ roots, MeasurableSet (test i))
    (hWeight : ∀ i ∈ roots, Measurable (weight i)) :
    Measurable (sparseProbeRootSum roots test weight) :=
  Finset.measurable_fun_sum _ (fun i hi ↦ (hWeight i hi).indicator (hTest i hi))

theorem integrable_sparseProbeRootSum (roots : Finset ι) {test : ι → Set Ω}
    {weight : ι → Ω → ℝ} (hTest : ∀ i ∈ roots, MeasurableSet (test i))
    (hWeight : ∀ i ∈ roots, Integrable (weight i) μ) :
    Integrable (sparseProbeRootSum roots test weight) μ :=
  integrable_finsetSum _ (fun i hi ↦ (hWeight i hi).indicator (hTest i hi))

theorem integrable_sparseProbeRootCount [IsFiniteMeasure μ] (roots : Finset ι) {test : ι → Set Ω}
    (hTest : ∀ i ∈ roots, MeasurableSet (test i)) : Integrable (sparseProbeRootCount roots test) μ :=
  integrable_sparseProbeRootSum roots hTest (fun _ _ ↦ integrable_const _)

theorem integrable_sparseProbeRetainedSupply [IsFiniteMeasure μ] (roots : Finset ι)
    {eligible pass : ι → Set Ω} {error : ι → Ω → ℝ}
    (hEligible : ∀ i ∈ roots, MeasurableSet (eligible i))
    (hPass : ∀ i ∈ roots, MeasurableSet (pass i))
    (hError : ∀ i ∈ roots, Integrable (error i) μ) :
    Integrable (sparseProbeRetainedSupply roots eligible pass error) μ :=
  integrable_sparseProbeRootSum roots (fun i hi ↦ (hEligible i hi).inter (hPass i hi))
    (fun i hi ↦ (integrable_const (0 : ℝ)).sup ((integrable_const (1 : ℝ)).sub (hError i hi)))

/-- The mean number of eligible old roots pays for both the discarded roots
and the summed conditional replant error. -/
theorem integral_sparseProbeRetainedSupply_ge [IsFiniteMeasure μ]
    (roots : Finset ι) (tests : Finset J) {eligible pass : ι → Set Ω}
    {failed : J → ι → Set Ω} {error : ι → Ω → ℝ}
    (hEligible : ∀ i ∈ roots, MeasurableSet (eligible i))
    (hPass : ∀ i ∈ roots, MeasurableSet (pass i))
    (hFailed : ∀ j ∈ tests, ∀ i ∈ roots, MeasurableSet (failed j i))
    (hError : ∀ i ∈ roots, Integrable (error i) μ)
    (hCover : ∀ᵐ ω ∂μ, ∀ i ∈ roots, ω ∈ eligible i → ω ∉ pass i →
      ∃ j ∈ tests, ω ∈ failed j i) :
    (∫ ω, sparseProbeRootCount roots eligible ω ∂μ) -
      (∑ j ∈ tests, ∫ ω, sparseProbeRootCount roots (failed j) ω ∂μ) -
      (∫ ω, sparseProbeRootSum roots (fun i ↦ eligible i ∩ pass i) error ω ∂μ) ≤
      ∫ ω, sparseProbeRetainedSupply roots eligible pass error ω ∂μ := by
  have hCount := integrable_sparseProbeRootCount (μ := μ) roots hEligible
  have hSupply := integrable_sparseProbeRetainedSupply (μ := μ) roots hEligible hPass hError
  have hFail j hj := integrable_sparseProbeRootCount (μ := μ) roots (hFailed j hj)
  have hFails := integrable_finsetSum tests hFail
  have hLoss := integrable_sparseProbeRootSum (μ := μ) roots
    (fun i hi ↦ (hEligible i hi).inter (hPass i hi)) hError
  have h := integral_mono_ae hCount ((hSupply.add hFails).add hLoss) <| hCover.mono fun ω hω ↦
    sparseProbeRootCount_le_retainedSupply_add_losses roots tests eligible pass failed error ω hω
  rw [integral_add' (hSupply.add hFails) hLoss, integral_add' hSupply hFails,
    integral_finsetSum tests hFail] at h
  linarith

/-- Transfer a lower-tail bound through thinning. The nonnegative random
loss can be correlated with the original count. -/
theorem sparseProbeRetainedSupply_lowerTail_of_loss [IsFiniteMeasure μ]
    {count supply loss : Ω → ℝ} {target allowance : ℝ} (hAllowance : 0 < allowance)
    (hLoss₀ : 0 ≤ᵐ[μ] loss) (hLoss : Integrable loss μ)
    (hBudget : ∀ ω, count ω ≤ supply ω + loss ω) :
    μ.real {ω | supply ω ≤ target - allowance} ≤
      μ.real {ω | count ω ≤ target} + (∫ ω, loss ω ∂μ) / allowance := by
  have hSubset : {ω | supply ω ≤ target - allowance} ⊆
      {ω | count ω ≤ target} ∪ {ω | allowance ≤ loss ω} := by
    intro ω hω
    by_cases h : count ω ≤ target
    · exact Or.inl h
    · refine Or.inr ?_
      change supply ω ≤ target - allowance at hω
      change allowance ≤ loss ω
      linarith [hBudget ω, lt_of_not_ge h]
  calc
    _ ≤ μ.real ({ω | count ω ≤ target} ∪ {ω | allowance ≤ loss ω}) := measureReal_mono hSubset
    _ ≤ μ.real {ω | count ω ≤ target} + μ.real {ω | allowance ≤ loss ω} := measureReal_union_le _ _
    _ ≤ _ := add_le_add_right
      ((le_div_iff₀ hAllowance).mpr ((mul_comm _ _).trans_le
        (mul_meas_ge_le_integral_of_nonneg hLoss₀ hLoss allowance))) _

end Measure

section Canonical

/-- The eligible old labels in the physical canonical loop sample. -/
def sparseProbeCanonicalEligible (b : Box) (C : Set (Torus b.side))
    (Q : ℕ) (i : Fin b.particles) : Set (CanonicalLoopSample b) :=
  {p | i ∈ canonicalTerminalLongLabels b C Q p}

theorem measurableSet_sparseProbeCanonicalEligible (b : Box) {C : Set (Torus b.side)}
    (hC : MeasurableSet C) (Q : ℕ) (i : Fin b.particles) :
    MeasurableSet (sparseProbeCanonicalEligible b C Q i) := by
  have hRoot : Measurable (canonicalPhaseZeroPosition b i) :=
    (measurable_pi_apply i).comp measurable_snd.fst.snd
  simp only [sparseProbeCanonicalEligible, canonicalTerminalLongLabels, Finset.mem_filter,
    Finset.mem_univ, true_and]
  change MeasurableSet ((canonicalPhaseZeroPosition b i) ⁻¹' C ∩ Prod.fst ⁻¹'
    {σ | Q < rootedCycleLength σ i})
  exact (hRoot hC).inter (measurable_fst MeasurableSet.of_discrete)

theorem sparseProbeRootCount_eq_canonicalTerminalLongLabels_card (b : Box)
    (C : Set (Torus b.side)) (Q : ℕ) (p : CanonicalLoopSample b) :
    sparseProbeRootCount Finset.univ (sparseProbeCanonicalEligible b C Q) p =
      (canonicalTerminalLongLabels b C Q p).card := by
  classical
  rw [sparseProbeRootCount_eq_card_filter]
  apply congrArg (fun S : Finset (Fin b.particles) ↦ (S.card : ℝ))
  ext i
  exact ⟨fun hi ↦ (Finset.mem_filter.mp hi).2, fun hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

/-- The mean number of physical phase-zero roots in a coarse region equals
the one-body density integrated over the region, with the given tilted field. -/
theorem integral_canonicalTerminalCount_tilted_eq_cutDensity
    (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {f : Torus b.side → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) (s : ℝ) {C : Set (Torus b.side)} (hC : MeasurableSet C) :
    (∫ p, canonicalTerminalCount b C (fun _ ↦ univ) p ∂canonicalStaticFieldTiltedLaw b v T f s) =
      ∫ x in C, (canonicalStaticFieldCutOneBodyDensity b v T f s x).toReal := by
  let μ := canonicalStaticFieldTiltedLaw b v T f s
  let _ : IsProbabilityMeasure (canonicalLoopMeasure b v T) := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_staticFieldTiltedLaw (canonicalLoopMeasure b v T)
      (measurable_canonicalStaticFieldOccupation b T hf) (abs_canonicalStaticFieldOccupation_le b T hB) (s / T.val)
  let g := C.indicator (fun _ ↦ (1 : ℝ))
  let D := canonicalStaticFieldCutOneBodyDensity b v T f s
  let X := canonicalPhaseZeroPosition b
  have hg : Measurable g := measurable_const.indicator hC
  have hX (i : Fin b.particles) : Measurable (X i) :=
    (measurable_pi_apply i).comp measurable_snd.fst.snd
  have hMark : μ.map (fun p : CanonicalLoopSample b ↦ p.2.1.2) =
      μ.map (fun p : CanonicalLoopSample b ↦ p.2.1.1) := by
    have hEnd := canonicalLoopHalfPath_endpoints_ae b v T false
    simp only [Bool.false_eq_true, ite_false] at hEnd
    have hEndpoints : ∀ᵐ p ∂μ, pathEndpoints b (canonicalLoopHalfPath b T false p) = (p.2.1.1, p.2.1.2) :=
      (withDensity_absolutelyContinuous _ _).ae_le hEnd
    have hEnd' : ∀ᵐ p ∂μ, canonicalLoopHalfPath b T false p 1 = p.2.1.2 :=
      hEndpoints.mono (fun _ hp ↦ congrArg Prod.snd hp)
    exact (Measure.map_congr hEnd').symm.trans
      (map_canonicalStaticFieldTiltedLaw_phase_eq_cut b v T hf hB hZ s false 1)
  have hCut : (∑ i : Fin b.particles, μ.map (fun p : CanonicalLoopSample b ↦ p.2.1.1 i)) =
      volume.withDensity D :=
    map_canonicalStaticFieldTiltedLaw_cut_oneBody_eq_withDensity b v T hf hB hZ s
  have hLaw : (∑ i, μ.map (X i)) = volume.withDensity D := by
    rw [← hCut]
    apply Finset.sum_congr rfl
    intro i _
    change μ.map ((fun Y : Configuration b ↦ Y i) ∘ (fun p : CanonicalLoopSample b ↦ p.2.1.2)) =
      μ.map ((fun Y : Configuration b ↦ Y i) ∘ (fun p : CanonicalLoopSample b ↦ p.2.1.1))
    rw [← Measure.map_map (measurable_pi_apply i) measurable_snd.fst.snd, hMark,
      Measure.map_map (measurable_pi_apply i) measurable_snd.fst.fst]
  have hD : Measurable D := Finset.measurable_sum _ fun i _ ↦
    ((measurable_canonicalStaticFieldCutConfigurationDensity b v T hf s).comp
      (splitRootConfiguration b i).symm.measurable).lintegral_prod_right'
  have hMass : (∫⁻ x, D x) = b.particles := by
    rw [← show (volume.withDensity D) univ = ∫⁻ x, D x by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ],
      ← hLaw, Measure.finsetSum_apply]
    have hOne (i : Fin b.particles) : (μ.map (X i)) univ = 1 := by
      rw [Measure.map_apply (hX i) MeasurableSet.univ, preimage_univ, measure_univ]
    simp only [hOne, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
  have hFin := ae_lt_top hD (hMass ▸ ENNReal.natCast_ne_top b.particles)
  have hInt (i : Fin b.particles) : Integrable g (μ.map (X i)) := by
    let _ := μ.isFiniteMeasure_map (X i)
    exact (integrable_const _).indicator hC
  have hObsInt (i : Fin b.particles) : Integrable (fun p ↦ g (X i p)) μ :=
    (integrable_map_measure hg.aestronglyMeasurable (hX i).aemeasurable).mp (hInt i)
  have hCount (p : CanonicalLoopSample b) :
      canonicalTerminalCount b C (fun _ ↦ univ) p = ∑ i, g (X i p) := by
    simp only [canonicalTerminalCount, preimage_univ, inter_univ]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : X i p ∈ C <;> simp [indicator, g, X] at hi ⊢ <;> simp [hi]
  simp_rw [hCount]
  change (∫ p, ∑ i, g (X i p) ∂μ) = ∫ x in C, (D x).toReal
  rw [integral_finsetSum _ (fun i _ ↦ hObsInt i)]
  calc
    _ = ∑ i, ∫ x, g x ∂μ.map (X i) :=
      Finset.sum_congr rfl fun i _ ↦ (integral_map_of_stronglyMeasurable (hX i) hg.stronglyMeasurable).symm
    _ = ∫ x, g x ∂volume.withDensity D := by
      rw [← hLaw, integral_finsetSum_measure (fun i _ ↦ hInt i)]
    _ = ∫ x, C.indicator (fun y ↦ (D y).toReal) x := by
      rw [integral_withDensity_eq_integral_toReal_smul hD hFin]
      apply integral_congr_ae (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ C <;> simp [g, hx, smul_eq_mul]
    _ = _ := integral_indicator hC

end Canonical

end
end BoseEinstein
