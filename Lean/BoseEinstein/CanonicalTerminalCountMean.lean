import BoseEinstein.ConfinedSingletonTranslation
import BoseEinstein.CuttingTranslations
import BoseEinstein.LocalStateTranslation
import BoseEinstein.TerminalShortCycleMassPermutation

/-! # Canonical phase-zero counts in terminal regions -/

namespace BoseEinstein

open Classical MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal
open private windingDisplacement_translate loopBranchPath_translate_at
  from BoseEinstein.ConfinedSingletonTranslation
open private uniformConfigurationShift shift_mem_allowed_iff pairEnergy_uniformConfigurationShift
  from BoseEinstein.CuttingTranslations

noncomputable section

private def translateLoopPathSample (b : Box) (z : Torus b.side) (p : LoopPathSample b) :
    LoopPathSample b :=
  let a := uniformConfigurationShift b z
  ((p.1.1 + a, p.1.2 + a), p.2)

private theorem loopBranchWeight_commonShift (b : Box) (v : Interaction) (t : ℝ) (z : Torus b.side)
    (p : LabelledEndpoints b) (q : LoopBranch b) :
    let a := uniformConfigurationShift b z
    loopBranchWeight b v t (p.1 + a, p.2 + a) q = loopBranchWeight b v t p q := by
  intro a
  unfold loopBranchWeight
  rw [windingDisplacement_translate]
  congr 1
  let ω := loopBranchPath b t p q
  let ω' := loopBranchPath b t (p.1 + a, p.2 + a) q
  have hPath (u : Time) : ω' u = ω u + a := by
    funext i j
    exact loopBranchPath_translate_at b a t p q u i j
  change interactionPathWeight b v t ω' = interactionPathWeight b v t ω
  cases v with
  | bounded w =>
    simp only [interactionPathWeight, softPathWeight, hPath, a, pairEnergy_uniformConfigurationShift]
  | hardSphere h =>
    have hStay : ω' ∈ staysAllowed b.particles b.side h.val ↔
        ω ∈ staysAllowed b.particles b.side h.val := by
      change Set.range ω' ⊆ _ ↔ Set.range ω ⊆ _
      simp only [range_subset_iff, hPath]
      refine forall_congr' fun u ↦ ?_
      exact (mem_hardSphereDomain b h.val _).symm.trans
        ((shift_mem_allowed_iff b (.hardSphere h) z (ω u)).trans (mem_hardSphereDomain b h.val _))
    change (staysAllowed b.particles b.side h.val).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω' =
      (staysAllowed b.particles b.side h.val).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω
    by_cases hMem : ω ∈ staysAllowed b.particles b.side h.val
    · rw [indicator_of_mem (hStay.mpr hMem), indicator_of_mem hMem]
    · rw [indicator_of_notMem (fun h' ↦ hMem (hStay.mp h')), indicator_of_notMem hMem]

private theorem translate_fixedPermutationLoopMeasure_preserving (b : Box) (v : Interaction)
    (t : ℝ) (σ : Equiv.Perm (Fin b.particles)) (z : Torus b.side) :
    MeasurePreserving (translateLoopPathSample b z) (fixedPermutationLoopMeasure b v t σ)
      (fixedPermutationLoopMeasure b v t σ) := by
  let a := uniformConfigurationShift b z
  let E := translateLoopPathSample b z
  let _ := configurationVolume_isAddHaarMeasure b
  let _ : (volume : Measure (Configuration b)).IsAddRightInvariant :=
    IsAddLeftInvariant.isAddRightInvariant
  let _ := sfinite_loopPathReference b
  have hT := measurePreserving_add_right (volume : Measure (Configuration b)) a
  have hR : MeasurePreserving E (loopPathReference b) (loopPathReference b) :=
    (hT.prod hT).prod (MeasurePreserving.id ((loopBranchReference b).prod (loopBranchReference b)))
  let W := loopSampleWeight b v t σ
  have hW : W ∘ E = W := by
    funext p
    have hR (Y : Configuration b) : relabelConfiguration b σ (Y + a) = relabelConfiguration b σ Y + a := by
      funext i
      simp only [relabelConfiguration_apply, Pi.add_apply, a, uniformConfigurationShift]
    change loopBranchWeight b v t (p.1.1 + a, p.1.2 + a) p.2.1 *
        loopBranchWeight b v t (p.1.1 + a, relabelConfiguration b σ (p.1.2 + a)) p.2.2 =
      loopBranchWeight b v t p.1 p.2.1 * loopBranchWeight b v t
        (p.1.1, relabelConfiguration b σ p.1.2) p.2.2
    rw [hR, loopBranchWeight_commonShift b v t z p.1 p.2.1,
      loopBranchWeight_commonShift b v t z (p.1.1, relabelConfiguration b σ p.1.2) p.2.2]
  refine ⟨hR.measurable, ?_⟩
  have he := map_withDensity_comp_of_preserving hR (measurable_loopSampleWeight b v t σ)
  change ((loopPathReference b).withDensity (W ∘ E)).map E = (loopPathReference b).withDensity W at he
  rw [hW] at he
  exact he

/-- Translate both endpoints of both branches without changing the winding,
closing permutation, or bridge noise. -/
def translateCanonicalLoopSample (b : Box) (z : Torus b.side) (p : CanonicalLoopSample b) :
    CanonicalLoopSample b := (p.1, translateLoopPathSample b z p.2)

/-- Common translations preserve the physical canonical loop law for both
interactions and leave the cycle-length data fixed. -/
theorem translateCanonicalLoopSample_preserving (b : Box) (v : Interaction) (T : Temperature)
    (z : Torus b.side) : MeasurePreserving (translateCanonicalLoopSample b z)
      (canonicalLoopMeasure b v T) (canonicalLoopMeasure b v T) := by
  let τ := translateCanonicalLoopSample b z
  let E := translateLoopPathSample b z
  let t := T.val⁻¹ / 2
  have hE : Measurable E :=
    ((measurable_fst.fst.add measurable_const).prodMk
      (measurable_fst.snd.add measurable_const)).prodMk measurable_snd
  have hτ : Measurable τ := measurable_fst.prodMk (hE.comp measurable_snd)
  refine ⟨hτ, ?_⟩
  ext A hA
  rw [Measure.map_apply hτ hA]
  simp only [canonicalLoopMeasure, permutationLoopMeasure, Measure.smul_apply, Measure.finsetSum_apply]
  congr 2
  apply Finset.sum_congr rfl
  intro σ _
  let mark := fun p : LoopPathSample b ↦ (σ, p)
  let M := fixedPermutationLoopMeasure b v t σ
  have hMark : Measurable mark := measurable_const.prodMk measurable_id
  have hInv := translate_fixedPermutationLoopMeasure_preserving b v t σ z
  change (M.map mark) (τ ⁻¹' A) = (M.map mark) A
  rw [Measure.map_apply hMark (hτ hA), Measure.map_apply hMark hA]
  change M (E ⁻¹' (mark ⁻¹' A)) = M (mark ⁻¹' A)
  rw [← Measure.map_apply hE (hMark hA), hInv.map_eq]

/-- The canonical phase-zero position is the endpoint on the cycle-indexed
side of the two-branch loop sample. -/
def canonicalPhaseZeroPosition (b : Box) (j : Fin b.particles) (p : CanonicalLoopSample b) :
    Torus b.side := p.2.1.2 j

private theorem measurable_canonicalPhaseZeroPosition (b : Box) (j : Fin b.particles) :
    Measurable (canonicalPhaseZeroPosition b j) :=
  (measurable_pi_apply j).comp measurable_snd.fst.snd

/-- Even after restricting the permutation to any set of cycle data, each
label has a uniform phase-zero root. This keeps its exact canonical weight
and gives an error-free reduction from a terminal region to the full box. -/
theorem canonicalPhaseZeroPosition_restrict_real (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) (j : Fin b.particles)
    (C : Set (Equiv.Perm (Fin b.particles))) {A : Set (Torus b.side)} (hA : MeasurableSet A) :
    let μ := canonicalLoopMeasure b v T
    μ.real ((canonicalPhaseZeroPosition b j) ⁻¹' A ∩ Prod.fst ⁻¹' C) =
      ((volume : Measure (Torus b.side)).real A / b.side.val ^ 3) * μ.real (Prod.fst ⁻¹' C) := by
  intro μ
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let D : Set (CanonicalLoopSample b) := Prod.fst ⁻¹' C
  have hD : MeasurableSet D := measurable_fst (MeasurableSet.of_discrete)
  let ν := μ.restrict D
  let f := canonicalPhaseZeroPosition b j
  have hf : Measurable f := measurable_canonicalPhaseZeroPosition b j
  let _ := localState_torusVolume_isAddHaarMeasure b.side
  let _ : (ν.map f).IsAddLeftInvariant := isAddLeftInvariant_map_of_equivariant ν f hf
    (translateCanonicalLoopSample b)
    (fun z ↦ (translateCanonicalLoopSample_preserving b v T z).measurable)
    (fun z ↦ ((translateCanonicalLoopSample_preserving b v T z).restrict_preimage hD).map_eq)
    (fun z p ↦ add_comm _ _) (fun _ ↦ measurable_const.add measurable_id)
  have hHaar : 0 < (volume : Measure (Torus b.side)).real univ := by
    rw [localState_torusVolumeReal]
    exact pow_pos b.side.property _
  have hMass := stationary_measure_real_apply (ν.map f) volume hHaar A
  rw [localState_torusVolumeReal] at hMass
  simp only [measureReal_def, Measure.map_apply hf hA, Measure.map_apply hf MeasurableSet.univ,
    preimage_univ] at hMass
  rwa [Measure.restrict_apply (hf hA), Measure.restrict_apply_univ] at hMass

/-- Count the phase-zero vertices in the terminal region whose closing
permutation passes the selected test for their label. -/
def canonicalTerminalCount (b : Box) (A : Set (Torus b.side))
    (cycleTest : Fin b.particles → Set (Equiv.Perm (Fin b.particles))) (p : CanonicalLoopSample b) : ℝ :=
  ∑ j, ((canonicalPhaseZeroPosition b j) ⁻¹' A ∩ Prod.fst ⁻¹' cycleTest j).indicator 1 p

theorem canonicalTerminalCount_integrable (b : Box) (A : Set (Torus b.side))
    (hA : MeasurableSet A) (C : Fin b.particles → Set (Equiv.Perm (Fin b.particles)))
    (μ : Measure (CanonicalLoopSample b)) [IsFiniteMeasure μ] :
    Integrable (canonicalTerminalCount b A C) μ := by
  apply integrable_finsetSum
  intro j _
  exact (integrable_const (1 : ℝ)).indicator
    (((measurable_canonicalPhaseZeroPosition b j) hA).inter (measurable_fst MeasurableSet.of_discrete))

/-- The global count of any permutation-selected vertices gives their
local canonical mean by exact volume scaling. -/
theorem integral_canonicalTerminalCount (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {A : Set (Torus b.side)} (hA : MeasurableSet A)
    (C : Fin b.particles → Set (Equiv.Perm (Fin b.particles))) :
    let μ := canonicalLoopMeasure b v T
    (∫ p, canonicalTerminalCount b A C p ∂μ) =
      ((volume : Measure (Torus b.side)).real A / b.side.val ^ 3) *
        ∫ p, canonicalTerminalCount b univ C p ∂μ := by
  intro μ
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  have hMeas (A : Set (Torus b.side)) (hA : MeasurableSet A) (j : Fin b.particles) :
      MeasurableSet ((canonicalPhaseZeroPosition b j) ⁻¹' A ∩ Prod.fst ⁻¹' C j) :=
    ((measurable_canonicalPhaseZeroPosition b j) hA).inter (measurable_fst MeasurableSet.of_discrete)
  have hInt (A : Set (Torus b.side)) (hA : MeasurableSet A) :
      (∫ p, canonicalTerminalCount b A C p ∂μ) =
        ∑ j, μ.real ((canonicalPhaseZeroPosition b j) ⁻¹' A ∩ Prod.fst ⁻¹' C j) := by
    let f (j : Fin b.particles) := ((canonicalPhaseZeroPosition b j) ⁻¹' A ∩ Prod.fst ⁻¹' C j).indicator
      (1 : CanonicalLoopSample b → ℝ)
    have hf (j : Fin b.particles) : Integrable (f j) μ := (integrable_const (1 : ℝ)).indicator (hMeas A hA j)
    change (∫ p, ∑ j, f j p ∂μ) = _
    rw [integral_finsetSum _ (fun j _ ↦ hf j)]
    exact Finset.sum_congr rfl fun j _ ↦ integral_indicator_one (hMeas A hA j)
  rw [hInt A hA, hInt univ MeasurableSet.univ, Finset.mul_sum]
  simp only [preimage_univ, univ_inter]
  exact Finset.sum_congr rfl fun j _ ↦ canonicalPhaseZeroPosition_restrict_real b v T hZ j (C j) hA

/-- The physical phase-zero count has density exactly the particle number
divided by box volume, uniformly over all terminal regions. -/
theorem integral_canonicalTerminalTotalCount (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {A : Set (Torus b.side)} (hA : MeasurableSet A) :
    (∫ p, canonicalTerminalCount b A (fun _ ↦ univ) p ∂canonicalLoopMeasure b v T) =
      (b.particles : ℝ) / b.side.val ^ 3 * (volume : Measure (Torus b.side)).real A := by
  let _ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  rw [integral_canonicalTerminalCount b v T hZ hA]
  have hTotal (p : CanonicalLoopSample b) : canonicalTerminalCount b univ (fun _ ↦ univ) p = b.particles := by
    simp [canonicalTerminalCount]
  simp_rw [hTotal]
  rw [integral_const, probReal_univ, one_smul]
  ring

/-- In a rounded terminal mesh, changing the region costs at most the mean
count in their symmetric difference. The bound uses the actual canonical
law and is independent of the location of either region. -/
theorem integral_abs_canonicalTerminalCount_sub_le (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {A B : Set (Torus b.side)}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (C : Fin b.particles → Set (Equiv.Perm (Fin b.particles))) :
    let μ := canonicalLoopMeasure b v T
    (∫ p, |canonicalTerminalCount b A C p - canonicalTerminalCount b B C p| ∂μ) ≤
      (b.particles : ℝ) / b.side.val ^ 3 * (volume : Measure (Torus b.side)).real ((A \ B) ∪ (B \ A)) := by
  intro μ
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let D := (A \ B) ∪ (B \ A)
  have hD : MeasurableSet D := (hA.diff hB).union (hB.diff hA)
  rw [← integral_canonicalTerminalTotalCount b v T hZ hD]
  apply integral_mono ((canonicalTerminalCount_integrable b A hA C μ).sub
    (canonicalTerminalCount_integrable b B hB C μ)).abs
    (canonicalTerminalCount_integrable b D hD _ μ)
  intro p
  unfold canonicalTerminalCount
  simp only [Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  by_cases hA' : canonicalPhaseZeroPosition b j p ∈ A <;>
    by_cases hB' : canonicalPhaseZeroPosition b j p ∈ B <;>
    by_cases hC' : p.1 ∈ C j <;>
    simp [D, hA', hB', hC', Set.indicator]

/-- The actual local short-cycle count is the terminal vertex count with
the cutoff on each full cycle class, including cycles of length one. -/
theorem canonicalTerminalCount_shortCycle_eq_card (b : Box) (A : Set (Torus b.side))
    (P : ℕ) (p : CanonicalLoopSample b) :
    canonicalTerminalCount b A (fun j ↦ {σ | (Finset.univ.filter (σ.SameCycle j)).card ≤ P}) p =
      ((terminalShortCycleLabels p.1
        (Finset.univ.filter fun j ↦ canonicalPhaseZeroPosition b j p ∈ A) P).card : ℝ) := by
  classical
  rw [terminalShortCycleLabels, Finset.filter_filter]
  let test (j : Fin b.particles) := canonicalPhaseZeroPosition b j p ∈ A ∧
    (Finset.univ.filter (p.1.SameCycle j)).card ≤ P
  change canonicalTerminalCount b A _ p = ((Finset.univ.filter test).card : ℝ)
  rw [← Finset.sum_boole test Finset.univ]
  apply Finset.sum_congr rfl
  intro j _
  simp only [test, Set.indicator, mem_inter_iff, mem_preimage, mem_ofPred_eq, Pi.one_apply]

end
end BoseEinstein
