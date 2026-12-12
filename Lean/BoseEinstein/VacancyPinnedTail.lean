import BoseEinstein.VacancyConfinementClass
import BoseEinstein.CanonicalPinnedBranches

/-!
# Uniform pinned lower tails over the confinement classes
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section
namespace VacancyGroups

variable {b : Box}

def pinnedMeasure (G : VacancyGroups b) (t : ℝ) (x y : LabelledEndpoints b)
    (i : Fin G.groups) : Measure (G.GroupPair i) :=
  let B := b.withParticles (G.labelCount i)
  let j := fun k ↦ G.labels ⟨i, k⟩
  (freePinnedPathLaw B t (restrictEndpoints b j x)).prod
    (freePinnedPathLaw B t (restrictEndpoints b j y))

theorem isProbabilityMeasure_pinnedMeasure (G : VacancyGroups b) {t : ℝ} (ht : 0 < t)
    (x y : LabelledEndpoints b) (i : Fin G.groups) : IsProbabilityMeasure (G.pinnedMeasure t x y i) := by
  let B := b.withParticles (G.labelCount i)
  let j := fun k ↦ G.labels ⟨i, k⟩
  let _ := isProbabilityMeasure_freePinnedPathLaw B ht (restrictEndpoints b j x)
  let _ := isProbabilityMeasure_freePinnedPathLaw B ht (restrictEndpoints b j y)
  change IsProbabilityMeasure ((freePinnedPathLaw B t (restrictEndpoints b j x)).prod
    (freePinnedPathLaw B t (restrictEndpoints b j y)))
  infer_instance

def vacancyMean (G : VacancyGroups b) (μ : ∀ i, Measure (G.GroupPair i)) (a : ℝ)
    (S : Finset (Fin G.groups)) (Y : G.Exterior S) : ℝ :=
  ∑ i : {i // i ∈ S}, groupVacancyProbability (μ i) (G.acceptance a S Y i) (G.vacancy a S Y i)

theorem measurable_vacancyMean (G : VacancyGroups b) (μ : ∀ i, Measure (G.GroupPair i))
    [∀ i, IsFiniteMeasure (μ i)] (a : ℝ) (S : Finset (Fin G.groups)) :
    Measurable (G.vacancyMean μ a S) := by
  classical
  unfold vacancyMean
  exact Finset.measurable_fun_sum _ (fun i _ ↦ measurable_groupVacancyProbability_family (μ i)
    (G.measurableSet_acceptance_joint a S i) (G.measurableSet_vacancy_joint a S i))

set_option maxHeartbeats 1700000 in
private theorem measure_pinnedClass_lowVacancy_le (G : VacancyGroups b)
    {a t : ℝ} (ht : 0 < t) (hSep : G.Separated a) (x y : LabelledEndpoints b)
    (S : Finset (Fin G.groups)) (hS : S ⊆ G.sites) (E : Set (PathPair b))
    {M : ℝ} (hM : 0 ≤ M)
    (hE : ∀ ω ∈ E ∩ G.admissibleClass a S,
      let p := G.flagSplit S ω
      M ≤ G.vacancyMean (G.pinnedMeasure t x y) a S p.1 ∧
        selectedSiteCount (groupVacancyLabels (G.vacancy a S p.1) p.2) ≤ M / 4) :
    let ν := (freePinnedPathLaw b t x).prod (freePinnedPathLaw b t y)
    ν (E ∩ G.admissibleClass a S) ≤
      ENNReal.ofReal (Real.exp (-M / 4)) * ν (G.admissibleClass a S) := by
  classical
  intro ν
  let μ := G.pinnedMeasure t x y
  let _ (i : Fin G.groups) : IsProbabilityMeasure (μ i) := G.isProbabilityMeasure_pinnedMeasure ht x y i
  let Z := G.Exterior S
  let Ω := ∀ i : {i // i ∈ S}, G.GroupPair i
  let ν₀ := Measure.pi fun i : {i // i ∉ S} ↦ μ i
  let μ₁ (i : {i // i ∈ S}) := μ i
  let F := G.flagSplit S
  have hSplit : MeasurePreserving F ν (ν₀.prod (Measure.pi μ₁)) := by
    have hGroup : MeasurePreserving G.split ν (Measure.pi μ) :=
      measurePreserving_pairedPinnedGroupSplit b G.labelCount G.labels ht x y
    exact (measurePreserving_splitConfinedGroups S μ).comp hGroup
  let A := G.acceptance a S
  let U := G.vacancy a S
  have hA (i : {i // i ∈ S}) : MeasurableSet {p : Z × G.GroupPair i | p.2 ∈ A p.1 i} :=
    G.measurableSet_acceptance_joint a S i
  have hU (i : {i // i ∈ S}) : MeasurableSet {p : Z × G.GroupPair i | p.2 ∈ U p.1 i} :=
    G.measurableSet_vacancy_joint a S i
  let H₀ := G.exteriorAcceptance a S
  let H := H₀ ∩ {w | M ≤ G.vacancyMean μ a S w}
  let P₀ := {p : Z × Ω | p.1 ∈ H₀ ∧ p.2 ∈ univ.pi (A p.1)}
  let P := {p : Z × Ω | p.1 ∈ H ∧ p.2 ∈ univ.pi (A p.1)}
  let L := {p : Z × Ω | p.1 ∈ H ∧ p.2 ∈ groupLowVacancyEvent (A p.1) (U p.1) (M / 4)}
  have hH₀ : MeasurableSet H₀ := G.measurableSet_exteriorAcceptance a S
  have hH : MeasurableSet H := hH₀.inter (measurableSet_le measurable_const (G.measurable_vacancyMean μ a S))
  have hP₀ : MeasurableSet P₀ := (hH₀.preimage measurable_fst).inter (measurableSet_groupAcceptance_family hA)
  have hP : MeasurableSet P := (hH.preimage measurable_fst).inter (measurableSet_groupAcceptance_family hA)
  have hL : MeasurableSet L := (hH.preimage measurable_fst).inter (measurableSet_groupLowVacancyEvent_family hA hU _)
  have hClass : G.admissibleClass a S = F ⁻¹' P₀ := G.admissibleClass_eq_flagSplit_preimage hSep S hS
  have hLowSubset : E ∩ G.admissibleClass a S ⊆ F ⁻¹' L := by
    intro ω hω
    have hF : F ω ∈ P₀ := by
      have hClassω := hω.2
      rw [hClass] at hClassω
      exact hClassω
    obtain ⟨hMean, hCount⟩ := hE ω hω
    exact ⟨⟨hF.1, hMean⟩, ⟨hF.2, hCount⟩⟩
  let k := ENNReal.ofReal (Real.exp (-M / 4))
  have hTail : (ν₀.prod (Measure.pi μ₁)) L ≤ k * (ν₀.prod (Measure.pi μ₁)) P := by
    have hAf (w : Z) (i : {i // i ∈ S}) : MeasurableSet (A w i) :=
      measurableSet_family_fiber (A := fun w ↦ A w i) (hA i) w
    have hUf (w : Z) (i : {i // i ∈ S}) : MeasurableSet (U w i) :=
      measurableSet_family_fiber (A := fun w ↦ U w i) (hU i) w
    exact measure_groupLowVacancyEvent_mixture_le ν₀ μ₁ H A U hAf hUf hM
      (fun w hw ↦ hw.2) hP hL
  calc
    _ ≤ ν (F ⁻¹' L) := measure_mono hLowSubset
    _ = (ν₀.prod (Measure.pi μ₁)) L := hSplit.measure_preimage hL.nullMeasurableSet
    _ ≤ k * (ν₀.prod (Measure.pi μ₁)) P := hTail
    _ ≤ k * (ν₀.prod (Measure.pi μ₁)) P₀ := mul_le_mul_right
      (measure_mono (show P ⊆ P₀ from fun _ hp ↦ ⟨hp.1.1, hp.2⟩)) k
    _ = k * ν (G.admissibleClass a S) := by rw [hClass, hSplit.measure_preimage hP₀.nullMeasurableSet]

set_option maxHeartbeats 1900000 in
/-- For each fixed pair of endpoints, an event on which the conditional
mean is at least M and the realized group count is at most M/4 has
exponentially small hard-sphere branch mass. -/
theorem measure_pinned_lowVacancy_le (G : VacancyGroups b)
    (a : {a : ℝ // 0 < a}) {t : ℝ} (ht : 0 < t) (hSep : G.Separated a.val)
    (x y : LabelledEndpoints b) (E : Set (PathPair b)) {M : ℝ} (hM : 0 ≤ M)
    (hE : ∀ ω ∈ E ∩ admissible b a.val,
      let S := G.flags (G.split ω)
      let p := G.flagSplit S ω
      M ≤ G.vacancyMean (G.pinnedMeasure t x y) a.val S p.1 ∧
        selectedSiteCount (groupVacancyLabels (G.vacancy a.val S p.1) p.2) ≤ M / 4) :
    let ν := (interactionPinnedBranchMeasure b (.hardSphere a) t x).prod
      (interactionPinnedBranchMeasure b (.hardSphere a) t y)
    ν E ≤ ENNReal.ofReal (Real.exp (-M / 4)) * ν univ := by
  classical
  intro ν
  let μ := (freePinnedPathLaw b t x).prod (freePinnedPathLaw b t y)
  let _ := isProbabilityMeasure_freePinnedPathLaw b ht x
  let _ := isProbabilityMeasure_freePinnedPathLaw b ht y
  let W := admissible b a.val
  have hν : ν = μ.restrict W := by
    change (interactionPinnedBranchMeasure b (.hardSphere a) t x).prod
      (interactionPinnedBranchMeasure b (.hardSphere a) t y) = μ.restrict W
    rw [interactionPinnedBranchMeasure_hardSphere, interactionPinnedBranchMeasure_hardSphere]
    exact Measure.prod_restrict _ _
  rw [hν, Measure.restrict_apply' (measurableSet_admissible b a.val), Measure.restrict_apply_univ]
  let C := G.admissibleClass a.val
  let F := G.sites.powerset
  let k := ENNReal.ofReal (Real.exp (-M / 4))
  have hSub : E ∩ W ⊆ ⋃ S ∈ F, E ∩ C S := by
    intro ω hω
    let S := G.flags (G.split ω)
    exact mem_iUnion₂.mpr ⟨S, Finset.mem_powerset.mpr (G.flags_subset _), hω.1, hω.2, rfl⟩
  have hDis : PairwiseDisjoint (↑F) C := by
    intro S _ T _ hST
    apply Set.disjoint_left.mpr
    rintro ω ⟨_, hS⟩ ⟨_, hT⟩
    exact hST (hS.symm.trans hT)
  have hAll : (⋃ S ∈ F, C S) ⊆ W := by
    intro ω hω
    obtain ⟨S, _, hS⟩ := mem_iUnion₂.mp hω
    exact hS.1
  change μ (E ∩ W) ≤ k * μ W
  calc
    _ ≤ μ (⋃ S ∈ F, E ∩ C S) := measure_mono hSub
    _ ≤ ∑ S ∈ F, μ (E ∩ C S) := measure_biUnion_finset_le _ _
    _ ≤ ∑ S ∈ F, k * μ (C S) := by
      apply Finset.sum_le_sum
      intro S hS
      refine G.measure_pinnedClass_lowVacancy_le ht hSep x y S (Finset.mem_powerset.mp hS) E hM ?_
      intro ω hω
      have hFlags : G.flags (G.split ω) = S := hω.2.2
      let H (P : Finset (Fin G.groups)) : Prop :=
        let p := G.flagSplit P ω
        M ≤ G.vacancyMean (G.pinnedMeasure t x y) a.val P p.1 ∧
          selectedSiteCount (groupVacancyLabels (G.vacancy a.val P p.1) p.2) ≤ M / 4
      have hH : H (G.flags (G.split ω)) := hE ω ⟨hω.1, hω.2.1⟩
      change H S
      exact hFlags ▸ hH
    _ = k * μ (⋃ S ∈ F, C S) := by
      rw [← Finset.mul_sum, measure_biUnion_finset hDis (fun S _ ↦ G.measurableSet_admissibleClass _ S)]
    _ ≤ k * μ W := mul_le_mul_right (measure_mono hAll) k

end VacancyGroups
end
end BoseEinstein
