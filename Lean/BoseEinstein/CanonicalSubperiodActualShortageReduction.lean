import BoseEinstein.CanonicalSubperiodTerminalActualBalancedTail
import BoseEinstein.OpenArmCanonicalSubperiodProjectedDiameter
import BoseEinstein.CanonicalColdEligibleSupply
import BoseEinstein.SparseFieldTiltedStationarity
import BoseEinstein.CanonicalSubperiodProjectedArmCount

/-! Physical position and diameter inputs for the lifted short-mark shortage. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OpenArmFreezeContext OpenArmSubperiodFreezeData
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private integral_bounded_on_liftedBranch localNumber_relabelConfiguration
  from BoseEinstein.OpenArmCanonicalSurvivingDiagonalLower
open private lintegral_staticFieldLoopMeasure_closingCut_eq_commonCut
  from BoseEinstein.SparseFieldTiltedStationarity

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature)

local notation "Lift" => CanonicalSubperiodArmArray b
local notation "Perm" => Equiv.Perm (Fin b.particles)

private theorem map_canonicalLoopMeasure_closing_eq_cut :
    (canonicalLoopMeasure b v T).map (fun p ↦ p.2.1.2) = canonicalCutLaw b v T := by
  let w : Torus b.side → ℝ := 0
  have hZero : canonicalStaticFieldLoopMeasure b v T w (-1) = permutationLoopMeasure b v (T.val⁻¹ / 2) := by
    unfold canonicalStaticFieldLoopMeasure
    have h : (fun p ↦ ENNReal.ofReal (Real.exp
        ((-1 / T.val) * canonicalStaticFieldOccupation b T w p))) = (fun _ ↦ 1) := by
      funext p
      simp [canonicalStaticFieldOccupation, staticFieldHalfOccupation, w]
    rw [h]
    exact withDensity_one
  apply Measure.ext_of_lintegral
  intro g hg
  rw [canonicalCutLaw, lintegral_map hg measurable_snd.fst.snd,
    lintegral_map hg (measurable_canonicalCutConfiguration b)]
  have h := lintegral_staticFieldLoopMeasure_closingCut_eq_commonCut b v T
    (w := w) measurable_const hg
  rw [hZero] at h
  unfold canonicalLoopMeasure canonicalCutConfiguration
  rw [lintegral_smul_measure, lintegral_smul_measure, h]

/-- A count test on the physical mark coordinates under the lifted law is
exactly the same event in the original canonical position law. -/
theorem measure_canonicalSubperiodLiftedMeasure_count_le_eq_cut {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2)
    (hZ : 0 < interactionPartitionFunction b v T) {A : Set (Torus b.side)} (hA : MeasurableSet A)
    (d : ℝ) :
    canonicalSubperiodLiftedMeasure b v T l hr {p | (localNumber A p.1.1.2 : ℝ) ≤ d} =
      canonicalCutLaw b v T {X | cutProbeCount b A X ≤ d} := by
  let P : Set (Configuration b) := {X | (localNumber A X : ℝ) ≤ d}
  let f : Configuration b → ℝ := P.indicator 1
  let g : Perm × Configuration b → ℝ := f ∘ Prod.snd
  let G (p : Lift) := f p.1.1.2
  let C (p : CanonicalLoopSample b) := p.2.1.2
  have hP : MeasurableSet P := measurableSet_le
    ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp (measurable_localNumber hA)) measurable_const
  have hf : Measurable f := measurable_const.indicator hP
  have hG : Measurable G := hf.comp measurable_fst.fst.snd
  have hfNorm (X : Configuration b) : ‖f X‖ ≤ 1 := by
    by_cases h : X ∈ P <;> simp [f, h]
  have hInt (τ σ : Perm) : Integrable G (canonicalSubperiodLiftedBranchMeasure b v l hr τ σ) :=
    integral_bounded_on_liftedBranch b v hl hr τ σ hG (fun p ↦ hfNorm _)
  have hAvg := canonicalSubperiodBranchAverage_markConfiguration b v T hl hr ht g (hf.comp measurable_snd)
    1 (fun p ↦ hfNorm p.2)
  have hInv (τ σ : Perm) (p : Lift) : g (τ.symm * σ, relabelConfiguration b τ p.1.1.2) = G p := by
    have h : relabelConfiguration b τ p.1.1.2 ∈ P ↔ p.1.1.2 ∈ P := by
      simp only [P, mem_ofPred_eq, localNumber_relabelConfiguration b A]
    unfold g G f Function.comp
    by_cases hp : p.1.1.2 ∈ P <;> simp [hp, h]
  simp only [hInv] at hAvg
  rw [canonicalSubperiodBranchAverage_eq_integral b v T hr G hInt] at hAvg
  have hEq : (∫ p : Lift, G p ∂canonicalSubperiodLiftedMeasure b v T l hr) =
      ∫ X, f X ∂canonicalCutLaw b v T := by
    refine hAvg.trans ?_
    rw [← map_canonicalLoopMeasure_closing_eq_cut b v T, integral_map measurable_snd.fst.snd.aemeasurable
      hf.aestronglyMeasurable]
    rfl
  let _ := isProbabilityMeasure_canonicalSubperiodLiftedMeasure b v T hl hr ht hZ
  let _ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ : IsProbabilityMeasure (canonicalCutLaw b v T) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_canonicalCutConfiguration b).aemeasurable).2 inferInstance
  have hCG : G = ((fun p : Lift ↦ p.1.1.2) ⁻¹' P).indicator (1 : Lift → ℝ) := by
    ext p
    rfl
  rw [hCG, integral_indicator (measurable_fst.fst.snd hP)] at hEq
  unfold f at hEq
  rw [integral_indicator hP] at hEq
  change (∫ _p : Lift, (1 : ℝ) ∂(canonicalSubperiodLiftedMeasure b v T l hr).restrict
    ((fun p : Lift ↦ p.1.1.2) ⁻¹' P)) = (∫ _X : Configuration b, (1 : ℝ) ∂(canonicalCutLaw b v T).restrict P) at hEq
  simp only [integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul, mul_one] at hEq
  have hCount (X : Configuration b) : (localNumber A X : ℝ) = cutProbeCount b A X := by
    simp only [localNumber, cutProbeCount, cutFieldSum, localCellLabels, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : X i ∈ A <;> simp [hi]
  have hSet : P = {X | cutProbeCount b A X ≤ d} := by ext X; simp only [P, mem_ofPred_eq, hCount]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (hSet ▸ hEq)

section Shortage

variable {l r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)

local notation "D" => canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
local notation "short" => canonicalSubperiodShortTerminalMarks b D
local notation "loss" => canonicalSubperiodDiameterLoss b r radius regularity clearance anchorCap visitorCap
local notation "μ" => canonicalSubperiodLiftedMeasure b v T l hr

private theorem shortTerminalMarks_union_card {I : Type*} (S : Finset I)
    (A : I → Set (Torus b.side)) (hA : (↑S : Set I).PairwiseDisjoint A) (p : Lift) :
    (short (⋃ i ∈ S, A i) p).card = ∑ i ∈ S, (short (A i) p).card := by
  have hEq : short (⋃ i ∈ S, A i) p = S.biUnion (fun i ↦ short (A i) p) := by
    ext j
    simp only [canonicalSubperiodShortTerminalMarks, Finset.mem_filter, mem_localCellLabels,
      Finset.mem_biUnion, mem_iUnion]
    constructor
    · rintro ⟨⟨i, hi, hj⟩, hShort⟩
      exact ⟨i, hi, hj, hShort⟩
    · rintro ⟨i, hi, hj, hShort⟩
      exact ⟨⟨i, hi, hj⟩, hShort⟩
  rw [hEq, Finset.card_biUnion]
  intro i hi j hj hij
  apply Finset.disjoint_left.mpr
  intro a ha hb
  exact Set.disjoint_left.mp (hA hi hj hij)
    ((mem_localCellLabels _ _ _).mp (Finset.mem_filter.mp ha).1)
    ((mem_localCellLabels _ _ _).mp (Finset.mem_filter.mp hb).1)

/-- The actual lifted shortage is contained in a central-cut count
shortage and a large diameter loss on the same union. -/
theorem measure_canonicalSubperiod_liftedShortage_le_cut_add_diameter {I : Type*}
    (hl : 0 < l) (ht : l + r = T.val⁻¹ / 2) (hZ : 0 < interactionPartitionFunction b v T)
    (S : Finset I) (A : I → Set (Torus b.side)) (hA : (↑S : Set I).PairwiseDisjoint A)
    (hMeas : ∀ i ∈ S, MeasurableSet (A i)) (quota : I → ℝ) (lossCut countCut : ℝ)
    (hCount : (∑ i ∈ S, quota i) + lossCut ≤ countCut) :
    let U := ⋃ i ∈ S, A i
    μ {p | ∀ i ∈ S, ((short (A i) p).card : ℝ) ≤ quota i} ≤
      canonicalCutLaw b v T {X | cutProbeCount b U X ≤ countCut} +
        μ {p | lossCut ≤ (loss U p : ℝ)} := by
  intro U
  let E : Set Lift := {p | (localNumber U p.1.1.2 : ℝ) ≤ countCut}
  let F : Set Lift := {p | lossCut ≤ (loss U p : ℝ)}
  have hU : MeasurableSet U := S.measurableSet_biUnion hMeas
  calc
    _ ≤ μ (E ∪ F) := by
      apply measure_mono
      intro p hp
      by_cases hF : p ∈ F
      · exact Or.inr hF
      apply Or.inl
      have hShort : ((short U p).card : ℝ) ≤ ∑ i ∈ S, quota i := by
        rw [shortTerminalMarks_union_card b radius regularity clearance anchorCap visitorCap S A hA p, Nat.cast_sum]
        exact Finset.sum_le_sum hp
      have hLoss : (loss U p : ℝ) ≤ lossCut := le_of_lt (lt_of_not_ge hF)
      have hSubset : short U p ⊆ localCellLabels U p.1.1.2 := Finset.filter_subset _ _
      have hTotal : (loss U p : ℝ) + (short U p).card = localNumber U p.1.1.2 := by
        exact_mod_cast (show loss U p + (short U p).card = localNumber U p.1.1.2 by
          change (localCellLabels U p.1.1.2 \ short U p).card + (short U p).card =
            (localCellLabels U p.1.1.2).card
          simpa only [Finset.inter_eq_left.mpr hSubset, Finset.inter_comm] using
            Finset.card_sdiff_add_card_inter (localCellLabels U p.1.1.2) (short U p))
      change (localNumber U p.1.1.2 : ℝ) ≤ countCut
      linarith only [hTotal, hShort, hLoss, hCount]
    _ ≤ μ E + μ F := measure_union_le _ _
    _ = _ := by rw [show μ E = _ from measure_canonicalSubperiodLiftedMeasure_count_le_eq_cut b v T hl hr ht hZ hU countCut]

/-- The exponential estimate for joint physical cell shortage uses the
actual normalized cut Laplace bound and the actual half-path moment. -/
theorem measure_canonicalSubperiodSiteShortage_le_exp {m : ℕ} (hm : 0 < m)
    (hl : 0 < l) (ht : l + r = T.val⁻¹ / 2) (hZ : 0 < interactionPartitionFunction b v T)
    (hRadius : 0 ≤ radius) (hSide : radius / 8 < b.side.val / 2)
    (S : Finset (Child m)) (quota lossCut countCut B : ℝ)
    (hCount : (S.card : ℝ) * quota + lossCut ≤ countCut)
    {η : Torus b.side → ℝ} (hηm : Measurable η) (hη : ∀ x, η x ∈ Icc (0 : ℝ) 1)
    {z M : ℝ} (hz : 0 ≤ z) :
    let U := ⋃ i ∈ S, torusTrimmedMeshCell b.side i (1 / 4)
    (∀ x ∉ U, η x = 0) →
    (∫ X, Real.exp (-cutFieldSum b (fun x ↦ η x ^ 2) X) ∂canonicalCutLaw b v T) ≤ Real.exp (-B) →
    (∫⁻ γ, ENNReal.ofReal (Real.exp (z *
        ((canonicalHalfTestedLabels b (terminalSubperiodProjectedDiameterEvent b.side
          (subperiodCutTime l r hl hr) (radius / 8) U) γ).card : ℝ))) ∂canonicalHalfPathMeasure b v T) ≤
      ENNReal.ofReal (Real.exp M) →
    μ {p | ∀ i ∈ S, canonicalSubperiodSiteShortageFailure b r radius regularity clearance
      anchorCap visitorCap quota i p} ≤
      ENNReal.ofReal (Real.exp (countCut - B)) + 2 * ENNReal.ofReal (Real.exp (M - z * (lossCut / 2))) := by
  intro U hSupport hLaplace hMoment
  let A (i : Child m) := torusTrimmedMeshCell b.side i (1 / 4)
  have hMeas (i : Child m) : MeasurableSet (A i) := measurableSet_torusTrimmedMeshCell b.side i _
  have hU : MeasurableSet U := S.measurableSet_biUnion (fun i _ ↦ hMeas i)
  have hDisj : (↑S : Set (Child m)).PairwiseDisjoint A :=
    (pairwise_disjoint_torusTrimmedMeshCell b.side hm (by norm_num : (0 : ℝ) ≤ 1 / 4)).set_pairwise _
  have hEnlarge : {p | ∀ i ∈ S, canonicalSubperiodSiteShortageFailure b r radius regularity clearance
      anchorCap visitorCap quota i p} ⊆ {p | ∀ i ∈ S, ((short (A i) p).card : ℝ) ≤ quota} := by
    intro p hp i hi
    exact (show ((short (A i) p).card : ℝ) < quota from hp i hi).le
  refine (measure_mono hEnlarge).trans ((measure_canonicalSubperiod_liftedShortage_le_cut_add_diameter
    b v T hr radius regularity clearance anchorCap visitorCap hl ht hZ S A hDisj (fun i _ ↦ hMeas i)
    (fun _ ↦ quota) lossCut countCut (by simpa only [Finset.sum_const, nsmul_eq_mul] using hCount)).trans ?_)
  exact add_le_add (canonicalCutLaw_coldProbeCount_lowerTail b T v hZ hηm hη hSupport countCut B hLaplace)
    (measure_canonicalSubperiodDiameterLoss_le_exp b v T hl hr ht hRadius hSide regularity clearance
      anchorCap visitorCap hU lossCut hz hMoment)
/-- The finite physical mesh cells corresponding to valid witness coordinates. -/
def subperiodValidFineSiteImage {m : ℕ} (S : Finset GoodSiteWitness.Position)
    (hValid : ∀ i ∈ S, ∀ k, i k < m) : Finset (Child m) :=
  S.attach.image (fun i k ↦ ⟨i.val k, hValid i.val i.property k⟩)

theorem subperiodValidFineSiteImage_card {m : ℕ} (S : Finset GoodSiteWitness.Position)
    (hValid : ∀ i ∈ S, ∀ k, i k < m) : (subperiodValidFineSiteImage S hValid).card = S.card := by
  unfold subperiodValidFineSiteImage
  rw [Finset.card_image_of_injective, Finset.card_attach]
  intro i j h
  apply Subtype.ext
  funext k
  exact congrArg Fin.val (congrFun h k)

/-- Invalid witness coordinates have an empty joint event. Valid witnesses
can use the checked exponential estimate on their exact physical cells. -/
theorem measure_canonicalSubperiodFineShortage_le_of_physicalCellBound
    {m : ℕ} (S : Finset GoodSiteWitness.Position) (quota : ℝ) (pTest : ℝ≥0∞)
    (hPhysical : ∀ hValid : ∀ i ∈ S, ∀ k, i k < m,
      μ {p | ∀ i ∈ subperiodValidFineSiteImage S hValid,
        canonicalSubperiodSiteShortageFailure b r radius regularity clearance anchorCap visitorCap quota i p} ≤
        pTest ^ (subperiodValidFineSiteImage S hValid).card) :
    μ {p | ∀ i ∈ S, subperiodFineSiteTest (m := m)
      (canonicalSubperiodSiteShortageFailure b r radius regularity clearance anchorCap visitorCap quota) p i} ≤
      pTest ^ S.card := by
  let test : Child m → Lift → Prop := canonicalSubperiodSiteShortageFailure b r radius regularity clearance anchorCap visitorCap quota
  by_cases hValid : ∀ i ∈ S, ∀ k, i k < m
  · have hSet : {p : Lift | ∀ i ∈ S, subperiodFineSiteTest (m := m) test p i} =
        {p | ∀ i ∈ subperiodValidFineSiteImage S hValid, test i p} := by
      ext p
      constructor
      · intro hp i hi
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨_, hj⟩ := hp j.val j.property
        exact hj
      · intro hp i hi
        refine ⟨hValid i hi, hp _ ?_⟩
        exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩
    change μ {p | ∀ i ∈ S, subperiodFineSiteTest (m := m) test p i} ≤ _
    rw [hSet, ← subperiodValidFineSiteImage_card S hValid]
    exact hPhysical hValid
  · have hSet : {p : Lift | ∀ i ∈ S, subperiodFineSiteTest (m := m) test p i} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hValid (fun i hi ↦ (hp i hi).1)
    change μ {p | ∀ i ∈ S, subperiodFineSiteTest (m := m) test p i} ≤ _
    rw [hSet, measure_empty]
    exact zero_le
end Shortage

end
end BoseEinstein




