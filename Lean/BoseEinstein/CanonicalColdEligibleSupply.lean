import BoseEinstein.CanonicalMarkedColdArcLaw
import BoseEinstein.ColdCutProbeGradient
import BoseEinstein.ColdCutProbePressure
import BoseEinstein.OpenArmLiftedDiameterProjection

/-! # Short-diameter eligible labels at a cold canonical cut -/

namespace BoseEinstein

open Classical Filter MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal

open private canonicalLoopBranch measurable_canonicalLoopBranch map_canonicalLoopMeasure_branchSample
  from BoseEinstein.CanonicalVacancyHalves

noncomputable section

/-- In the subperiod regime every label of the central cut is eligible. -/
def canonicalColdCutLabels (b : Box) (A : Set (Torus b.side)) (p : CanonicalLoopSample b) :
    Finset (Fin b.particles) :=
  Finset.univ.filter fun i ↦ canonicalCutConfiguration b p i ∈ A

theorem canonicalColdCutLabels_card_eq_probeCount (b : Box) (A : Set (Torus b.side))
    (p : CanonicalLoopSample b) :
    ((canonicalColdCutLabels b A p).card : ℝ) = cutProbeCount b A (canonicalCutConfiguration b p) := by
  simp only [canonicalColdCutLabels, cutProbeCount, cutFieldSum, Finset.card_filter, Nat.cast_sum,
    Set.indicator]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all

variable (b : Box) (T : Temperature) (s : ℝ) (hs : 0 < s) (hShort : s < T.val⁻¹ / 2)

private def coldLiftPosition (j : Bool) (i : Fin b.particles) (u : Time) (p : CanonicalLoopSample b) :
    Fin 3 → ℝ :=
  fun d ↦ canonicalMarkedColdArmLift b T s hs hShort j (p, fun _ ↦ true) i d u

/-- The lifted diameter test uses all pairs of positions on the actual
subperiod window, including pairs on opposite sides of the central cut. -/
def canonicalColdDiameterFail (R : ℝ) (i : Fin b.particles) (p : CanonicalLoopSample b) : Prop :=
  ∃ j k : Bool, ∃ u w : Time,
    R < openArmLiftedNorm
      (coldLiftPosition b T s hs hShort j i u p - coldLiftPosition b T s hs hShort k i w p)

/-- Eligible labels in the physical region whose full window exceeds the lifted diameter cutoff. -/
def canonicalColdLargeDiameterLabels (A : Set (Torus b.side)) (R : ℝ) (p : CanonicalLoopSample b) :
    Finset (Fin b.particles) :=
  (canonicalColdCutLabels b A p).filter (fun i ↦ canonicalColdDiameterFail b T s hs hShort R i p)

/-- Eligible labels in the physical region whose full window has lifted diameter at most the cutoff. -/
def canonicalColdShortDiameterEligibleLabels (A : Set (Torus b.side)) (R : ℝ)
    (p : CanonicalLoopSample b) : Finset (Fin b.particles) :=
  (canonicalColdCutLabels b A p).filter (fun i ↦ ¬canonicalColdDiameterFail b T s hs hShort R i p)

theorem canonicalColdCutLabels_card_eq_short_add_large (A : Set (Torus b.side)) (R : ℝ)
    (p : CanonicalLoopSample b) :
    (canonicalColdCutLabels b A p).card =
      (canonicalColdShortDiameterEligibleLabels b T s hs hShort A R p).card +
        (canonicalColdLargeDiameterLabels b T s hs hShort A R p).card := by
  rw [canonicalColdShortDiameterEligibleLabels, canonicalColdLargeDiameterLabels, add_comm]
  exact (Finset.card_filter_add_card_filter_not _).symm

/-- A central-cut label can contribute to at most one member of a disjoint site family. -/
theorem canonicalColdShortDiameterEligible_union_card {I : Type*} (S : Finset I)
    (A : I → Set (Torus b.side)) (hA : (↑S : Set I).PairwiseDisjoint A) (R : ℝ)
    (p : CanonicalLoopSample b) :
    (canonicalColdShortDiameterEligibleLabels b T s hs hShort (⋃ i ∈ S, A i) R p).card =
      ∑ i ∈ S, (canonicalColdShortDiameterEligibleLabels b T s hs hShort (A i) R p).card := by
  have hUnion : canonicalColdShortDiameterEligibleLabels b T s hs hShort (⋃ i ∈ S, A i) R p =
      S.biUnion (fun i ↦ canonicalColdShortDiameterEligibleLabels b T s hs hShort (A i) R p) := by
    ext x
    simp only [canonicalColdShortDiameterEligibleLabels, canonicalColdCutLabels, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_biUnion, mem_iUnion]
    constructor
    · rintro ⟨⟨i, hi, hx⟩, hR⟩
      exact ⟨i, hi, hx, hR⟩
    · rintro ⟨i, hi, hx, hR⟩
      exact ⟨⟨i, hi, hx⟩, hR⟩
  rw [hUnion]
  apply Finset.card_biUnion
  intro i hi j hj hij
  apply Finset.disjoint_left.mpr
  intro x hxi hxj
  exact Set.disjoint_left.mp (hA hi hj hij)
    (Finset.mem_filter.mp (Finset.mem_filter.mp hxi).1).2
    (Finset.mem_filter.mp (Finset.mem_filter.mp hxj).1).2

/-- Subtract large-diameter physical labels from the eligible population on
one union of site regions. Each label is counted once at the common cut. -/
theorem canonicalLoop_measure_jointColdShortDiameterEligible_le {I : Type*} (v : Interaction)
    (S : Finset I) (A : I → Set (Torus b.side)) (hA : (↑S : Set I).PairwiseDisjoint A)
    (R : ℝ) (u : I → ℝ) (k m : ℝ) (hu : (∑ i ∈ S, u i) + k ≤ m) :
    canonicalLoopMeasure b v T {p | ∀ i ∈ S,
        ((canonicalColdShortDiameterEligibleLabels b T s hs hShort (A i) R p).card : ℝ) ≤ u i} ≤
      canonicalCutLaw b v T {X | cutProbeCount b (⋃ i ∈ S, A i) X ≤ m} +
      canonicalLoopMeasure b v T {p | k ≤
        ((canonicalColdLargeDiameterLabels b T s hs hShort (⋃ i ∈ S, A i) R p).card : ℝ)} := by
  let U := ⋃ i ∈ S, A i
  let E : Set (Configuration b) := {X | cutProbeCount b U X ≤ m}
  let G : Set (CanonicalLoopSample b) := {p | k ≤
    ((canonicalColdLargeDiameterLabels b T s hs hShort U R p).card : ℝ)}
  let μ := canonicalLoopMeasure b v T
  calc
    _ ≤ μ ((canonicalCutConfiguration b ⁻¹' E) ∪ G) := by
      apply measure_mono
      intro p hp
      by_cases hG : p ∈ G
      · exact Or.inr hG
      apply Or.inl
      have hShortCount :
          ((canonicalColdShortDiameterEligibleLabels b T s hs hShort U R p).card : ℝ) ≤
            ∑ i ∈ S, u i := by
        rw [canonicalColdShortDiameterEligible_union_card b T s hs hShort S A hA, Nat.cast_sum]
        exact Finset.sum_le_sum hp
      have hLargeCount : ((canonicalColdLargeDiameterLabels b T s hs hShort U R p).card : ℝ) ≤ k :=
        (lt_of_not_ge hG).le
      change cutProbeCount b U (canonicalCutConfiguration b p) ≤ m
      rw [← canonicalColdCutLabels_card_eq_probeCount, canonicalColdCutLabels_card_eq_short_add_large
        b T s hs hShort U R p, Nat.cast_add]
      exact (add_le_add hShortCount hLargeCount).trans hu
    _ ≤ μ (canonicalCutConfiguration b ⁻¹' E) + μ G := measure_union_le _ _
    _ ≤ _ := add_le_add (Measure.le_map_apply (measurable_canonicalCutConfiguration b).aemeasurable E) le_rfl

private theorem measure_exp_score_ge_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : Ω → ℝ} (hf : Measurable f) {x M : ℝ}
    (hMoment : (∫⁻ p, ENNReal.ofReal (Real.exp (f p)) ∂μ) ≤ ENNReal.ofReal (Real.exp M)) :
    μ {p | x ≤ f p} ≤ ENNReal.ofReal (Real.exp (M - x)) := by
  have hx := Real.exp_pos x
  have hEvent : {p | x ≤ f p} = {p | ENNReal.ofReal (Real.exp x) ≤ ENNReal.ofReal (Real.exp (f p))} := by
    ext p
    exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos (f p)).le).trans Real.exp_le_exp |>.symm
  rw [hEvent]
  refine (meas_ge_le_lintegral_div hf.exp.ennreal_ofReal.aemeasurable
    (ENNReal.ofReal_pos.mpr hx).ne' ENNReal.ofReal_ne_top).trans ?_
  rw [Real.exp_sub, ENNReal.ofReal_div_of_pos hx]
  simp only [div_eq_mul_inv]
  exact mul_le_mul' hMoment le_rfl

/-- The Laplace bound for a soft probe supported by the physical site union
also controls the shortage of actual central-cut labels in that union. -/
theorem canonicalCutLaw_coldProbeCount_lowerTail (v : Interaction)
    (hZ : 0 < interactionPartitionFunction b v T) {A : Set (Torus b.side)}
    {η : Torus b.side → ℝ} (hm : Measurable η) (hη : ∀ x, η x ∈ Icc (0 : ℝ) 1)
    (hSupport : ∀ x ∉ A, η x = 0) (m B : ℝ)
    (hLaplace : (∫ X, Real.exp (-cutFieldSum b (fun x ↦ η x ^ 2) X) ∂canonicalCutLaw b v T)
      ≤ Real.exp (-B)) :
    canonicalCutLaw b v T {X | cutProbeCount b A X ≤ m} ≤ ENNReal.ofReal (Real.exp (m - B)) := by
  let μ := canonicalCutLaw b v T
  let _ : IsProbabilityMeasure (canonicalLoopMeasure b v T) := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (measurable_canonicalCutConfiguration b).aemeasurable).mpr inferInstance
  let f (X : Configuration b) := -cutFieldSum b (fun x ↦ η x ^ 2) X
  have hf : Measurable f := (measurable_cutFieldSum b (hm.pow_const 2)).neg
  have hInt : Integrable (fun X ↦ Real.exp (f X)) μ := by
    apply memLp_one_iff_integrable.mp
    refine MemLp.of_bound hf.exp.aestronglyMeasurable 1 (Eventually.of_forall fun X ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (Finset.sum_nonneg (fun i _ ↦ sq_nonneg (η (X i))))
  have hMoment : (∫⁻ X, ENNReal.ofReal (Real.exp (f X)) ∂μ) ≤ ENNReal.ofReal (Real.exp (-B)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hLaplace
  calc
    _ ≤ μ {X | -m ≤ f X} := by
      apply measure_mono
      intro X hX
      have hCount := (coldProbeSq_between_indicators b (inner := ∅) (outer := A)
        (fun x ↦ (hη x).1) (fun x ↦ (hη x).2) hSupport (by simp) X).2
      exact neg_le_neg (hCount.trans hX)
    _ ≤ _ := (measure_exp_score_ge_le μ hf hMoment).trans_eq (by rw [show -B - -m = m - B by ring])

/-- The cold pressure estimate yields the lower tail for the physical
population of the region supporting the squared cutoff. -/
theorem canonicalCutLaw_coldProbeCount_lowerTail_of_pressure (v : Interaction)
    (hZ : 0 < interactionPartitionFunction b v T) {A : Set (Torus b.side)}
    {η : Torus b.side → ℝ} (hm : Measurable η) (hη : ∀ x, η x ∈ Icc (0 : ℝ) 1)
    (hSupport : ∀ x ∉ A, η x = 0) (m : ℝ)
    {barrier excess field gradientCost meanBound : ℝ} (hCost : 0 < field + gradientCost)
    (hTemp : T.val * meanBound ≤ barrier / 2) :
    let μ := canonicalCutLaw b v T
    let S := cutFieldSum b (fun x ↦ η x ^ 2)
    let Zcut := staticFieldPartitionRatio μ S (-1)
    let M := staticFieldTiltedMean μ S (-1)
    (∫ X, S X ∂μ) ≤ meanBound →
    barrier ≤ -canonicalStaticFieldPressure b v T (fun x ↦ η x ^ 2) (-field) →
    -canonicalStaticFieldPressure b v T (fun x ↦ η x ^ 2) (-field) ≤ excess + field * M →
    excess ≤ -T.val * Real.log Zcut + gradientCost * M →
    μ {X | cutProbeCount b A X ≤ m} ≤
      ENNReal.ofReal (Real.exp (m - barrier / (2 * (field + gradientCost)))) := by
  intro μ S Zcut M hMean hBarrier hStatic hTilt
  have hLaplace := canonicalColdCut_laplace_le b v T hZ hm hη hCost hTemp hMean hBarrier hStatic hTilt
  apply canonicalCutLaw_coldProbeCount_lowerTail b T v hZ hm hη hSupport
  simpa [staticFieldPartitionRatio] using hLaplace

private def coldHalfIncrements (j : Bool) (i : Fin b.particles) (p : CanonicalLoopSample b) : EuclideanPath :=
  liftedHalfIncrements b (T.val⁻¹ / 2) (branchToBridgeSample b (canonicalLoopBranch b j p)) i

private theorem measurable_coldHalfIncrements (j : Bool) (i : Fin b.particles) :
    Measurable (coldHalfIncrements b T j i) :=
  (measurable_pi_apply i).comp ((measurable_liftedHalfIncrements b (T.val⁻¹ / 2)).comp
    ((measurable_branchToBridgeSample b).comp (measurable_canonicalLoopBranch b j)))

private theorem coldLiftPosition_eq_add (j : Bool) (i : Fin b.particles) (u : Time) (p : CanonicalLoopSample b) :
    coldLiftPosition b T s hs hShort j i u p = liftConfiguration b (canonicalCutConfiguration b p) i +
      (fun d ↦ coldHalfIncrements b T j i p d (prefixTime (canonicalColdArmClock T s hs hShort) u)) := by
  funext d
  cases j <;> rfl

theorem measurableSet_canonicalColdDiameterFail (R : ℝ) (i : Fin b.particles) :
    MeasurableSet {p | canonicalColdDiameterFail b T s hs hShort R i p} := by
  let V := Bool → EuclideanPath
  let C := prefixTime (canonicalColdArmClock T s hs hShort)
  let G (p : CanonicalLoopSample b) (j : Bool) := coldHalfIncrements b T j i p
  let E (j : Bool) (u : Time) (a : V) : Fin 3 → ℝ := fun d ↦ a j d (C u)
  have hE (j : Bool) (u : Time) : Continuous (E j u) :=
    continuous_pi fun d ↦ (continuous_eval_const (C u)).comp ((continuous_apply d).comp (continuous_apply j))
  let F : Set V := ⋃ j : Bool, ⋃ k : Bool, ⋃ u : Time, ⋃ w : Time,
    {a | R < openArmLiftedNorm (E j u a - E k w a)}
  have hF : IsOpen F := isOpen_iUnion fun j ↦ isOpen_iUnion fun k ↦ isOpen_iUnion fun u ↦ isOpen_iUnion fun w ↦
    isOpen_lt continuous_const (continuous_openArmLiftedNorm.comp ((hE j u).sub (hE k w)))
  have hG : Measurable G := Measurable.of_eval fun j ↦ measurable_coldHalfIncrements b T j i
  convert hG hF.measurableSet using 1
  ext p
  simp only [canonicalColdDiameterFail, coldLiftPosition_eq_add, add_sub_add_left_eq_sub, F, E, G,
    mem_iUnion, mem_preimage]
  rfl

private theorem coldLiftPosition_zero_ae (v : Interaction) (j : Bool) :
    ∀ᵐ p ∂canonicalLoopMeasure b v T, ∀ i : Fin b.particles,
      coldLiftPosition b T s hs hShort j i 0 p = liftConfiguration b (canonicalCutConfiguration b p) i := by
  let F := branchToBridgeSample b ∘ canonicalLoopBranch b j
  have hF : MeasurePreserving F (canonicalLoopMeasure b v T) (canonicalHalfMeasure b v T) :=
    ⟨(measurable_branchToBridgeSample b).comp (measurable_canonicalLoopBranch b j),
      map_canonicalLoopMeasure_branchSample b v T j⟩
  filter_upwards [hF.quasiMeasurePreserving.ae (liftedHalfIncrements_zero_ae b v T)] with p hp
  intro i
  rw [coldLiftPosition_eq_add, show prefixTime (canonicalColdArmClock T s hs hShort) 0 = 0 by
    apply Subtype.ext
    simp [prefixTime]]
  ext d
  change _ + liftedHalfIncrements b (T.val⁻¹ / 2) (F p) i d 0 = _
  exact (congrArg (_ + ·) (hp i d)).trans (add_zero _)

private def coldOutwardPath (j : Bool) (p : CanonicalLoopSample b) : ConfigurationPath b.particles b.side :=
  canonicalMarkedColdArm b T s hs hShort j (p, fun _ ↦ true)

private theorem coldLiftPosition_project (j : Bool) (i : Fin b.particles) (u : Time)
    (p : CanonicalLoopSample b) :
    localTorusPositionProject b.side (coldLiftPosition b T s hs hShort j i u p) =
      coldOutwardPath b T s hs hShort j p u i := by
  funext d
  exact isPathLift_canonicalMarkedColdArmLift b T s hs hShort j (p, fun _ ↦ true) i d u

private theorem coldOutwardPath_zero_ae (v : Interaction) (j : Bool) :
    ∀ᵐ p ∂canonicalLoopMeasure b v T, coldOutwardPath b T s hs hShort j p 0 = canonicalCutConfiguration b p := by
  filter_upwards [canonicalLoopHalfPath_endpoints_ae b v T j] with p hp
  change canonicalLoopHalfPath b T j p (prefixTime (canonicalColdArmClock T s hs hShort) 0) =
    canonicalCutConfiguration b p
  rw [show prefixTime (canonicalColdArmClock T s hs hShort) 0 = 0 by
    apply Subtype.ext
    simp [prefixTime]]
  exact congrArg Prod.fst hp

private theorem coldLiftedNorm_sub_le (x y z : Fin 3 → ℝ) :
    openArmLiftedNorm (x - y) ≤ openArmLiftedNorm (x - z) + openArmLiftedNorm (y - z) := by
  change ‖(WithLp.toLp 2 (x - y) : EuclideanSpace ℝ (Fin 3))‖ ≤
      ‖(WithLp.toLp 2 (x - z) : EuclideanSpace ℝ (Fin 3))‖ + ‖(WithLp.toLp 2 (y - z) : EuclideanSpace ℝ (Fin 3))‖
  rw [show (WithLp.toLp 2 (x - y) : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 (x - z) - WithLp.toLp 2 (y - z) by
    ext d
    change x d - y d = (x d - z d) - (y d - z d)
    ring]
  exact norm_sub_le _ _

/-- A one-sided arc test with its starting point in the physical site union. -/
def coldOutwardDiameterTest (A : Set (Torus b.side)) (R : ℝ) : Set (ConfigurationPath 1 b.side) :=
  {γ | γ 0 0 ∈ A ∧ γ ∈ openArmProjectedDiameterFail b.side R}

theorem measurableSet_coldOutwardDiameterTest {A : Set (Torus b.side)} (hA : MeasurableSet A) (R : ℝ) :
    MeasurableSet (coldOutwardDiameterTest b A R) :=
  (((continuous_apply (0 : Fin 1)).comp (continuous_eval_const (0 : Time))).measurable hA).inter
    (measurableSet_openArmProjectedDiameterFail b.side R)

/-- Each centered window of lifted diameter greater than `R` has an outward
short arc of projected diameter greater than `R / 2`, provided that this
threshold is below half the side length. -/
private theorem coldLargeDiameterLabels_card_le_outward_ae (v : Interaction) (A : Set (Torus b.side))
    {R : ℝ} (hR : 0 ≤ R) (hSide : R / 2 < b.side.val / 2) :
    ∀ᵐ p ∂canonicalLoopMeasure b v T,
      (canonicalColdLargeDiameterLabels b T s hs hShort A R p).card ≤
        (canonicalHalfTestedLabels b (coldOutwardDiameterTest b A (R / 2))
          (coldOutwardPath b T s hs hShort false p)).card +
        (canonicalHalfTestedLabels b (coldOutwardDiameterTest b A (R / 2))
          (coldOutwardPath b T s hs hShort true p)).card := by
  filter_upwards [coldLiftPosition_zero_ae b T s hs hShort v false, coldLiftPosition_zero_ae b T s hs hShort v true,
    coldOutwardPath_zero_ae b T s hs hShort v false, coldOutwardPath_zero_ae b T s hs hShort v true] with
    p hStart₀ hStart₁ hPos₀ hPos₁
  let C (j : Bool) := canonicalHalfTestedLabels b (coldOutwardDiameterTest b A (R / 2))
    (coldOutwardPath b T s hs hShort j p)
  let Y := liftConfiguration b (canonicalCutConfiguration b p)
  have hStart (j : Bool) (i : Fin b.particles) : coldLiftPosition b T s hs hShort j i 0 p = Y i := by
    cases j
    · exact hStart₀ i
    · exact hStart₁ i
  have hPos (j : Bool) : coldOutwardPath b T s hs hShort j p 0 = canonicalCutConfiguration b p := by
    cases j
    · exact hPos₀
    · exact hPos₁
  refine (Finset.card_le_card (t := C false ∪ C true) ?_).trans (Finset.card_union_le (C false) (C true))
  intro i hi
  have hA : canonicalCutConfiguration b p i ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  have hDetect (j : Bool) (u : Time)
      (hExcursion : R / 2 < openArmLiftedNorm (coldLiftPosition b T s hs hShort j i u p - Y i)) : i ∈ C j := by
    let γ : C(Time, Fin 3 → ℝ) :=
      ⟨fun w ↦ coldLiftPosition b T s hs hShort j i w p,
        continuous_pi fun d ↦ (canonicalMarkedColdArmLift b T s hs hShort j (p, fun _ ↦ true) i d).continuous⟩
    have hγ : R / 2 < openArmLiftedNorm (γ u - γ 0) := by
      change R / 2 < openArmLiftedNorm
        (coldLiftPosition b T s hs hShort j i u p - coldLiftPosition b T s hs hShort j i 0 p)
      rwa [hStart]
    obtain ⟨w, hw⟩ := exists_torusDistance_gt_of_liftedDistance_gt b.side (by positivity) hSide γ hγ
    change R / 2 < torusDistance b.side
      (localTorusPositionProject b.side (coldLiftPosition b T s hs hShort j i w p))
      (localTorusPositionProject b.side (coldLiftPosition b T s hs hShort j i 0 p)) at hw
    rw [coldLiftPosition_project, coldLiftPosition_project] at hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change coldOutwardPath b T s hs hShort j p 0 i ∈ A ∧ _
    exact ⟨(congrFun (hPos j) i).symm ▸ hA, ⟨w, 0, hw⟩⟩
  obtain ⟨j, k, u, w, h⟩ := (Finset.mem_filter.mp hi).2
  have hSplit :
      R / 2 < openArmLiftedNorm (coldLiftPosition b T s hs hShort j i u p - Y i) ∨
      R / 2 < openArmLiftedNorm (coldLiftPosition b T s hs hShort k i w p - Y i) := by
    by_contra! hSmall
    linarith only [h, hSmall.1, hSmall.2,
      coldLiftedNorm_sub_le (coldLiftPosition b T s hs hShort j i u p)
        (coldLiftPosition b T s hs hShort k i w p) (Y i)]
  rcases hSplit with hj | hk
  · cases j
    · exact Finset.mem_union_left _ (hDetect false u hj)
    · exact Finset.mem_union_right _ (hDetect true u hj)
  · cases k
    · exact Finset.mem_union_left _ (hDetect false w hk)
    · exact Finset.mem_union_right _ (hDetect true w hk)

private theorem map_canonicalLoopMeasure_coldOutwardPath (a : {a : ℝ // 0 < a}) (j : Bool) :
    (canonicalLoopMeasure b (.hardSphere a) T).map (coldOutwardPath b T s hs hShort j) =
      (freePathLaw b.particles b.side s).withDensity (canonicalColdArcDensity b a T s) := by
  let P := configurationPrefix b.particles b.side (canonicalColdArmClock T s hs hShort)
  have hP := (configurationPrefix_continuous b.particles b.side (canonicalColdArmClock T s hs hShort)).measurable
  let h := measurePreserving_canonicalLoopHalfPath b (.hardSphere a) T j
  change ((canonicalLoopMeasure b (.hardSphere a) T).map (P ∘ canonicalLoopHalfPath b T j)) = _
  rw [← Measure.map_map hP h.measurable, h.map_eq]
  exact map_canonicalHalfPathMeasure_coldPrefix_eq_withDensity b a T s hs hShort

/-- One weighted short-arc moment controls the actual count of centered
windows failing the lifted diameter cutoff. The two outward marginals
both have the exact interacting canonical short-arc law. -/
theorem canonicalLoop_measure_coldLargeDiameter_le (a : {a : ℝ // 0 < a})
    {A : Set (Torus b.side)} (hA : MeasurableSet A) {R : ℝ} (hR : 0 ≤ R)
    (hSide : R / 2 < b.side.val / 2) (k : ℝ) {z M : ℝ} (hz : 0 ≤ z)
    (hMoment : (∫⁻ ω, ENNReal.ofReal (Real.exp (z *
        ((canonicalHalfTestedLabels b (coldOutwardDiameterTest b A (R / 2)) ω).card : ℝ)))
        ∂(freePathLaw b.particles b.side s).withDensity (canonicalColdArcDensity b a T s)) ≤
      ENNReal.ofReal (Real.exp M)) :
    canonicalLoopMeasure b (.hardSphere a) T {p | k ≤
      ((canonicalColdLargeDiameterLabels b T s hs hShort A R p).card : ℝ)} ≤
      2 * ENNReal.ofReal (Real.exp (M - z * (k / 2))) := by
  let μ := canonicalLoopMeasure b (.hardSphere a) T
  let C (ω : ConfigurationPath b.particles b.side) :=
    ((canonicalHalfTestedLabels b (coldOutwardDiameterTest b A (R / 2)) ω).card : ℝ)
  let F (j : Bool) (p : CanonicalLoopSample b) := C (coldOutwardPath b T s hs hShort j p)
  let G (j : Bool) : Set (CanonicalLoopSample b) := {p | k / 2 ≤ F j p}
  have hC : Measurable C := (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
    (measurable_card_canonicalHalfTestedLabels b (measurableSet_coldOutwardDiameterTest b hA (R / 2)))
  have hTail (j : Bool) : μ (G j) ≤ ENNReal.ofReal (Real.exp (M - z * (k / 2))) := by
    have hP : Measurable (coldOutwardPath b T s hs hShort j) :=
      (measurable_canonicalMarkedColdArm b T s hs hShort j).comp (measurable_id.prodMk measurable_const)
    let f (p : CanonicalLoopSample b) := z * F j p
    have hf : Measurable f := (hC.comp hP).const_mul z
    have hM : (∫⁻ p, ENNReal.ofReal (Real.exp (f p)) ∂μ) ≤ ENNReal.ofReal (Real.exp M) := by
      change (∫⁻ p, ENNReal.ofReal (Real.exp (z * C (coldOutwardPath b T s hs hShort j p))) ∂μ) ≤ _
      rw [← lintegral_map ((hC.const_mul z).exp.ennreal_ofReal) hP,
        map_canonicalLoopMeasure_coldOutwardPath]
      exact hMoment
    exact (measure_mono (t := {p | z * (k / 2) ≤ f p}) (fun p hp ↦
      mul_le_mul_of_nonneg_left (show k / 2 ≤ F j p from hp) hz)).trans (measure_exp_score_ge_le μ hf hM)
  calc
    _ ≤ μ (G false ∪ G true) := measure_mono_ae (by
      filter_upwards [coldLargeDiameterLabels_card_le_outward_ae b T s hs hShort (.hardSphere a) A hR hSide]
        with p hp hLarge
      have hSum : k ≤ F false p + F true p := by
        refine (show k ≤ ((canonicalColdLargeDiameterLabels b T s hs hShort A R p).card : ℝ) from hLarge).trans ?_
        dsimp only [F, C]
        exact_mod_cast hp
      by_contra! h
      change p ∉ G false ∪ G true at h
      have h₀ : F false p < k / 2 := lt_of_not_ge (fun h₀ ↦ h (Or.inl h₀))
      have h₁ : F true p < k / 2 := lt_of_not_ge (fun h₁ ↦ h (Or.inr h₁))
      linarith only [hSum, h₀, h₁])
    _ ≤ μ (G false) + μ (G true) := measure_union_le _ _
    _ ≤ _ := by rw [two_mul]; exact add_le_add (hTail false) (hTail true)

/-- The cold joint shortage bound on a finite disjoint family of physical
sites. The central-cut Laplace estimate supplies eligible labels and one
weighted short-arc moment bounds the labels removed by the lifted cutoff. -/
theorem canonicalLoop_measure_jointColdShortDiameterEligible_le_exp {I : Type*}
    (a : {a : ℝ // 0 < a}) (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    (S : Finset I) (A : I → Set (Torus b.side)) (hA : (↑S : Set I).PairwiseDisjoint A)
    (hMeas : ∀ i ∈ S, MeasurableSet (A i)) {R : ℝ} (hR : 0 ≤ R) (hSide : R / 2 < b.side.val / 2)
    (u : I → ℝ) (k m B : ℝ) (hu : (∑ i ∈ S, u i) + k ≤ m)
    {η : Torus b.side → ℝ} (hm : Measurable η) (hη : ∀ x, η x ∈ Icc (0 : ℝ) 1)
    (hSupport : ∀ x ∉ ⋃ i ∈ S, A i, η x = 0)
    (hLaplace : (∫ X, Real.exp (-cutFieldSum b (fun x ↦ η x ^ 2) X)
      ∂canonicalCutLaw b (.hardSphere a) T) ≤ Real.exp (-B))
    {z M : ℝ} (hz : 0 ≤ z)
    (hMoment : (∫⁻ ω, ENNReal.ofReal (Real.exp (z *
        ((canonicalHalfTestedLabels b (coldOutwardDiameterTest b (⋃ i ∈ S, A i) (R / 2)) ω).card : ℝ)))
        ∂(freePathLaw b.particles b.side s).withDensity (canonicalColdArcDensity b a T s)) ≤
      ENNReal.ofReal (Real.exp M)) :
    canonicalLoopMeasure b (.hardSphere a) T {p | ∀ i ∈ S,
        ((canonicalColdShortDiameterEligibleLabels b T s hs hShort (A i) R p).card : ℝ) ≤ u i} ≤
      ENNReal.ofReal (Real.exp (m - B)) + 2 * ENNReal.ofReal (Real.exp (M - z * (k / 2))) :=
  (canonicalLoop_measure_jointColdShortDiameterEligible_le b T s hs hShort (.hardSphere a) S A hA R u k m hu).trans
    (add_le_add (canonicalCutLaw_coldProbeCount_lowerTail b T (.hardSphere a) hZ hm hη hSupport m B hLaplace)
      (canonicalLoop_measure_coldLargeDiameter_le b T s hs hShort a (S.measurableSet_biUnion hMeas) hR hSide
        k hz hMoment))

end
end BoseEinstein
