import BoseEinstein.OpenArmPairWeightAggregation

/-! # Oriented comparisons of two whole paths -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- Interchanging the two trajectories carries hard slices and the soft
clock by the same transposition. The periodized potential is even. -/
theorem openArmCanonicalPairWeight_swap (L : SideLength) (interaction : Interaction)
    (overlap : ℤ → Set (Time × Time)) (phase : Measure (Time × Time))
    (γ δ : ConfigurationPath 1 L) :
    openArmCanonicalPairWeight L interaction (fun n ↦ Prod.swap '' overlap n)
        (phase.map Prod.swap) (δ, γ) = openArmCanonicalPairWeight L interaction overlap phase (γ, δ) := by
  classical
  cases interaction with
  | bounded w =>
    simp only [openArmCanonicalPairWeight]
    congr 2
    unfold openArmCanonicalSoftAction
    have hf : Measurable (fun p : Time × Time ↦ w.periodize L (δ p.1 0 - γ p.2 0)) :=
      (w.measurable_periodize L).comp
        ((((continuous_apply 0).comp δ.continuous).measurable.comp measurable_fst).sub
          (((continuous_apply 0).comp γ.continuous).measurable.comp measurable_snd))
    rw [integral_map measurable_swap.aemeasurable hf.aestronglyMeasurable]
    apply integral_congr_ae
    exact ae_of_all _ fun p ↦ by
      change w.periodize L (δ p.2 0 - γ p.1 0) = w.periodize L (γ p.1 0 - δ p.2 0)
      rw [← neg_sub, w.periodize_neg]
  | hardSphere r =>
    have hContact : (δ, γ) ∈ openArmCanonicalContact L (fun n ↦ Prod.swap '' overlap n) r.val ↔
        (γ, δ) ∈ openArmCanonicalContact L overlap r.val := by
      constructor
      · rintro ⟨n, _, ⟨p, hp, rfl⟩, hd⟩
        exact ⟨n, p, hp, (torusDistance_comm L _ _ ▸ hd)⟩
      · rintro ⟨n, p, hp, hd⟩
        exact ⟨n, p.swap, mem_image_of_mem _ hp, (torusDistance_comm L _ _ ▸ hd)⟩
    change (openArmCanonicalContact L (fun n ↦ Prod.swap '' overlap n) r.val)ᶜ.indicator
      (fun _ ↦ (1 : ℝ)) (δ, γ) =
        (openArmCanonicalContact L overlap r.val)ᶜ.indicator (fun _ ↦ (1 : ℝ)) (γ, δ)
    simp only [indicator_apply, mem_compl_iff, hContact]

/-- An elementary factor's clocks in its two whole paths. When `swapped`
holds, the original first path is the second of the oriented whole pair.
The continuous clocks may run backwards. -/
structure OpenArmOrientedComparison where
  times : OpenArmComparisonTimes
  firstClock : C(Time, Time)
  secondClock : C(Time, Time)
  swapped : Bool
  finite_phase : IsFiniteMeasure times.phase

namespace OpenArmOrientedComparison

variable (c : OpenArmOrientedComparison)

def clockPair : Time × Time → Time × Time :=
  if c.swapped then Prod.swap ∘ openArmReindexClockPair c.firstClock c.secondClock
  else openArmReindexClockPair c.firstClock c.secondClock

theorem continuous_clockPair : Continuous c.clockPair := by
  have hBase : Continuous (openArmReindexClockPair c.firstClock c.secondClock) :=
    (c.firstClock.continuous.comp continuous_fst).prodMk (c.secondClock.continuous.comp continuous_snd)
  unfold clockPair
  split_ifs
  · exact continuous_swap.comp hBase
  · exact hBase

def firstPath {L : SideLength} (γ δ : ConfigurationPath 1 L) : ConfigurationPath 1 L :=
  (if c.swapped then δ else γ).comp c.firstClock

def secondPath {L : SideLength} (γ δ : ConfigurationPath 1 L) : ConfigurationPath 1 L :=
  (if c.swapped then γ else δ).comp c.secondClock

def imageOverlap (n : ℤ) : Set (Time × Time) := c.clockPair '' c.times.overlap n

theorem isClosed_imageOverlap (n : ℤ) : IsClosed (c.imageOverlap n) :=
  (((c.times.closed_overlap n).isCompact).image c.continuous_clockPair).isClosed

def mappedPhase : Measure (Time × Time) := c.times.phase.map c.clockPair

instance : IsFiniteMeasure c.mappedPhase := by
  have := c.finite_phase
  unfold mappedPhase
  infer_instance

/-- The reindexed factor equals the original elementary factor on the
whole paths restricted to that comparison's two oriented local clocks. -/
theorem pairWeight_eq (L : SideLength) (interaction : Interaction) (γ δ : ConfigurationPath 1 L) :
    openArmCanonicalPairWeight L interaction c.imageOverlap c.mappedPhase (γ, δ) =
      openArmCanonicalPairWeight L interaction c.times.overlap c.times.phase (c.firstPath γ δ, c.secondPath γ δ) := by
  cases h : c.swapped with
  | false =>
    have hs : c.imageOverlap = fun n ↦ openArmReindexClockPair c.firstClock c.secondClock '' c.times.overlap n := by
      funext n
      simp only [imageOverlap, clockPair, h, Bool.false_eq_true, ite_false]
    rw [hs]
    simpa only [mappedPhase, firstPath, secondPath, clockPair, h, Bool.false_eq_true, ite_false] using
      openArmCanonicalPairWeight_reindexClocks L interaction c.firstClock c.secondClock c.times.overlap c.times.phase γ δ
  | true =>
    let f := openArmReindexClockPair c.firstClock c.secondClock
    have hf : Measurable f :=
      (c.firstClock.continuous.measurable.comp measurable_fst).prodMk
        (c.secondClock.continuous.measurable.comp measurable_snd)
    have hClock : c.clockPair = Prod.swap ∘ f := by simp only [clockPair, h, ite_true, f]
    rw [show c.imageOverlap = fun n ↦ Prod.swap '' (f '' c.times.overlap n) by
      funext n; rw [imageOverlap, hClock, image_image]; rfl]
    rw [show c.mappedPhase = (c.times.phase.map f).map Prod.swap by
      rw [mappedPhase, hClock, Measure.map_map measurable_swap hf]]
    rw [openArmCanonicalPairWeight_swap, openArmCanonicalPairWeight_reindexClocks]
    simp only [firstPath, secondPath, h, ite_true]

end OpenArmOrientedComparison

/-- Aggregate finite elementary comparisons in a common pair of clocks.
Hard contact uses the union, while the soft clock adds the pushforwards. -/
def openArmAggregateComparisonTimes {J : Type*} (s : Finset J) (c : J → OpenArmOrientedComparison) :
    OpenArmComparisonTimes where
  overlap n := ⋃ j ∈ s, (c j).imageOverlap n
  closed_overlap n := by
    rw [← iUnion_subtype (fun j ↦ j ∈ s) (fun j : s ↦ (c j).imageOverlap n)]
    exact isClosed_iUnion_of_finite fun j : s ↦ (c j).isClosed_imageOverlap n
  phase := ∑ j ∈ s, (c j).mappedPhase
  sfinite_phase := by infer_instance

/-- Multiplying the original elementary factors exactly reproduces the
weight on the aggregate comparison of two whole paths. -/
theorem openArmAggregateComparisonTimes_pairWeight_eq_prod {J : Type*} (s : Finset J)
    (c : J → OpenArmOrientedComparison) (L : SideLength) (interaction : Interaction)
    (γ δ : ConfigurationPath 1 L) :
    let T := openArmAggregateComparisonTimes s c
    openArmCanonicalPairWeight L interaction T.overlap T.phase (γ, δ) =
      ∏ j ∈ s, openArmCanonicalPairWeight L interaction (c j).times.overlap (c j).times.phase
        ((c j).firstPath γ δ, (c j).secondPath γ δ) := by
  intro T
  change openArmCanonicalPairWeight L interaction (fun n ↦ ⋃ j ∈ s, (c j).imageOverlap n)
    (∑ j ∈ s, (c j).mappedPhase) (γ, δ) = _
  rw [openArmCanonicalPairWeight_eq_prod_comparisons]
  exact Finset.prod_congr rfl fun j _ ↦ (c j).pairWeight_eq L interaction γ δ

end
end BoseEinstein
