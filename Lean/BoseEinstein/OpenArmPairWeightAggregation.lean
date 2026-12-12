import BoseEinstein.OpenArmCanonicalTimePartition

/-! # Combining physical comparisons from elementary pieces -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener

noncomputable section

/-- Simultaneously embed the two local clocks into the full arm clocks. -/
def openArmReindexClockPair (u v : C(Time, Time)) (p : Time × Time) : Time × Time := (u p.1, v p.2)

/-- Physical interaction is preserved when a pair of pieces is evaluated
in the full arm coordinates. Hard comparisons use the image of each time
slice and soft comparisons use the pushforward of the time measure. -/
theorem openArmCanonicalPairWeight_reindexClocks (L : SideLength) (interaction : Interaction)
    (u v : C(Time, Time)) (overlap : ℤ → Set (Time × Time)) (phase : Measure (Time × Time))
    (γ δ : ConfigurationPath 1 L) :
    openArmCanonicalPairWeight L interaction (fun n ↦ openArmReindexClockPair u v '' overlap n)
        (phase.map (openArmReindexClockPair u v)) (γ, δ) =
      openArmCanonicalPairWeight L interaction overlap phase (γ.comp u, δ.comp v) := by
  classical
  cases interaction with
  | bounded w =>
    simp only [openArmCanonicalPairWeight]
    congr 2
    unfold openArmCanonicalSoftAction
    have hm : Measurable (openArmReindexClockPair u v) :=
      (u.continuous.measurable.comp measurable_fst).prodMk (v.continuous.measurable.comp measurable_snd)
    have hIntegrand : Measurable (fun p : Time × Time ↦ w.periodize L (γ p.1 0 - δ p.2 0)) :=
      (w.measurable_periodize L).comp
        ((((continuous_apply 0).comp γ.continuous).measurable.comp measurable_fst).sub
          (((continuous_apply 0).comp δ.continuous).measurable.comp measurable_snd))
    rw [integral_map hm.aemeasurable hIntegrand.aestronglyMeasurable]
    rfl
  | hardSphere r =>
    have hContact : (γ, δ) ∈ openArmCanonicalContact L
          (fun n ↦ openArmReindexClockPair u v '' overlap n) r.val ↔
        (γ.comp u, δ.comp v) ∈ openArmCanonicalContact L overlap r.val := by
      constructor
      · rintro ⟨n, _, ⟨p, hp, rfl⟩, hd⟩
        exact ⟨n, p, hp, hd⟩
      · rintro ⟨n, p, hp, hd⟩
        exact ⟨n, openArmReindexClockPair u v p, mem_image_of_mem _ hp, hd⟩
    change (openArmCanonicalContact L (fun n ↦ openArmReindexClockPair u v '' overlap n) r.val)ᶜ.indicator
      (fun _ ↦ (1 : ℝ)) (γ, δ) = (openArmCanonicalContact L overlap r.val)ᶜ.indicator
        (fun _ ↦ (1 : ℝ)) (γ.comp u, δ.comp v)
    simp only [indicator_apply, mem_compl_iff, hContact]

/-- For a pair of full arms, the product of the interaction factors of
all elementary comparisons is the interaction weight on their union of
contact slices and sum of physical time measures. -/
theorem openArmCanonicalPairWeight_eq_prod_comparisons {J : Type*} (s : Finset J)
    (L : SideLength) (interaction : Interaction) (overlap : J → ℤ → Set (Time × Time))
    (phase : J → Measure (Time × Time)) [∀ j, IsFiniteMeasure (phase j)]
    (γ : ConfigurationPath 1 L × ConfigurationPath 1 L) :
    openArmCanonicalPairWeight L interaction (fun n ↦ ⋃ j ∈ s, overlap j n) (∑ j ∈ s, phase j) γ =
      ∏ j ∈ s, openArmCanonicalPairWeight L interaction (overlap j) (phase j) γ := by
  classical
  cases interaction with
  | bounded w =>
    let f (p : Time × Time) := w.periodize L (γ.1 p.1 0 - γ.2 p.2 0)
    have hf : Measurable f := (w.measurable_periodize L).comp
      ((((continuous_apply 0).comp γ.1.continuous).measurable.comp measurable_fst).sub
        (((continuous_apply 0).comp γ.2.continuous).measurable.comp measurable_snd))
    obtain ⟨B, _, hB⟩ := w.periodize_bounded L
    have hInt (j : J) : Integrable f (phase j) := by
      apply (integrable_const B).mono' hf.aestronglyMeasurable
      exact Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (w.periodize_nonneg L _)]
        exact hB _
    change Real.exp (-(∫ p, f p ∂∑ j ∈ s, phase j)) = ∏ j ∈ s, Real.exp (-(∫ p, f p ∂phase j))
    rw [integral_finsetSum_measure (fun j _ ↦ hInt j), ← Finset.sum_neg_distrib, Real.exp_sum]
  | hardSphere r =>
    have hContact : γ ∈ openArmCanonicalContact L (fun n ↦ ⋃ j ∈ s, overlap j n) r.val ↔
        ∃ j ∈ s, γ ∈ openArmCanonicalContact L (overlap j) r.val := by
      constructor
      · rintro ⟨n, p, hp, hd⟩
        rcases mem_iUnion.mp hp with ⟨j, hj⟩
        rcases mem_iUnion.mp hj with ⟨hs, hOverlap⟩
        exact ⟨j, hs, n, p, hOverlap, hd⟩
      · rintro ⟨j, hj, n, p, hp, hd⟩
        exact ⟨n, p, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, hp⟩⟩, hd⟩
    by_cases h : ∃ j ∈ s, γ ∈ openArmCanonicalContact L (overlap j) r.val
    · obtain ⟨j, hs, hj⟩ := h
      rw [show openArmCanonicalPairWeight L (.hardSphere r) (fun n ↦ ⋃ j ∈ s, overlap j n)
        (∑ j ∈ s, phase j) γ = 0 by simp [openArmCanonicalPairWeight, hContact.mpr ⟨j, hs, hj⟩]]
      exact (Finset.prod_eq_zero hs (by simp [openArmCanonicalPairWeight, hj])).symm
    · have hNo : γ ∉ openArmCanonicalContact L (fun n ↦ ⋃ j ∈ s, overlap j n) r.val := h ∘ hContact.mp
      simp only [openArmCanonicalPairWeight, indicator_of_mem (mem_compl hNo)]
      symm
      apply Finset.prod_eq_one
      intro j hj
      have hn : γ ∉ openArmCanonicalContact L (overlap j) r.val := fun hg ↦ h ⟨j, hj, hg⟩
      exact indicator_of_mem (mem_compl hn) _

end
end BoseEinstein
