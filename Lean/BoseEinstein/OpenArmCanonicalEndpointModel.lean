import BoseEinstein.OpenArmCanonicalInteraction

/-! # The endpoint model with physical canonical arm interactions -/

namespace BoseEinstein

open MeasureTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal BigOperators

noncomputable section

/-- Admissible comparisons of normalized path times and the associated
soft-interaction clock measure. The slices allow common cut pins of
one path to be excluded from the contact test. -/
structure OpenArmComparisonTimes where
  overlap : ℤ → Set (Time × Time)
  closed_overlap : ∀ n, IsClosed (overlap n)
  phase : Measure (Time × Time)
  sfinite_phase : SFinite phase

/-- Fixed bath paths, individual acceptance tests and the interaction
graph after fixing exterior paths and the freezing history. -/
structure OpenArmCanonicalInteractionData (L : SideLength) (V E F : Type*) [DecidableEq V] where
  frozen : F → ConfigurationPath 1 L
  bathTimes : V → F → OpenArmComparisonTimes
  selfTimes : V → OpenArmComparisonTimes
  good : V → Set (LabelledEndpoints ⟨1, L⟩ × ConfigurationPath 1 L)
  measurable_good : ∀ v, MeasurableSet (good v)
  ends : E → Finset V
  edges : Finset E
  firstArm : (e : E) → ends e
  secondArm : (e : E) → ends e
  pairTimes : E → OpenArmComparisonTimes

namespace OpenArmCanonicalInteractionData

variable {L : SideLength} {V E F : Type*} [DecidableEq V]
variable (m : OpenArmCanonicalInteractionData L V E F) (interaction : Interaction)

/-- The self-interaction is evaluated on two coordinates of the same
trajectory, with distinct equal-phase times specified by `selfTimes`. -/
def individualWeight [Fintype F] (v : V) (a : LabelledEndpoints ⟨1, L⟩ × ConfigurationPath 1 L) :
    ℝ≥0∞ :=
  openArmCanonicalBathWeight L interaction
    (fun j ↦ (m.bathTimes v j).overlap) (fun j ↦ (m.bathTimes v j).phase) m.frozen (m.good v) a *
    ENNReal.ofReal (openArmCanonicalPairWeight L interaction (m.selfTimes v).overlap
      (m.selfTimes v).phase (a.2, a.2))

theorem measurable_individualWeight [Fintype F] (v : V) : Measurable (m.individualWeight interaction v) := by
  have (j : F) : SFinite (m.bathTimes v j).phase := (m.bathTimes v j).sfinite_phase
  have : SFinite (m.selfTimes v).phase := (m.selfTimes v).sfinite_phase
  exact (measurable_openArmCanonicalBathWeight L interaction
    (fun j ↦ (m.bathTimes v j).closed_overlap) (fun j ↦ (m.bathTimes v j).phase) m.frozen
      (m.measurable_good v)).mul
    (((measurable_openArmCanonicalPairWeight L interaction (m.selfTimes v).closed_overlap
      (m.selfTimes v).phase).comp (measurable_snd.prodMk measurable_snd)).ennreal_ofReal)

theorem individualWeight_le_one [Fintype F] (v : V)
    (a : LabelledEndpoints ⟨1, L⟩ × ConfigurationPath 1 L) : m.individualWeight interaction v a ≤ 1 := by
  unfold individualWeight
  calc
    _ ≤ (1 : ℝ≥0∞) * 1 := by
      apply mul_le_mul'
      · exact openArmCanonicalBathWeight_le_one L interaction _ _ _ _ a
      · rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal
          (openArmCanonicalPairWeight_mem_Icc L interaction _ _ (a.2, a.2)).2
    _ = 1 := one_mul _

/-- The interaction deficit depends just on the two arm paths of its edge. -/
def edgeDeficit (e : E) (a : m.ends e → ConfigurationPath 1 L) : ℝ :=
  openArmCanonicalPairDeficit L interaction (m.pairTimes e).overlap
    (m.pairTimes e).phase (a (m.firstArm e), a (m.secondArm e))

theorem measurable_edgeDeficit (e : E) : Measurable (m.edgeDeficit interaction e) := by
  have : SFinite (m.pairTimes e).phase := (m.pairTimes e).sfinite_phase
  exact (measurable_openArmCanonicalPairDeficit L interaction (m.pairTimes e).closed_overlap
    (m.pairTimes e).phase).comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))

theorem edgeDeficit_mem_Icc (e : E) (a : m.ends e → ConfigurationPath 1 L) :
    m.edgeDeficit interaction e a ∈ Set.Icc (0 : ℝ) 1 :=
  openArmCanonicalPairDeficit_mem_Icc L interaction _ _ (a (m.firstArm e), a (m.secondArm e))

variable {I : Type*} [Fintype V] [Fintype F]

/-- The canonical product of individually weighted pinned arm paths with
the physical mutual-interaction deficits on the exposed graph. -/
def endpointModel (pair : V → I) (anchor : V → Torus L) (incoming : V → Bool)
    (duration : V → ℝ) (ht : ∀ v, 0 < duration v) :
    OpenArmEndpointModel I (Torus L) V E (fun _ ↦ ConfigurationPath 1 L) :=
  OpenArmEndpointModel.ofCanonicalPinnedArms L pair anchor incoming duration ht
    (m.individualWeight interaction) (m.measurable_individualWeight interaction)
    m.ends m.edges (m.edgeDeficit interaction) (m.measurable_edgeDeficit interaction)
    (fun e a ↦ (m.edgeDeficit_mem_Icc interaction e a).1)
    (fun e a ↦ (m.edgeDeficit_mem_Icc interaction e a).2)

/-- The endpoint model samples the product of the normalized canonical
individual kernels at the selected pair endpoints. -/
theorem endpointModel_sample (pair : V → I) (anchor : V → Torus L) (incoming : V → Bool)
    (duration : V → ℝ) (ht : ∀ v, 0 < duration v) (u : I → Torus L) :
    (m.endpointModel interaction pair anchor incoming duration ht).sample u =
      Measure.pi (fun v ↦ canonicalOneArmPathKernel L (ht v) (anchor v) (incoming v)
        (m.measurable_individualWeight interaction v) (u (pair v))) :=
  rfl

/-- The averaged interaction in the positive expansion is the expectation
of the product of the physical pair weights under those sampled arm paths. -/
theorem endpointModel_interactionWeight (pair : V → I) (anchor : V → Torus L) (incoming : V → Bool)
    (duration : V → ℝ) (ht : ∀ v, 0 < duration v) (u : I → Torus L) :
    let model := m.endpointModel interaction pair anchor incoming duration ht
    model.interactionWeight u =
      ∫ a, ∏ e ∈ m.edges, openArmCanonicalPairWeight L interaction (m.pairTimes e).overlap
        (m.pairTimes e).phase (a (m.firstArm e).val, a (m.secondArm e).val) ∂model.sample u := by
  intro model
  change (∫ a, ∏ e ∈ m.edges, (1 - m.edgeDeficit interaction e (fun v ↦ a v.val)) ∂model.sample u) = _
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun a ↦ Finset.prod_congr rfl (fun e _ ↦ ?_))
  simp [edgeDeficit, openArmCanonicalPairDeficit]

end OpenArmCanonicalInteractionData
end
end BoseEinstein
