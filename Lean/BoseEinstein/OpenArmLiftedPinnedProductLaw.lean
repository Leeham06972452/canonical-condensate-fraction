import BoseEinstein.OpenArmLiftedPinnedKernel
import BoseEinstein.OpenArmEndpointProduct
import BoseEinstein.HalfPeriodBranchMarginal
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! # Projection of the joint lifted arm law -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open OAI.HardSphere
open scoped ENNReal

noncomputable section

variable {Ω J B : Type*} [MeasurableSpace Ω] [Fintype J] [MeasurableSpace B]
  {L : SideLength} {r : ℝ}

/-- Project each physical arm to its actual torus path and forget its tag. -/
def openArmProjectTaggedArmArray (L : SideLength) (r : ℝ)
    (a : J → OpenArmPhysicalArm B) : J → ConfigurationPath 1 L :=
  fun j ↦ openArmPinnedSamplePath L r (a j).2

omit [Fintype J] in
theorem measurable_openArmProjectTaggedArmArray (L : SideLength) (r : ℝ) :
    Measurable (openArmProjectTaggedArmArray (J := J) (B := B) L r) :=
  measurable_pi_iff.mpr fun j ↦ (measurable_openArmPinnedSamplePath L r).comp
    (measurable_snd.comp (measurable_pi_apply j))

/-- Independently sample the physical lifted arms at the exposed endpoint
maps. Each label retains its fixed tag. -/
def openArmLiftedPinnedProductKernel (hr : 0 < r) (endpoint : J → Ω → LabelledEndpoints ⟨1, L⟩)
    (hEndpoint : ∀ j, Measurable (endpoint j)) (tag : J → B) : Kernel Ω (J → OpenArmPhysicalArm B) :=
  openArmProductKernel fun j ↦ (openArmTaggedLiftedPinnedKernel (tag j) L hr).comap (endpoint j) (hEndpoint j)

instance openArmLiftedPinnedProductKernel_isMarkov (hr : 0 < r)
    (endpoint : J → Ω → LabelledEndpoints ⟨1, L⟩) (hEndpoint : ∀ j, Measurable (endpoint j)) (tag : J → B) :
    IsMarkovKernel (openArmLiftedPinnedProductKernel hr endpoint hEndpoint tag) :=
  inferInstanceAs (IsMarkovKernel (openArmProductKernel fun j ↦
    (openArmTaggedLiftedPinnedKernel (tag j) L hr).comap (endpoint j) (hEndpoint j)))

/-- The original independent torus bridge prior at the same endpoint maps. -/
def openArmFreePinnedProductKernel (hr : 0 < r) (endpoint : J → Ω → LabelledEndpoints ⟨1, L⟩)
    (hEndpoint : ∀ j, Measurable (endpoint j)) : Kernel Ω (J → ConfigurationPath 1 L) :=
  have := freePinnedPathKernel_isMarkov ⟨1, L⟩ hr
  openArmProductKernel fun j ↦ (freePinnedPathKernel ⟨1, L⟩ r).comap (endpoint j) (hEndpoint j)

instance openArmFreePinnedProductKernel_isMarkov (hr : 0 < r)
    (endpoint : J → Ω → LabelledEndpoints ⟨1, L⟩) (hEndpoint : ∀ j, Measurable (endpoint j)) :
    IsMarkovKernel (openArmFreePinnedProductKernel hr endpoint hEndpoint) := by
  have := freePinnedPathKernel_isMarkov ⟨1, L⟩ hr
  exact inferInstanceAs (IsMarkovKernel (openArmProductKernel fun j ↦
    (freePinnedPathKernel ⟨1, L⟩ r).comap (endpoint j) (hEndpoint j)))

set_option maxHeartbeats 900000 in
/-- Projection acts on each independent arm, so the two conditional product
kernels agree exactly after mapping the lifted paths. -/
theorem openArmLiftedPinnedProductKernel_map_paths (hr : 0 < r)
    (endpoint : J → Ω → LabelledEndpoints ⟨1, L⟩) (hEndpoint : ∀ j, Measurable (endpoint j)) (tag : J → B) :
    (openArmLiftedPinnedProductKernel hr endpoint hEndpoint tag).map (openArmProjectTaggedArmArray L r) =
      openArmFreePinnedProductKernel hr endpoint hEndpoint := by
  ext ω : 1
  rw [Kernel.map_apply _ (measurable_openArmProjectTaggedArmArray L r)]
  let φ : OpenArmPhysicalArm B → ConfigurationPath 1 L := openArmPinnedSamplePath L r ∘ Prod.snd
  have hφ : Measurable φ := (measurable_openArmPinnedSamplePath L r).comp measurable_snd
  let μ (j : J) := (openArmTaggedLiftedPinnedKernel (tag j) L hr).comap (endpoint j) (hEndpoint j) ω
  let ρ (j : J) := (freePinnedPathKernel ⟨1, L⟩ r).comap (endpoint j) (hEndpoint j) ω
  have hμ (j : J) : IsProbabilityMeasure (μ j) := by
    dsimp only [μ]
    rw [Kernel.comap_apply]
    infer_instance
  change (Measure.pi μ).map (fun y j ↦ φ (y j)) = Measure.pi ρ
  rw [Measure.pi_map_pi (fun _ ↦ hφ.aemeasurable)]
  congr 1
  funext j
  rw [show μ j = openArmTaggedLiftedPinnedKernel (tag j) L hr (endpoint j ω) from Kernel.comap_apply _ _ _,
    show ρ j = freePinnedPathKernel ⟨1, L⟩ r (endpoint j ω) from Kernel.comap_apply _ _ _,
    ← Kernel.map_apply _ hφ, openArmTaggedLiftedPinnedKernel_map_path]

/-- The joint projection keeps the full exterior coordinate and projects
all of the physical arm coordinates. -/
theorem measurePreserving_openArmLiftedPinnedProductProjection (ν : Measure Ω) [SFinite ν]
    (hr : 0 < r) (endpoint : J → Ω → LabelledEndpoints ⟨1, L⟩)
    (hEndpoint : ∀ j, Measurable (endpoint j)) (tag : J → B) :
    MeasurePreserving (Prod.map id (openArmProjectTaggedArmArray L r))
      (ν ⊗ₘ openArmLiftedPinnedProductKernel hr endpoint hEndpoint tag)
      (ν ⊗ₘ openArmFreePinnedProductKernel hr endpoint hEndpoint) := by
  refine ⟨measurable_id.prodMap (measurable_openArmProjectTaggedArmArray L r), ?_⟩
  rw [← Measure.compProd_map (measurable_openArmProjectTaggedArmArray L r),
    openArmLiftedPinnedProductKernel_map_paths]

/-- A measurable density of the original exterior and torus paths can be
pulled back to the lifted arm law before taking the projection. -/
theorem map_openArmLiftedPinnedProductLaw_withDensity (ν : Measure Ω) [SFinite ν]
    (hr : 0 < r) (endpoint : J → Ω → LabelledEndpoints ⟨1, L⟩)
    (hEndpoint : ∀ j, Measurable (endpoint j)) (tag : J → B)
    {W : Ω × (J → ConfigurationPath 1 L) → ℝ≥0∞} (hW : Measurable W) :
    let project := Prod.map id (openArmProjectTaggedArmArray L r)
    ((ν ⊗ₘ openArmLiftedPinnedProductKernel hr endpoint hEndpoint tag).withDensity (W ∘ project)).map project =
      (ν ⊗ₘ openArmFreePinnedProductKernel hr endpoint hEndpoint).withDensity W :=
  map_withDensity_comp_of_preserving
    (measurePreserving_openArmLiftedPinnedProductProjection ν hr endpoint hEndpoint tag) hW

end
end BoseEinstein
