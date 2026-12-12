import BoseEinstein.OpenArmPinnedChain
import BoseEinstein.PairedPinnedGroupSplit
import BoseEinstein.OpenArmEndpointProduct

/-! # Heat-scaled pinned chain laws on finite label arrays -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal BigOperators

noncomputable section

/-- The normalized law of the cut path and all its internal joints,
as a measurable kernel in the two outer endpoints. -/
def openArmCutPinnedKernel (b : Box) (last : {t : ℝ // 0 < t})
    (lengths : List {t : ℝ // 0 < t}) :
    Kernel (LabelledEndpoints b) (OpenArmChainSample b lengths.length) :=
  (freePinnedPathKernel b (openArmChainDuration last lengths).val).map (openArmChainCut b last lengths)

theorem openArmCutPinnedKernel_apply (b : Box) (last : {t : ℝ // 0 < t})
    (lengths : List {t : ℝ // 0 < t}) (e : LabelledEndpoints b) :
    openArmCutPinnedKernel b last lengths e =
      (freePinnedPathLaw b (openArmChainDuration last lengths).val e).map (openArmChainCut b last lengths) :=
  Kernel.map_apply _ (measurable_openArmChainCut b last lengths) e

instance (b : Box) (last : {t : ℝ // 0 < t}) (lengths : List {t : ℝ // 0 < t}) :
    IsMarkovKernel (openArmCutPinnedKernel b last lengths) where
  isProbabilityMeasure e := by
    rw [openArmCutPinnedKernel_apply]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_openArmChainCut b last lengths).aemeasurable).mpr
      (isProbabilityMeasure_freePinnedPathLaw b (openArmChainDuration last lengths).property e)

/-- The unnormalized cut chain. The scale is exactly the free heat
factor for the full duration and the two given outer endpoints. -/
def openArmCutPinnedMeasure (b : Box) (last : {t : ℝ // 0 < t})
    (lengths : List {t : ℝ // 0 < t}) (e : LabelledEndpoints b) :
    Measure (OpenArmChainSample b lengths.length) :=
  bridgeEndpointKernel b (openArmChainDuration last lengths).val (fun _ ↦ 1) e •
    openArmCutPinnedKernel b last lengths e

instance (b : Box) (last : {t : ℝ // 0 < t}) (lengths : List {t : ℝ // 0 < t})
    (e : LabelledEndpoints b) : IsFiniteMeasure (openArmCutPinnedMeasure b last lengths e) := by
  constructor
  rw [openArmCutPinnedMeasure, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact (freeEndpointKernel_pos_ne_top b (openArmChainDuration last lengths).property e).2.lt_top

theorem measurable_openArmCutPinnedMeasure (b : Box) (last : {t : ℝ // 0 < t})
    (lengths : List {t : ℝ // 0 < t}) : Measurable (openArmCutPinnedMeasure b last lengths) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [openArmCutPinnedMeasure, Measure.smul_apply, smul_eq_mul]
  exact (measurable_bridgeEndpointKernel b _ measurable_const).mul
    ((openArmCutPinnedKernel b last lengths).measurable_coe hs)

/-- The heat-scaled chain measure evaluates by the nested integrals
over intermediate physical positions and pinned pieces. -/
theorem lintegral_openArmCutPinnedMeasure (b : Box) (last : {t : ℝ // 0 < t})
    (lengths : List {t : ℝ // 0 < t}) (e : LabelledEndpoints b)
    {f : OpenArmChainSample b lengths.length → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ a, f a ∂openArmCutPinnedMeasure b last lengths e) =
      lintegral_openArmPinnedChain b last lengths e f := by
  rw [openArmCutPinnedMeasure, openArmCutPinnedKernel_apply, lintegral_smul_measure,
    lintegral_map hf (measurable_openArmChainCut b last lengths), smul_eq_mul]
  exact lintegral_openArmChainCut b last lengths e hf

private theorem measure_pi_smul_finite {J : Type*} [Fintype J] {X : J → Type*}
    [∀ j, MeasurableSpace (X j)] (μ : (j : J) → Measure (X j)) [∀ j, SigmaFinite (μ j)]
    (c : J → ℝ≥0∞) [∀ j, SigmaFinite (c j • μ j)] :
    (∏ j, c j) • Measure.pi μ = Measure.pi (fun j ↦ c j • μ j) := by
  symm
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, ← Finset.prod_mul_distrib]
  simp only [Measure.smul_apply, smul_eq_mul]

/-- Cutting independent labelled pinned paths and taking the product
of their heat factors gives the product of the physical cut-chain laws. -/
theorem map_openArmPinnedArray_eq_pi {J : Type*} [Fintype J] (b : J → Box)
    (last : J → {t : ℝ // 0 < t}) (lengths : J → List {t : ℝ // 0 < t})
    (e : (j : J) → LabelledEndpoints (b j)) :
    let t (j : J) := (openArmChainDuration (last j) (lengths j)).val
    ((∏ j, bridgeEndpointKernel (b j) (t j) (fun _ ↦ 1) (e j)) •
      Measure.pi (fun j ↦ freePinnedPathLaw (b j) (t j) (e j))).map
        (fun a j ↦ openArmChainCut (b j) (last j) (lengths j) (a j)) =
      Measure.pi (fun j ↦ openArmCutPinnedMeasure (b j) (last j) (lengths j) (e j)) := by
  intro t
  let μ (j : J) := freePinnedPathLaw (b j) (t j) (e j)
  let c (j : J) := bridgeEndpointKernel (b j) (t j) (fun _ ↦ 1) (e j)
  let f (j : J) := openArmChainCut (b j) (last j) (lengths j)
  have hμ (j : J) : IsProbabilityMeasure (μ j) :=
    isProbabilityMeasure_freePinnedPathLaw (b j) (openArmChainDuration (last j) (lengths j)).property (e j)
  have hf (j : J) : Measurable (f j) := measurable_openArmChainCut (b j) (last j) (lengths j)
  have hκ (j : J) : IsProbabilityMeasure ((μ j).map (f j)) :=
    (Measure.isProbabilityMeasure_map_iff (hf j).aemeasurable).mpr (hμ j)
  have hFinite (j : J) : IsFiniteMeasure (c j • (μ j).map (f j)) := by
    rw [show c j • (μ j).map (f j) = openArmCutPinnedMeasure (b j) (last j) (lengths j) (e j) from
      congrArg (fun ν ↦ c j • ν) (openArmCutPinnedKernel_apply (b j) (last j) (lengths j) (e j)).symm]
    infer_instance
  have hMeas : Measurable (fun a : (j : J) → ConfigurationPath (b j).particles (b j).side ↦
      fun j ↦ f j (a j)) := measurable_pi_iff.mpr fun j ↦ (hf j).comp (measurable_pi_apply j)
  change ((∏ j, c j) • Measure.pi μ).map (fun a j ↦ f j (a j)) = _
  rw [Measure.map_smul _ hMeas.aemeasurable, Measure.pi_map_pi (fun j ↦ (hf j).aemeasurable),
    measure_pi_smul_finite]
  congr 1
  funext j
  exact congrArg (fun ν ↦ c j • ν) (openArmCutPinnedKernel_apply (b j) (last j) (lengths j) (e j)).symm

/-- The coordinate records of a full labelled path as independent
one-particle paths when the two endpoint configurations are fixed. -/
def openArmSingletonPathEquiv (b : Box) :
    ConfigurationPath b.particles b.side ≃ᵐ (Fin b.particles → ConfigurationPath 1 b.side) :=
  groupPathSplitEquiv b (fun _ : Fin b.particles ↦ 1) (Equiv.sigmaUnique _ _)

/-- Restrict both endpoint configurations to a specified singleton label. -/
def openArmSingletonEndpoints (b : Box) (e : LabelledEndpoints b) (i : Fin b.particles) :
    LabelledEndpoints ⟨1, b.side⟩ :=
  (fun _ ↦ e.1 i, fun _ ↦ e.2 i)

theorem map_freePinnedPathLaw_openArmSingletonPathEquiv (b : Box) {t : ℝ} (ht : 0 < t)
    (e : LabelledEndpoints b) :
    (freePinnedPathLaw b t e).map (openArmSingletonPathEquiv b) =
      Measure.pi (fun i ↦ freePinnedPathLaw ⟨1, b.side⟩ t (openArmSingletonEndpoints b e i)) :=
  freePinnedPathLaw_split_groups b (fun _ : Fin b.particles ↦ 1) (Equiv.sigmaUnique _ _) ht e

theorem freeEndpointFactor_eq_prod_singletons (b : Box) (t : ℝ) (e : LabelledEndpoints b) :
    bridgeEndpointKernel b t (fun _ ↦ 1) e =
      ∏ i, bridgeEndpointKernel ⟨1, b.side⟩ t (fun _ ↦ 1) (openArmSingletonEndpoints b e i) := by
  rw [bridgeEndpointKernel_const_one_eq_prod]
  exact Finset.prod_congr rfl (fun i _ ↦ by rw [bridgeEndpointKernel_const_one_eq_prod, Fin.prod_univ_one]; rfl)

/-- One full labelled pinned path, with its entire heat density, splits
into independent singleton cut chains at the original pinned endpoints. -/
theorem map_openArmSingletonChains (b : Box) (last : {t : ℝ // 0 < t})
    (lengths : List {t : ℝ // 0 < t}) (e : LabelledEndpoints b) :
    let t := (openArmChainDuration last lengths).val
    (bridgeEndpointKernel b t (fun _ ↦ 1) e • freePinnedPathLaw b t e).map
      (fun ω i ↦ openArmChainCut ⟨1, b.side⟩ last lengths (openArmSingletonPathEquiv b ω i)) =
      Measure.pi (fun i ↦ openArmCutPinnedMeasure ⟨1, b.side⟩ last lengths (openArmSingletonEndpoints b e i)) := by
  intro t
  let E := openArmSingletonPathEquiv b
  let C (a : Fin b.particles → ConfigurationPath 1 b.side) (i : Fin b.particles) :=
    openArmChainCut ⟨1, b.side⟩ last lengths (a i)
  have hC : Measurable C := measurable_pi_iff.mpr fun i ↦
    (measurable_openArmChainCut ⟨1, b.side⟩ last lengths).comp (measurable_pi_apply i)
  change (bridgeEndpointKernel b t (fun _ ↦ 1) e • freePinnedPathLaw b t e).map (C ∘ E) = _
  rw [← Measure.map_map hC E.measurable, Measure.map_smul _ E.measurable.aemeasurable,
    map_freePinnedPathLaw_openArmSingletonPathEquiv b (openArmChainDuration last lengths).property e,
    freeEndpointFactor_eq_prod_singletons]
  exact map_openArmPinnedArray_eq_pi (fun _ ↦ ⟨1, b.side⟩) (fun _ ↦ last) (fun _ ↦ lengths)
    (fun i ↦ openArmSingletonEndpoints b e i)

end
end BoseEinstein
