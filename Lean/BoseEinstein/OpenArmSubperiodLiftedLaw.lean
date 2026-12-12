import BoseEinstein.OpenArmSubperiodFreezeLaw
import BoseEinstein.OpenArmLiftedPinnedProductLaw

/-! # Lifted pin records for the physical subperiod interaction -/
namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open OpenArmFreezeContext
open scoped ENNReal

noncomputable section

variable {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]

/-- Exposing the winding and centered noise of each subperiod arm recovers
the original torus law, including its heat and physical interaction weights. -/
theorem map_subperiodLiftedLaw (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
    (ν : Measure Ω) [SFinite ν] (assign : Fin 2 → Equiv.Perm (Fin b.particles))
    (endpoint : (Fin b.particles × Fin 2) → Ω → LabelledEndpoints ⟨1, b.side⟩)
    (hEndpoint : ∀ j, Measurable (endpoint j)) (tag : (Fin b.particles × Fin 2) → B)
    (exterior : Ω → Fin 2 → ConfigurationPath b.particles b.side) (hext : Measurable exterior)
    (heat : Ω → ℝ≥0∞) (hHeat : Measurable heat) :
    let W (p : Ω × ((Fin b.particles × Fin 2) → ConfigurationPath 1 b.side)) :=
      heat p.1 * subperiodFreezeWeight assign (fun _ _ a ↦ a) exterior v l r p
    let Wlift (p : Ω × ((Fin b.particles × Fin 2) → OpenArmPhysicalArm B)) :=
      heat p.1 * subperiodFreezeWeight assign (fun _ _ a ↦ openArmPinnedSamplePath b.side r a.2) exterior v l r p
    ((ν ⊗ₘ openArmLiftedPinnedProductKernel hr endpoint hEndpoint tag).withDensity Wlift).map
        (Prod.map id (openArmProjectTaggedArmArray b.side r)) =
      (ν ⊗ₘ openArmFreePinnedProductKernel hr endpoint hEndpoint).withDensity W := by
  intro W Wlift
  have hPath (j : Fin b.particles × Fin 2) : Measurable (fun p : Ω × ConfigurationPath 1 b.side ↦ p.2) :=
    measurable_snd
  have hTor := measurable_subperiodFreezeWeight assign (fun _ _ a ↦ a) exterior v l r hPath hext
  have hHeat' : Measurable (fun p : Ω × ((Fin b.particles × Fin 2) → ConfigurationPath 1 b.side) ↦ heat p.1) :=
    hHeat.comp measurable_fst
  have hW : Measurable W := hHeat'.mul hTor
  exact map_openArmLiftedPinnedProductLaw_withDensity ν hr endpoint hEndpoint tag (W := W) hW

end
end BoseEinstein
