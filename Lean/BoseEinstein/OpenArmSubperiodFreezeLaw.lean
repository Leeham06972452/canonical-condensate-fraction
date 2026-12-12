import BoseEinstein.OpenArmFreezeCombineWeights
import BoseEinstein.OpenArmSubperiodPhysicalPieces
import BoseEinstein.OpenArmCanonicalTwoCutFactors

/-! # Exact subperiod freeze weights on the two physical half-branches -/
namespace BoseEinstein.OpenArmFreezeContext

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

variable {b : Box} {A Ω X P V : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
variable (assign : Fin 2 → Equiv.Perm (Fin b.particles))
variable (trajectory : (Fin b.particles × Fin 2) → Ω → A → ConfigurationPath 1 b.side)
variable (exterior : Ω → Fin 2 → ConfigurationPath b.particles b.side)

/-- The physical density after cutting each original half-period into its
exterior and its arm portion. Exterior paths are still kept in the sample. -/
def subperiodFreezeWeight (v : Interaction) (l r : ℝ) (p : Ω × ((Fin b.particles × Fin 2) → A)) : ℝ≥0∞ :=
  (interactionPathWeight b v l (exterior p.1 0) * interactionPathWeight b v l (exterior p.1 1)) *
    (interactionPathWeight b v r (subperiodArmConfiguration 0 (assign 0) trajectory p) *
      interactionPathWeight b v r (subperiodArmConfiguration 1 (assign 1) trajectory p))

theorem measurable_subperiodFreezeWeight (v : Interaction) (l r : ℝ)
    (hm : ∀ j, Measurable (fun p : Ω × A ↦ trajectory j p.1 p.2))
    (he : Measurable exterior) : Measurable (subperiodFreezeWeight assign trajectory exterior v l r) := by
  let W := measurable_interactionPathWeight b v l
  let U := measurable_interactionPathWeight b v r
  exact ((W.comp (((measurable_pi_apply 0).comp he).comp measurable_fst)).mul
      (W.comp (((measurable_pi_apply 1).comp he).comp measurable_fst))).mul
    ((U.comp (measurable_subperiodArmConfiguration 0 (assign 0) trajectory hm)).mul
      (U.comp (measurable_subperiodArmConfiguration 1 (assign 1) trajectory hm)))

variable [DecidableEq P] [DecidableEq V]

/-- Each branch of the subperiod freezing law has physical slice weights.
The exterior factors stay in the record and the unfrozen paths use exactly
their original half-branch assignments. -/
def subperiodFreezeSliceWeights (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hm : ∀ j, Measurable (fun p : Ω × A ↦ trajectory j p.1 p.2)) (he : Measurable exterior)
    (C : Ω → OpenArmFreezeContext (Fin b.particles) A X P V) (S F : Finset (Fin b.particles))
    (ends : Ω → Fin b.particles → Fin 2 → X) (fill : A)
    (hValid : MeasurableSet {z : Ω × (FrozenArm F → A) |
      z.2 ∈ (C z.1).recordedSectionValid S F (ends z.1) fill})
    (hAllowed : ∀ j, MeasurableSet {p : (Ω × (FrozenArm F → A)) × A |
      p.2 ∈ (C p.1.1).recordedSectionArmAllowed S F (ends p.1.1) fill p.1.2 j}) :
    FreezeSliceWeights C S F ends fill (subperiodFreezeWeight assign trajectory exterior v l r) := by
  let arm (d : Fin 2) := (subperiodArmPieces F d (assign d) trajectory hm).toFreezeSliceWeights
    subperiodArmInterval v r C S ends fill hr subperiodArmInterval_cover
    (subperiodArmConfiguration d (assign d) trajectory)
    (fun p _ ↦ subperiodArmConfiguration_piecePath F d (assign d) trajectory hm p) hValid hAllowed
  let D (z : Ω) := interactionPathWeight b v l (exterior z 0) * interactionPathWeight b v l (exterior z 1)
  have hD : Measurable D :=
    ((measurable_interactionPathWeight b v l).comp ((measurable_pi_apply 0).comp he)).mul
      ((measurable_interactionPathWeight b v l).comp ((measurable_pi_apply 1).comp he))
  exact ((arm 0).mul (arm 1)).withExterior D hD

/-- The observed subperiod law, retaining the full frozen record and the
remaining arms. The product of pinned arm kernels is taken at the recorded
cut positions in the parameter measure. -/
theorem map_subperiodFreezeWeight_observeFreezeOutcome (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hm : ∀ j, Measurable (fun p : Ω × A ↦ trajectory j p.1 p.2)) (he : Measurable exterior)
    (C : Ω → OpenArmFreezeContext (Fin b.particles) A X P V) (S : Finset (Fin b.particles))
    (ends : Ω → Fin b.particles → Fin 2 → X) (fill : A)
    (ν : Measure Ω) [SFinite ν] (κ : (Fin b.particles × Fin 2) → Kernel Ω A)
    [∀ j, IsMarkovKernel (κ j)]
    (hValid : ∀ F : S.powerset, MeasurableSet {z : Ω × (FrozenArm F.val → A) |
      z.2 ∈ (C z.1).recordedSectionValid S F.val (ends z.1) fill})
    (hAllowed : ∀ (F : S.powerset) j, MeasurableSet {p : (Ω × (FrozenArm F.val → A)) × A |
      p.2 ∈ (C p.1.1).recordedSectionArmAllowed S F.val (ends p.1.1) fill p.1.2 j}) :
    ((ν ⊗ₘ openArmProductKernel κ).withDensity (subperiodFreezeWeight assign trajectory exterior v l r)).map
        (observeFreezeOutcome C S ends) =
      ∑ F : S.powerset, ((subperiodFreezeSliceWeights assign trajectory exterior v l hr hm he
        C S F.val ends fill (hValid F) (hAllowed F)).sliceLaw ν κ).map (tagFreezeOutcome S F) :=
  map_weightedArmLaw_observeFreezeOutcome_eq C S ends fill ν κ _ (fun F ↦
    subperiodFreezeSliceWeights assign trajectory exterior v l hr hm he C S F.val ends fill (hValid F) (hAllowed F))

end
end BoseEinstein.OpenArmFreezeContext

namespace BoseEinstein

open MeasureTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open OpenArmFreezeContext
open scoped ENNReal
open private interactionPathWeight_subperiodSplit from BoseEinstein.OpenArmCanonicalTwoCutFactors
noncomputable section

/-- Move the terminal piece of each half-branch to its original mark name.
The input paths still use their original half-branch labels. -/
def subperiodArmArray (b : Box) (assign : Fin 2 → Equiv.Perm (Fin b.particles))
    (cut : Fin 2 → SubperiodCutPaths b) (j : Fin b.particles × Fin 2) : ConfigurationPath 1 b.side :=
  openArmSingletonPathEquiv b (cut j.2).2.2 ((assign j.2).symm j.1)

theorem measurable_subperiodArmArray (b : Box) (assign : Fin 2 → Equiv.Perm (Fin b.particles)) :
    Measurable (subperiodArmArray b assign) :=
  Measurable.of_eval fun j ↦ (measurable_pi_apply ((assign j.2).symm j.1)).comp
    ((openArmSingletonPathEquiv b).measurable.comp (measurable_snd.snd.comp (measurable_pi_apply j.2)))

/-- Reading the marked array in the original labels gives the unchanged
physical interaction weight on both pinned paths. -/
theorem interactionPathWeight_twoHalves_eq_subperiodFreezeWeight (b : Box)
    (v : Interaction) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (assign : Fin 2 → Equiv.Perm (Fin b.particles))
    (ω : Fin 2 → ConfigurationPath b.particles b.side) :
    let cut (d : Fin 2) := subperiodCutPaths b (subperiodCutTime l r hl hr) (ω d)
    interactionPathWeight b v (l + r) (ω 0) * interactionPathWeight b v (l + r) (ω 1) =
      subperiodFreezeWeight assign (fun _ _ a ↦ a) (fun q d ↦ (q d).2.1) v l r
        (cut, subperiodArmArray b assign cut) := by
  intro cut
  have hArm (d : Fin 2) : subperiodArmConfiguration d (assign d) (fun _ _ a ↦ a)
      (cut, subperiodArmArray b assign cut) = (cut d).2.2 := by
    unfold subperiodArmConfiguration subperiodArmArray
    simp only [Equiv.symm_apply_apply, MeasurableEquiv.symm_apply_apply]
  rw [interactionPathWeight_subperiodSplit b v hl hr (ω 0), interactionPathWeight_subperiodSplit b v hl hr (ω 1)]
  change (_ * _) * (_ * _) = _
  unfold subperiodFreezeWeight
  rw [hArm, hArm]
  ac_rfl

end
end BoseEinstein
