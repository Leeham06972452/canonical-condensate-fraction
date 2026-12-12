import BoseEinstein.DeletionTransportSubperiodObservedPinsLaw
import BoseEinstein.OpenArmSplitSubperiodAssignmentMass

/-! # Almost-sure geometry for the physical frozen split branch -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

variable {b : Box} {Ω : Type*} [MeasurableSpace Ω]

theorem measurableSet_subperiodObservedFrozenPins
    (D : OpenArmSubperiodFreezeData Ω (Fin b.particles) (Fin b.particles) b.side)
    (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles)) :
    MeasurableSet {z | SubperiodObservedFrozenPins D τ σ F z} := by
  rw [show {z | SubperiodObservedFrozenPins D τ σ F z} = ⋂ i : FrozenArm F,
      {z | (z.2 i).1 = subperiodCanonicalAnchorTag τ σ i.val ∧
        openArmPinnedSamplePath b.side D.duration (z.2 i).2 0 0 =
          D.anchorPosition z.1 (subperiodCanonicalAnchorTag τ σ i.val) ∧
        openArmPinnedSamplePath b.side D.duration (z.2 i).2 1 0 = D.markPosition z.1 i.val.1 i.val.2} by
      ext z
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h i ↦ ⟨h.assignment i, h.assignment i ▸ h.anchor i, h.mark i⟩,
        fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).1.symm ▸ (h i).2.1, fun i ↦ (h i).2.2⟩⟩]
  apply MeasurableSet.iInter
  intro i
  have hi : Measurable (fun z : Ω × (FrozenArm F → CanonicalSubperiodLift b) ↦ z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hRead (s : Time) : Measurable (fun z : Ω × (FrozenArm F → CanonicalSubperiodLift b) ↦
      openArmPinnedSamplePath b.side D.duration (z.2 i).2 s 0) :=
    (measurable_pi_apply 0).comp ((continuous_eval_const s).measurable.comp
      ((measurable_openArmPinnedSamplePath b.side D.duration).comp hi.snd))
  exact (measurableSet_eq_fun hi.fst measurable_const).inter
    ((measurableSet_eq_fun (hRead 0) ((D.measurable_anchorPosition _).comp measurable_fst)).inter
      (measurableSet_eq_fun (hRead 1) (((measurable_pi_apply i.val.2).comp
        ((measurable_pi_apply i.val.1).comp D.measurable_markPositions)).comp measurable_fst)))

section Split

variable (b) (root : Fin b.particles) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "X" => Torus b.side
local notation "Z" => SubperiodSplitFrozenArray b root F
local notation "reference" => subperiodSplitFrozenReference b root l hr τ σ F
local notation "geom" => fun x y ↦ subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap
local notation "base" => subperiodSplitPositiveBranchBase b root v l hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "cutoff" => subperiodSplitObservedCutoff b root (r := r) τ σ F radius regularity clearance anchorCap visitorCap
local notation "cutModel" => subperiodSplitCutoffModel b root v hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "observed" => subperiodSplitObservedEndpoints b root F
local notation "positiveWeight" => subperiodSplitPositiveBranchWeight b root v l hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "positiveLaw" => subperiodSplitPositiveBranchMeasure b root v l hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill

/-- Both frozen path pins agree with their measured positions under the
canonical split reference, at any pair of root endpoints. -/
theorem subperiodSplitObservedFrozenPins_reference_ae (x y : X) :
    ∀ᵐ z ∂reference x y, SubperiodObservedFrozenPins ((geom) x y) τ σ F z := by
  apply Measure.ae_compProd_of_ae_ae
  · exact measurableSet_subperiodObservedFrozenPins ((geom) x y) τ σ F
  · filter_upwards with ω
    exact subperiodSplitObservedFrozenPins_ae b hr τ σ F radius regularity clearance anchorCap visitorCap root x y ω

/-- The positive expansion uses the deficit bound almost surely under
the actual frozen reference. -/
theorem map_forget_subperiodSplitPositiveBranchMeasure_ae (hl : 0 < l) (hRoot : root ∉ F) (x y : X)
    (hRange : confinementRange v ≤ radius) (hRad : 0 ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hMean : ∀ᵐ z ∂reference 0 0, base hRoot x y z ≠ 0 → ∀ e ∈ cutoff z,
      (∫ a, (cutModel z).deficit e (fun j ↦ a j.val) ∂(cutModel z).sample (observed x y z)) ≤ ε) :
    let D := (geom) x y
    let G := D.dynamicGeometry baseline
    (positiveLaw hRoot q x y).map Prod.snd =
      (subperiodSplitSliceLaw b v l hr root τ σ x y G Finset.univ F fill).map Prod.fst := by
  intro D G
  rw [map_subperiodSplitSliceLaw_fst_cutoffModel b root v l hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill hl hRoot x y hRange]
  unfold subperiodSplitPositiveBranchMeasure
  rw [Measure.map_finset_sum' measurable_snd.aemeasurable]
  have hMap (s : RemainingArm F → Bool) :
      (((reference 0 0).withDensity (positiveWeight hRoot q s x y)).map (fun z ↦ (s, z))).map Prod.snd =
        (reference 0 0).withDensity (positiveWeight hRoot q s x y) := by
    have hs : Measurable (fun z : Z ↦ (s, z)) := measurable_const.prodMk measurable_id
    rw [Measure.map_map measurable_snd hs]
    exact Measure.map_id
  simp only [hMap]
  rw [← Measure.sum_fintype, ← withDensity_tsum (fun s ↦ measurable_subperiodSplitPositiveBranchWeight
    b root v l hr τ σ F radius regularity clearance anchorCap visitorCap baseline fill hRoot q s x y)]
  apply withDensity_congr_ae
  filter_upwards [hMean] with z hz
  simp only [tsum_fintype, Finset.sum_apply]
  exact subperiodSplitPositiveBranchWeight_sum b root v l hr τ σ F radius regularity clearance anchorCap visitorCap
    baseline fill hRoot x y hRad hε hq hq₁ hScale hqSmall z hz

/-- The same almost-sure deficit bound that controls selection losses
also supplies the physical marginal used by crossed affinities. -/
theorem SubperiodSplitDeficitBoundAE.projects (hl : 0 < l) (hRoot : root ∉ F) (x y : X)
    (hRange : confinementRange v ≤ radius) (hRad : 0 ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hMean : SubperiodSplitDeficitBoundAE b root v l hr τ σ F hRoot radius regularity clearance
      anchorCap visitorCap baseline fill ε x y) :
    SubperiodSplitPositiveBranchProjects b root v l hr τ σ F hRoot radius regularity clearance
      anchorCap visitorCap baseline fill q x y :=
  map_forget_subperiodSplitPositiveBranchMeasure_ae b root v l hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill hl hRoot x y hRange hRad hε hq hq₁ hScale hqSmall hMean

end Split

end
end BoseEinstein
