import BoseEinstein.OpenArmSubperiodCutoffLaw
import BoseEinstein.OpenArmCanonicalSubperiodEndpointExpansion

/-! # The fixed cut-off graph of the physical closed endpoint model -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere CanonicalSubperiodPair
open scoped ENNReal BigOperators

noncomputable section

variable (b : Box) (v : Interaction) {r : ℝ} (hr : 0 < r)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "closedData" => canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
local notation "model" => canonicalSubperiodEndpointModel b v hr τ σ Finset.univ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "Arm" => CanonicalSubperiodLift b
local notation "E" => CanonicalSubperiodPair.Edge τ σ F

/-- The closed cutoff graph has no dependence on the free positions of
the remaining marks. -/
def canonicalSubperiodClosedCutoffEdges (e : SubperiodFrozenMarkExterior b F) : Finset E :=
  cutoffEdges closedData τ σ F (canonicalSubperiodArmRecord b F (e, 0)).1

theorem cutoffEdges_canonicalSubperiodRecord_eq (e : SubperiodFrozenMarkExterior b F) (u : UnfrozenMarkPositions b F) :
    cutoffEdges closedData τ σ F ((splitCanonicalSubperiodFrozenMarks b F).symm (e, u)).1 =
      canonicalSubperiodClosedCutoffEdges b (r := r) τ σ F radius regularity clearance anchorCap visitorCap e := by
  ext k
  rw [canonicalSubperiodClosedCutoffEdges, mem_cutoffEdges, mem_cutoffEdges]
  rfl

def canonicalSubperiodCutoffEndpointModel (e : SubperiodFrozenMarkExterior b F) :
    OpenArmEndpointModel {i : Fin b.particles // i ∉ F} (Torus b.side) (RemainingArm F) E (fun _ ↦ Arm) :=
  { model e with
    edges := canonicalSubperiodClosedCutoffEdges b (r := r) τ σ F radius regularity clearance anchorCap visitorCap e }

local notation "cutModel" => canonicalSubperiodCutoffEndpointModel b v hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill

theorem canonicalSubperiodCutoffEndpointModel_degree_le (hRadius : 0 ≤ radius)
    (e : SubperiodFrozenMarkExterior b F) (j : RemainingArm F) :
    (((cutModel e).edges).filter fun k ↦ j ∈ (cutModel e).ends k).card ≤ anchorCap :=
  cutoffEdges_degree_le closedData τ σ F (canonicalSubperiodArmRecord b F (e, 0)).1 hRadius j

set_option maxHeartbeats 1000000 in
/-- After weighting by their actual individual masses, the two closed
endpoint models are evaluated on the same confined physical trajectories.
Zero accepted masses give zero on both sides. -/
theorem canonicalSubperiodCutoffEndpointModel_complements_ae (hRange : confinementRange v ≤ radius)
    (e : SubperiodFrozenMarkExterior b F) (u : UnfrozenMarkPositions b F) :
    let W (j : RemainingArm F) := canonicalSubperiodRecordedArmDensity b v hr τ σ Finset.univ F radius
      regularity clearance anchorCap visitorCap baseline fill j (e, u (canonicalSubperiodRemainingPair b F j))
    ∀ᵐ a ∂(∏ j, W j) • (model e).sample u,
      (∏ k : E, ENNReal.ofReal (1 - deficit τ σ F v r k (fun j ↦ a j.val))) =
        ∏ k ∈ (cutModel e).edges, ENNReal.ofReal (1 - deficit τ σ F v r k (fun j ↦ a j.val)) := by
  intro W
  let z := (splitCanonicalSubperiodFrozenMarks b F).symm (e, u)
  let D := closedData
  let G := D.dynamicGeometry baseline
  let T := G.allowedArms Finset.univ F D.markPosition fill z
  let raw (j : RemainingArm F) (a : Arm) :=
    canonicalSubperiodLiftedFactor b v r τ σ F 0 (.inr (.inl j)) e.2 (fun _ ↦ a) *
    canonicalSubperiodLiftedFactor b v r τ σ F 1 (.inr (.inl j)) e.2 (fun _ ↦ a)
  let K (j : RemainingArm F) := canonicalSubperiodLiftKernel b hr τ σ j.val z.1
  let w (j : RemainingArm F) := (T j).indicator (raw j)
  let h (j : RemainingArm F) := canonicalSubperiodArmHeat b r τ σ e.1.1 j.val
    (u (canonicalSubperiodRemainingPair b F j))
  let μ (j : RemainingArm F) := (K j).withDensity (w j)
  have (j : RemainingArm F) : IsProbabilityMeasure (K j) := inferInstanceAs
    (IsProbabilityMeasure (canonicalSubperiodLiftKernel b hr τ σ j.val z.1))
  have hBound (j : RemainingArm F) (a : Arm) : w j a ≤ 1 := by
    let read (_ : Fin b.particles × Fin 2) (_ : Unit) (a : Arm) := openArmPinnedSamplePath b.side r a.2
    have hHalf (d : Fin 2) : canonicalSubperiodLiftedFactor b v r τ σ F d (.inr (.inl j)) e.2 (fun _ ↦ a) ≤ 1 :=
      (subperiodArmPieces F d (subperiodCanonicalAssignment τ σ d) read
        (fun _ ↦ (measurable_openArmPinnedSamplePath b.side r).comp measurable_snd.snd)).factor_le_one
          subperiodArmInterval v r (.inr (.inl j)) ((), e.2) (fun _ ↦ a)
    exact (indicator_le_self' (fun _ _ ↦ bot_le) a).trans (mul_le_one' (hHalf 0) (hHalf 1))
  have (j : RemainingArm F) : IsFiniteMeasure (μ j) := by
    refine isFiniteMeasure_of_le (K j) ((withDensity_mono (Filter.Eventually.of_forall (hBound j))).trans ?_)
    exact le_of_eq withDensity_one
  have hT (j : RemainingArm F) : MeasurableSet (T j) := measurable_prodMk_left
    (G.measurableSet_recordedSectionArmAllowed Finset.univ F D.markPosition D.measurable_markPositions fill j)
  have hw (j : RemainingArm F) : Measurable (w j) := by
    let prepare (a : Arm) : (FrozenArm F → Arm) × (RemainingArm F → Arm) := (e.2, fun _ ↦ a)
    have hp : Measurable prepare := measurable_const.prodMk (measurable_pi_iff.mpr fun _ ↦ measurable_id)
    have hHalf (d : Fin 2) : Measurable (fun a ↦ canonicalSubperiodLiftedFactor b v r τ σ F d
        (.inr (.inl j)) (prepare a).1 (prepare a).2) :=
      (measurable_canonicalSubperiodLiftedFactor b v r τ σ F d (.inr (.inl j))).comp hp
    exact ((hHalf 0).mul (hHalf 1)).indicator (hT j)
  let pin (j : RemainingArm F) := subperiodOuterArmEndpoint b τ σ (subperiodCanonicalAssignment τ σ) j.val z.1
  have hPin (j : RemainingArm F) : (pin j).1 0 = observedAnchor D τ σ F z.1 j := by
    unfold pin
    rw [subperiodOuterArmEndpoint_canonical]
    rfl
  have hAC (j : RemainingArm F) : μ j ≪
      ((openArmTaggedLiftedPinnedKernel (subperiodCanonicalAnchorTag τ σ j.val) b.side hr (pin j)).restrict (T j)) := by
    change (K j).withDensity ((T j).indicator (raw j)) ≪ (K j).restrict (T j)
    rw [withDensity_indicator (hT j)]
    exact withDensity_absolutelyContinuous _ _
  have hA := prod_deficit_complements_eq_cutoff_ae D τ σ F v hRange hr baseline fill z.1 z.2 pin hPin μ hAC
  rw [cutoffEdges_canonicalSubperiodRecord_eq] at hA
  have hProd : Measure.pi μ = (Measure.pi K).withDensity (fun a ↦ ∏ j, w j (a j)) :=
    prodMeasure_withDensity_eq K w hw
  have hScale : (∏ j, W j) • (model e).sample u =
      (∏ j, h j) • (Measure.pi K).withDensity (fun a ↦ ∏ j, w j (a j)) :=
    canonicalSubperiodEndpointModel_smul_sample_eq_actual b v hr τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill e u
  rw [hScale, ← hProd]
  exact Measure.ae_smul_measure hA _

private theorem lintegral_comp_ofReal_eq {I X V J A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [Fintype V] [DecidableEq V] (m : OpenArmEndpointModel I X V J (fun _ ↦ A)) (u : I → X) :
    (∫⁻ a, ∏ j ∈ m.edges, ENNReal.ofReal (1 - m.deficit j (fun k ↦ a k.val)) ∂m.sample u) =
      ENNReal.ofReal (m.interactionWeight u) := by
  let g (a : V → A) : ℝ := ∏ j ∈ m.edges, (1 - m.deficit j (fun k ↦ a k.val))
  have hg : Measurable g := Finset.measurable_prod _ fun j _ ↦ measurable_const.sub
    ((m.measurable_deficit j).comp (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.val))
  have h₀ (a : V → A) : 0 ≤ g a := Finset.prod_nonneg (fun j _ ↦ sub_nonneg.mpr (m.deficit_le_one j _))
  have h₁ (a : V → A) : g a ≤ 1 := Finset.prod_le_one₀
    (fun j _ ↦ sub_nonneg.mpr (m.deficit_le_one j _)) (fun j _ ↦ sub_le_self _ (m.deficit_nonneg j _))
  have : IsProbabilityMeasure (m.sample u) := m.markov.isProbabilityMeasure u
  have hInt : Integrable g (m.sample u) := Integrable.of_bound hg.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun a ↦ by rw [Real.norm_of_nonneg (h₀ a)]; exact h₁ a)
  calc
    _ = ∫⁻ a, ENNReal.ofReal (g a) ∂m.sample u := by
      apply lintegral_congr
      intro a
      exact (ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ sub_nonneg.mpr (m.deficit_le_one j _))).symm
    _ = _ := (ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall h₀)).symm

/-- The physical terminal moment can use the bounded-degree endpoint
model with the same individual endpoint factors. -/
theorem canonicalSubperiodCutoffEndpointModel_weighted_moment_eq (hRange : confinementRange v ≤ radius)
    (e : SubperiodFrozenMarkExterior b F) (u : UnfrozenMarkPositions b F) :
    let W (j : RemainingArm F) := canonicalSubperiodRecordedArmDensity b v hr τ σ Finset.univ F radius
      regularity clearance anchorCap visitorCap baseline fill j (e, u (canonicalSubperiodRemainingPair b F j))
    (∏ j, W j) * ENNReal.ofReal ((model e).interactionWeight u) =
      (∏ j, W j) * ENNReal.ofReal ((cutModel e).interactionWeight u) := by
  intro W
  have hAe := canonicalSubperiodCutoffEndpointModel_complements_ae b v hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill hRange e u
  rw [← lintegral_comp_ofReal_eq (model e) u, ← lintegral_comp_ofReal_eq (cutModel e) u]
  rw [← smul_eq_mul, ← lintegral_smul_measure, ← smul_eq_mul, ← lintegral_smul_measure]
  exact lintegral_congr_ae hAe

end
end BoseEinstein
