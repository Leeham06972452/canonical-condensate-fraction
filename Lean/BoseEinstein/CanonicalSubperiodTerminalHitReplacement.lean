import BoseEinstein.CanonicalSubperiodTerminalNativeWeightsRelink
import BoseEinstein.DeletionTransportTorusCoordinateMarginal

/-! # Replacement of a physical terminal hit probability by its unary weight -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (j : CanonicalSubperiodPairStratum b)
  (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "F" => Subtype.val (Sigma.fst (Sigma.fst j))
local notation "s" => Sigma.snd (Sigma.fst j)
local notation "D" => subperiodSplitRecordedMarkSet b F s
local notation "τ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd j))
local notation "σ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd (Sigma.snd j)))
local notation "π" => Sigma.snd (Sigma.snd (Sigma.snd j))
local notation "Pos" => Torus b.side
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "Live" => {i : Fin b.particles // i ∉ F}
local notation "initial" => canonicalRepresentativeFreeAnchors D τ
local notation "ac" => Equiv.symm (canonicalFreeAssignmentPairNames D τ σ) (π, initial)
local notation "R[" c "]" => canonicalSubperiodPairCellNamedRetained b j initial c
local notation "out[" c "]" => canonicalSubperiodPairCellExteriorEquiv b j initial c
local notation "pos[" c "]" => canonicalSubperiodPairCellRetainedPositionsEquiv b j initial c
local notation "cells[" c "]" => canonicalSubperiodPairCellNamedCells b j initial c
local notation "lift[" c "]" => canonicalSubperiodPairCellRetainedEquiv b j initial c
local notation "η" => canonicalSubperiodTerminalCellMarginal v l hr radius regularity clearance anchorCap
  visitorCap baseline fill
local notation "Γ" => canonicalSubperiodTerminalGibbsKernel b j v l hr radius regularity clearance anchorCap
  visitorCap baseline fill
local notation "unary" => canonicalSubperiodRetainedUnary b v hr (Subtype.val (Prod.fst ac))
  (Subtype.val (Prod.snd ac)) F radius regularity clearance anchorCap visitorCap baseline fill
local notation "native" => canonicalSubperiodPairCellEndpointUnary b j v hr radius regularity clearance anchorCap
  visitorCap baseline fill

set_option maxHeartbeats 800000 in
/-- On the actual retained Gibbs law, the conditional probability of a
terminal hit is within the unary bound times the active exclusion volume. -/
theorem canonicalSubperiodPairCellHitProbability_sub_unary_le_ae
    (hl : 0 < l) (hSide : r ≤ b.side.val ^ 2) (q : ℝ)
    {m : ℕ} (hm : 0 < m) (c : CanonicalSubperiodPairCellCode b j m)
    {Q : Set Pos} (hQ : MeasurableSet Q) {M : ℝ} {degree : ℕ} (hM : 0 ≤ M) (hs : 0 ≤ clearance)
    (hSmall : M * ((degree : ℝ) * (4 * Real.pi * clearance ^ 3)) < 1) :
    let bad (x y : Pos) := torusDistance b.side x y ≤ clearance
    let anchor (e : Obs) (i : Live) := canonicalSubperiodRouteAnchor b ac.1.val ac.2.val F e i
    (∀ᵐ p ∂η q hm ⟨j, c⟩, let e := out[c].symm p;
      (∀ i x, unary e.1 i x ≠ 0 → torusDistance b.side (anchor e.1 i) x ≤ 6 * radius) ∧
      ∀ i : R[c],
        let g := deletionRetainedPositionUnary R[c] bad (unary e.1) e.2 i
        Integrable g volume ∧ 0 < (∫ x, g x) ∧
        (∀ᵐ x ∂(volume : Measure Pos), deletionNormalizedDensity volume g x ≤ M) ∧
        (deletionIncidentEdges (deletionTorusAnchorEdges b.side (fun i : R[c] ↦ anchor e.1 i.val)
          radius clearance) i).card ≤ degree) →
    ∀ᵐ p ∂η q hm ⟨j, c⟩, ∀ a : c.1,
      |(∫ x in Q, deletionNormalizedDensity volume (native c p a) x) -
        (Γ hl hSide q hm c p).real {u | u a ∈ Q}| ≤ M * ((degree : ℝ) * (4 * Real.pi * clearance ^ 3)) := by
  intro bad anchor hLocal
  have hGibbs := canonicalSubperiodTerminalRepresentativeKernel_eq_rawGibbs_ae b j v l hr radius regularity
    clearance anchorCap visitorCap baseline fill hl hSide q hm c
  filter_upwards [hLocal, hGibbs] with p hp hRep
  let e := out[c].symm p
  let R := R[c]
  let g := deletionRetainedPositionUnary R bad (unary e.1) e.2
  let P := canonicalSubperiodTerminalRepresentativeRawGibbs b j v hr radius regularity clearance anchorCap
    visitorCap baseline fill c e
  have hUnary (i : Live) : Measurable (unary e.1 i) := by
    have hJoint : Measurable (fun p : Obs × Pos ↦ unary p.1 i p.2) :=
      measurable_canonicalSubperiodRetainedUnary b v hr ac.1.val ac.2.val F radius regularity clearance anchorCap
        visitorCap baseline fill i
    have hSection : Measurable (fun x : Pos ↦ (e.1, x)) := measurable_const.prodMk measurable_id
    change Measurable ((fun p : Obs × Pos ↦ unary p.1 i p.2) ∘ fun x : Pos ↦ (e.1, x))
    exact hJoint.comp hSection
  have hUnary₀ (i : Live) (x : Pos) : 0 ≤ unary e.1 i x := by
    unfold canonicalSubperiodRetainedUnary
    exact indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _
  have hProb : IsProbabilityMeasure P := by
    change IsProbabilityMeasure
      (canonicalSubperiodTerminalRepresentativeRawGibbs b j v hr radius regularity clearance anchorCap
        visitorCap baseline fill c (out[c].symm p))
    rw [← hRep]
    have := isMarkovKernel_canonicalSubperiodTerminalRepresentativeKernel b j v l hr radius regularity clearance
      anchorCap visitorCap baseline fill hl hSide q hm c
    infer_instance
  intro a
  let i := lift[c] a
  have hNativeUnary : native c p a = g i := by
    rw [canonicalSubperiodPairCellEndpointUnary_eq_representative]
    change (deletionRetainedPositionMask R bad e.2).indicator ((cells[c] i.val).indicator (unary e.1 i.val)) =
      (deletionRetainedPositionMask R bad e.2).indicator (unary e.1 i.val)
    rw [canonicalSubperiodPairCellNamedCells_retained_univ b j c i]
    simp only [indicator_univ]
  have hMap : Γ hl hSide q hm c p = P.map (pos[c]) := by
    unfold canonicalSubperiodTerminalGibbsKernel
    rw [Kernel.comap_apply, Kernel.map_apply _ (pos[c]).measurable, hRep]
  have hNativeMeasure : (Γ hl hSide q hm c p).real {u | u a ∈ Q} = P.real {u | u i ∈ Q} := by
    have hCell : MeasurableSet {u : c.1 → Pos | u a ∈ Q} := (measurable_pi_apply a) hQ
    rw [hMap, measureReal_def, measureReal_def, Measure.map_apply (pos[c]).measurable hCell]
    rfl
  rw [hNativeMeasure, hNativeUnary]
  exact deletionRetainedTorusCoordinateMarginal_sub_le b.side R (anchor e.1) radius clearance hs
    (unary e.1) e.2 hUnary hUnary₀ hp.1 i hQ hM hSmall hProb
    (fun a ↦ ⟨(hp.2 a).1, (hp.2 a).2.1⟩) (hp.2 i).2.2.1 (hp.2 i).2.2.2

end
end BoseEinstein
