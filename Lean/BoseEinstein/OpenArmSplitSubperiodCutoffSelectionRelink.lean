import BoseEinstein.OpenArmSubperiodRelinkExpansion
import BoseEinstein.OpenArmSplitSubperiodEndpointRelink

/-! # The physical split selection coefficient follows the retained anchors -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OpenArmFreezeContext OAI.HardSphere CanonicalSubperiodPair

noncomputable section

variable (b : Box) (root : Fin b.particles) (v : Interaction) {r : ℝ} (hr : 0 < r)
variable (τ σ τ' σ' : Equiv.Perm (Fin b.particles))
variable (F : Finset (Fin b.particles)) (hRoot : root ∉ F)
variable (hFrozen : ∀ d i, i ∈ F →
  (subperiodCanonicalAssignment τ σ d).symm i = (subperiodCanonicalAssignment τ' σ' d).symm i)
variable (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
variable (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
variable (fill : SubperiodSplitArm b)

local notation "Z" => SubperiodSplitFrozenArray b root F
local notation "X" => Torus b.side
local notation "I" => SubperiodSplitEndpointIndex root F
local notation "V" => RemainingArm F
local notation "Arm" => SubperiodSplitArm b
local notation "renameArm" => subperiodRelinkRemainingArm τ σ τ' σ' F hFrozen
local notation "renameEdge" => relinkEdge τ σ τ' σ' F hFrozen
local notation "geom" => subperiodSplitFreezeData b root 0 0 r radius regularity clearance anchorCap visitorCap
local notation "modelAt" => fun first second ↦ subperiodSplitEndpointModel b root v hr first second Finset.univ F
    radius regularity clearance anchorCap visitorCap baseline fill

include hRoot in
/-- Once the selected physical pins are matched, arbitrary free split
endpoints may be changed without changing the corresponding coefficient. -/
theorem subperiodSplitEndpointModel_selectionWeight_relink
    (z : Z) (edges : Finset (Edge τ σ F)) (u u' : I → X) (q : ℝ) (s : V → Bool)
    (hSelected : ∀ j, s j = true →
      u (subperiodSplitEndpointIndex b root F j) = u' (subperiodSplitEndpointIndex b root F (renameArm j))) :
    ((modelAt τ' σ') (edges.map (renameEdge).toEmbedding) z).selectionWeight q (s ∘ (renameArm).symm) u' =
      ((modelAt τ σ) edges z).selectionWeight q s u := by
  let E' := edges.map (renameEdge).toEmbedding
  let m := (modelAt τ σ) edges z
  let m' := (modelAt τ' σ') E' z
  have hMarginal (j : V) (hj : s j = true) : (m.sample u).map (fun a : V → Arm ↦ a j) =
      (m'.sample u').map (fun a : V → Arm ↦ a (renameArm j)) :=
    subperiodSplitEndpointModel_map_eval_relink b root v hr τ σ τ' σ' F hRoot hFrozen radius regularity clearance
      anchorCap visitorCap baseline fill z edges E' u u' j (hSelected j hj)
  exact CanonicalSubperiodPair.selectionWeight_relink τ σ τ' σ' F hFrozen v r (m.sample u) (m'.sample u')
    edges q s (m.independent u) (m'.independent u') hMarginal

include hRoot in
/-- The exact coefficient of the actual bounded-degree split model
depends only on the selected endpoint pins at their original anchors. -/
theorem subperiodSplitCutoffSelectionWeight_relink
    (z : Z) (u u' : I → X) (q : ℝ) (s : V → Bool)
    (hSelected : ∀ j, s j = true →
      u (subperiodSplitEndpointIndex b root F j) = u' (subperiodSplitEndpointIndex b root F (renameArm j))) :
    ((modelAt τ' σ') (cutoffEdges geom τ' σ' F z.1) z).selectionWeight q (s ∘ (renameArm).symm) u' =
      ((modelAt τ σ) (cutoffEdges geom τ σ F z.1) z).selectionWeight q s u := by
  have hCut := cutoffEdges_map_relink τ σ τ' σ' F hFrozen geom geom z.1 z.1 (fun _ ↦ rfl) rfl rfl
  rw [← hCut]
  exact subperiodSplitEndpointModel_selectionWeight_relink b root v hr τ σ τ' σ' F hRoot hFrozen
    radius regularity clearance anchorCap visitorCap baseline fill z (cutoffEdges geom τ σ F z.1) u u' q s hSelected

end
end BoseEinstein
