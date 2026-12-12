import BoseEinstein.OpenArmSubperiodRelinkInteraction
import BoseEinstein.OpenArmSubperiodCutoffGraph

/-! # Relinking leaves the observed cutoff graph unchanged -/

namespace BoseEinstein.CanonicalSubperiodPair

open OpenArmFreezeContext OAI.HardSphere

noncomputable section

variable {b : Box} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable (τ σ τ' σ' : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
variable (hFrozen : ∀ d i, i ∈ F →
  (subperiodCanonicalAssignment τ σ d).symm i = (subperiodCanonicalAssignment τ' σ' d).symm i)

local notation "A" => subperiodRelinkRemainingArm τ σ τ' σ' F hFrozen
local notation "R" => relinkEdge τ σ τ' σ' F hFrozen

theorem ends_relinkEdge (e : Edge τ σ F) :
    ends τ' σ' F (R e) = (ends τ σ F e).map (A).toEmbedding := by
  simp only [ends, relinkEdge_left, relinkEdge_right, Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply]

theorem mem_ends_relinkEdge (e : Edge τ σ F) (j : RemainingArm F) :
    A j ∈ ends τ' σ' F (R e) ↔ j ∈ ends τ σ F e := by
  rw [ends_relinkEdge, Finset.mem_map_equiv, Equiv.symm_apply_apply]

variable (D : OpenArmSubperiodFreezeData Ω (Fin b.particles) (Fin b.particles) b.side)
variable (D' : OpenArmSubperiodFreezeData Ω' (Fin b.particles) (Fin b.particles) b.side)
variable (ω : Ω) (ω' : Ω')
variable (hAnchors : ∀ j, D.anchorPosition ω j = D'.anchorPosition ω' j)

include hAnchors in
theorem observedAnchor_relink (j : RemainingArm F) :
    observedAnchor D' τ' σ' F ω' (A j) = observedAnchor D τ σ F ω j := by
  unfold observedAnchor
  rw [show subperiodCanonicalAnchorTag τ' σ' (A j).val = subperiodCanonicalAnchorTag τ σ j.val from
    subperiodCanonicalAnchorTag_relink τ σ τ' σ' j.val, hAnchors]

variable (hRadius : D.r = D'.r)

include hAnchors hRadius in
theorem anchorNeighbors_relink (j : RemainingArm F) :
    anchorNeighbors D' τ' σ' F ω' (A j) = anchorNeighbors D τ σ F ω j := by
  ext i
  simp only [anchorNeighbors, Finset.mem_filter, Finset.mem_univ, true_and,
    observedAnchor_relink τ σ τ' σ' F hFrozen D D' ω ω' hAnchors j]
  have hSide : (A j).val.2 = j.val.2 := rfl
  rw [hSide, hAnchors, hRadius]

variable (hCap : D.anchorCap = D'.anchorCap)

include hAnchors hRadius hCap in
theorem mem_cutoffEdges_relinkEdge (e : Edge τ σ F) :
    R e ∈ cutoffEdges D' τ' σ' F ω' ↔ e ∈ cutoffEdges D τ σ F ω := by
  simp only [mem_cutoffEdges, relinkEdge_left, relinkEdge_right,
    observedAnchor_relink τ σ τ' σ' F hFrozen D D' ω ω' hAnchors,
    anchorNeighbors_relink τ σ τ' σ' F hFrozen D D' ω ω' hAnchors hRadius, hRadius, hCap]

include hAnchors hRadius hCap in
theorem cutoffEdges_map_relink :
    (cutoffEdges D τ σ F ω).map (R).toEmbedding = cutoffEdges D' τ' σ' F ω' := by
  ext e'
  obtain ⟨e, rfl⟩ := (R).surjective e'
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply,
    mem_cutoffEdges_relinkEdge τ σ τ' σ' F hFrozen D D' ω ω' hAnchors hRadius hCap]

include hAnchors hRadius hCap in
/-- Corresponding arms have identical incident edge lists under the
physical relinking equivalence. -/
theorem cutoffEdges_incident_map_relink (j : RemainingArm F) :
    ((cutoffEdges D τ σ F ω).filter fun e ↦ j ∈ ends τ σ F e).map (R).toEmbedding =
      (cutoffEdges D' τ' σ' F ω').filter fun e ↦ A j ∈ ends τ' σ' F e := by
  ext e'
  obtain ⟨e, rfl⟩ := (R).surjective e'
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_filter, Finset.mem_filter,
    mem_cutoffEdges_relinkEdge τ σ τ' σ' F hFrozen D D' ω ω' hAnchors hRadius hCap,
    mem_ends_relinkEdge τ σ τ' σ' F hFrozen]

include hAnchors hRadius hCap in
theorem cutoffEdges_degree_relink (j : RemainingArm F) :
    ((cutoffEdges D τ σ F ω).filter fun e ↦ j ∈ ends τ σ F e).card =
      ((cutoffEdges D' τ' σ' F ω').filter fun e ↦ A j ∈ ends τ' σ' F e).card := by
  rw [← cutoffEdges_incident_map_relink τ σ τ' σ' F hFrozen D D' ω ω' hAnchors hRadius hCap,
    Finset.card_map]

end
end BoseEinstein.CanonicalSubperiodPair
