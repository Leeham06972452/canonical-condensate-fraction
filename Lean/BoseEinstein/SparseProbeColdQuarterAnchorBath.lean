import BoseEinstein.SparseProbeColdQuarterCenteredPaths
import BoseEinstein.SparseProbeColdQuarterBathMarginal
import BoseEinstein.SparseProbeWarmInitialProposalDrift
import BoseEinstein.SparseProbeWarmBathPrefixEscape

/-! The original retained cold anchors give the physical initial bath gap. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.GaussianPacking OpenArmFreezeContext
open scoped Classical ENNReal

open private measurableSet_sparseProbeBathEscapes from BoseEinstein.SparseProbeWarmBathPrefixEscape

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

/-- The anchors in the common incoming-arm family are the labelled cut
positions. The two labels differ even when replanting at the same mark. -/
theorem sparseProbeColdQuarterAnchor_read (b : Box) (τ σ : Equiv.Perm (Fin b.particles))
    (p : CanonicalSubperiodArmArray b) (root : Fin b.particles) (side : Fin 2) :
    staticProbeRootAnchor b τ σ root (p.1.1.1, p.1.2) side =
      (subperiodHalfAt p.1.2 side).1 ((subperiodCanonicalAssignment τ σ side).symm root) := rfl

/-- The exact anchor gate implies the cardinality cap in each of its
physical cells, even with a further source restriction on the old root. -/
theorem card_sparseProbeColdQuarterRetainedAnchorCell_le (b : Box) (τ σ : Equiv.Perm (Fin b.particles))
    (p : CanonicalSubperiodArmArray b) (roots : Finset (Fin b.particles))
    {J : Type*} [Fintype J] (cell : J → Set (Torus b.side))
    (near : Set (Torus b.side × Torus b.side)) (M : ℕ) (side : Fin 2) (c : J)
    (hGate : ∀ root ∈ roots, splitTiltedSubperiodArms b (Frozen root) p ∈
      quarterSubperiodAnchorPass b τ σ root cell near M) :
    (roots.filter (fun root ↦ staticProbeRootAnchor b τ σ root (p.1.1.1, p.1.2) side ∈ cell c)).card ≤ M := by
  let cut (d : Fin 2) := (subperiodHalfAt p.1.2 d).1
  let label (d : Fin 2) := (subperiodCanonicalAssignment τ σ d).symm
  have hGood : roots ⊆ sparseProbeGoodRoots roots cut label cell near M := by
    intro root hRoot
    exact mem_sparseProbeGoodRoots.mpr ⟨hRoot, hGate root hRoot⟩
  refine (Finset.card_le_card ?_).trans (card_sparseProbeGoodRoots_anchorCell_le roots cut label cell near M side c)
  intro root hRoot
  obtain ⟨hMem, hCell⟩ := Finset.mem_filter.mp hRoot
  exact Finset.mem_filter.mpr ⟨hGood hMem, hCell⟩

/-- Every frozen old path starts beyond the retained root's clearance on
the same tilted physical anchor cut. -/
theorem sparseProbeColdQuarterFrozenPrefix_start_gap_ae (b : Box) (v : Interaction) (l : ℝ)
    {t : ℝ} (ht : 0 < t) (τ σ : Equiv.Perm (Fin b.particles)) (w : Torus b.side → ℝ)
    {J : Type*} [Fintype J] (cell : J → Set (Torus b.side)) (M : ℕ) (gap : ℝ) (cutoff : Time) :
    ∀ᵐ p ∂staticProbeSubperiodLiftedBranch b v l ht τ σ w,
      ∀ root : Fin b.particles, ∀ side : Fin 2, ∀ j : Frozen root,
    let near := {z : Torus b.side × Torus b.side | torusDistance b.side z.1 z.2 ≤ gap}
    let e := (splitTiltedSubperiodArms b (Frozen root) p).1.1
    splitTiltedSubperiodArms b (Frozen root) p ∈ quarterSubperiodAnchorPass b τ σ root cell near M →
    gap < torusDistance b.side (staticProbeRootAnchor b τ σ root (p.1.1.1, p.1.2) side)
      (configurationPrefix 1 b.side cutoff (sparseProbeColdQuarterFrozenPath b t root e side j) 0 0) := by
  filter_upwards [sparseProbeQuarterSubperiodIncomingPath_pins_ae b v l ht τ σ w] with p hPin
  intro root side j near e hGate
  rw [sparseProbeColdQuarterFrozenPath_split]
  have hZero : prefixTime cutoff 0 = 0 := by
    apply Subtype.ext
    change (cutoff : ℝ) * 0 = 0
    ring
  change gap < torusDistance b.side (staticProbeRootAnchor b τ σ root (p.1.1.1, p.1.2) side)
    (sparseProbeQuarterSubperiodIncomingPath b t side p (prefixTime cutoff 0) j.val)
  rw [hZero, (hPin j.val side).1]
  simp only [sparseProbeColdQuarterAnchor_read]
  let cut := (subperiodHalfAt p.1.2 side).1
  let label := (subperiodCanonicalAssignment τ σ side).symm
  have hPass : sparseProbeAnchorPass cell near M cut (label root) := hGate side
  have hNe : j.val ≠ root := (Finset.mem_erase.mp j.property).1
  exact lt_of_not_ge (hPass.2 (label j.val) (fun h ↦ hNe (label.injective h)))

end
end BoseEinstein
