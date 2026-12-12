import BoseEinstein.StaticProbeRootContactUnion
import BoseEinstein.SparseProbeBathContact

/-! Physical direct-root bath contact restricted to a covering mesh of time bins. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open OpenArmFreezeContext
open scoped ENNReal

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

/-- Read the proposed root and its chosen frozen bath arm on the same physical bin. -/
def staticProbeRootBathBinPaths (b : Box) (t : ℝ) (root : Fin b.particles)
    (frozen : FrozenArm (Frozen root) → CanonicalSubperiodLift b) (j : FrozenArm (Frozen root))
    (c : OpenArmCutInterval) (live : RemainingArm (Frozen root) → CanonicalSubperiodLift b) :
    ConfigurationPath 1 b.side × ConfigurationPath 1 b.side :=
  (c.piecePath (b.withParticles 1) 0
    (openArmPinnedSamplePath b.side t (live (subperiodRootArmEquiv b root j.val.2)).2),
   c.piecePath (b.withParticles 1) 0 (openArmPinnedSamplePath b.side t (frozen j).2))

/-- A contact on the full replaced arc has a witness on one of its covering time bins. -/
theorem staticProbeRootBathContactAt_subset_iUnion_bins {I : Type*} (b : Box) (R t : ℝ)
    (root : Fin b.particles) (frozen : FrozenArm (Frozen root) → CanonicalSubperiodLift b)
    (j : FrozenArm (Frozen root)) (bins : I → OpenArmCutInterval)
    (hCover : ∀ s : Time, ∃ i, s ∈ (bins i).whole) :
    staticProbeRootBathContactAt b R t root frozen j ⊆
      ⋃ i, staticProbeRootBathBinPaths b t root frozen j (bins i) ⁻¹' sparseProbeBinContact b.side R := by
  intro live h
  obtain ⟨s, hContact⟩ := h
  obtain ⟨i, hi⟩ := hCover s
  refine mem_iUnion.mpr ⟨i, (bins i).localTime s, ?_⟩
  dsimp only [staticProbeRootBathBinPaths]
  rw [OpenArmCutInterval.piecePath_apply, OpenArmCutInterval.piecePath_apply,
    (bins i).globalTime_localTime hi]
  exact hContact

/-- The actual proposal rejection is at most the sum of its measurable contact
costs with each frozen bath arm on each time bin. -/
theorem staticProbeRootDirectProposal_rejected_le_sum_bins {I : Type*} [Fintype I]
    (b : Box) (rad : {a : ℝ // 0 < a}) (t : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) (D : Set (Torus b.side))
    (y₀ y₁ : Torus b.side → Point) (bins : I → OpenArmCutInterval)
    (hCover : ∀ s : Time, ∃ i, s ∈ (bins i).whole) :
    let μ := staticProbeRootDirectProposal b D
    let A (p : Torus b.side × (Bridge.Noise × Bridge.Noise)) :=
      staticProbeRootDirectSample b τ σ root e (y₀ p.1) (y₁ p.1) p.2
    μ (A ⁻¹' (staticProbeRootBathClear b rad t τ σ root e.2)ᶜ) ≤
      ∑ j, ∑ i, μ ((staticProbeRootBathBinPaths b t root e.2 j (bins i) ∘ A) ⁻¹'
        sparseProbeBinContact b.side rad.val) := by
  intro μ A
  refine (staticProbeRootDirectProposal_rejected_le_sum_contactAt b rad t τ σ root e D y₀ y₁).trans ?_
  apply Finset.sum_le_sum
  intro j _
  refine (measure_mono (preimage_mono (staticProbeRootBathContactAt_subset_iUnion_bins
    b rad.val t root e.2 j bins hCover))).trans ?_
  rw [preimage_iUnion]
  exact measure_iUnion_fintype_le μ _

end
end BoseEinstein
