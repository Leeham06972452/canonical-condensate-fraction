import BoseEinstein.StaticProbeRootBathSeparation
import BoseEinstein.StaticProbeRootSurvivalLoss

/-! The sum of the physical equal-time bath contact tests bounds the rejected proposal mass. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open OpenArmFreezeContext
open scoped ENNReal

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

/-- The proposed root contacts one actual frozen arm at a common time on its own half. -/
def staticProbeRootBathContactAt (b : Box) (R t : ℝ) (root : Fin b.particles)
    (frozen : FrozenArm (Frozen root) → CanonicalSubperiodLift b) (j : FrozenArm (Frozen root)) :
    Set (RemainingArm (Frozen root) → CanonicalSubperiodLift b) :=
  {a | ∃ s : Time, torusDistance b.side
      (openArmPinnedSamplePath b.side t (a (subperiodRootArmEquiv b root j.val.2)).2 s 0)
      (openArmPinnedSamplePath b.side t (frozen j).2 s 0) ≤ R}

theorem measurableSet_staticProbeRootBathContactAt (b : Box) (R t : ℝ) (root : Fin b.particles)
    (frozen : FrozenArm (Frozen root) → CanonicalSubperiodLift b) (j : FrozenArm (Frozen root)) :
    MeasurableSet (staticProbeRootBathContactAt b R t root frozen j) := by
  let S : Set (Time × Time) := {s | s.1 = s.2}
  let P (a : RemainingArm (Frozen root) → CanonicalSubperiodLift b) :=
    (openArmPinnedSamplePath b.side t (a (subperiodRootArmEquiv b root j.val.2)).2,
      openArmPinnedSamplePath b.side t (frozen j).2)
  have hP : Measurable P := ((measurable_openArmPinnedSamplePath b.side t).comp
    (measurable_snd.comp (measurable_pi_apply (subperiodRootArmEquiv b root j.val.2)))).prodMk measurable_const
  have hSet : staticProbeRootBathContactAt b R t root frozen j =
      P ⁻¹' openArmCanonicalContact b.side (fun _ ↦ S) R := by
    ext a
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨0, (s, s), rfl, hs⟩
    · rintro ⟨n, ⟨s, t'⟩, hs, hContact⟩
      change s = t' at hs
      subst t'
      exact ⟨s, hContact⟩
  rw [hSet]
  exact (measurableSet_openArmCanonicalContact b.side (fun _ ↦ isClosed_eq continuous_fst continuous_snd) R).preimage hP

/-- Failure of the physical hard-sphere test has a contact witness in a frozen bath arm. -/
theorem compl_staticProbeRootBathClear_subset_iUnion_contactAt (b : Box) (rad : {a : ℝ // 0 < a}) (t : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    (frozen : FrozenArm (Frozen root) → CanonicalSubperiodLift b) :
    (staticProbeRootBathClear b rad t τ σ root frozen)ᶜ ⊆
      ⋃ j, staticProbeRootBathContactAt b rad.val t root frozen j := by
  intro a ha
  by_contra h
  apply ha
  refine staticProbeRootBathClear_of_equalTime_separation b rad t τ σ root frozen a ?_
  intro d j hj s
  subst d
  apply lt_of_not_ge
  intro hs
  exact h (mem_iUnion.mpr ⟨j, s, hs⟩)

/-- The rejected physical proposal mass is bounded by the summed contact
mass against individual frozen arms. No independence of anchors and bath is used. -/
theorem staticProbeRootDirectProposal_rejected_le_sum_contactAt (b : Box) (rad : {a : ℝ // 0 < a}) (t : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) (D : Set (Torus b.side))
    (y₀ y₁ : Torus b.side → Point) :
    let μ := staticProbeRootDirectProposal b D
    let A (p : Torus b.side × (Bridge.Noise × Bridge.Noise)) :=
      staticProbeRootDirectSample b τ σ root e (y₀ p.1) (y₁ p.1) p.2
    μ (A ⁻¹' (staticProbeRootBathClear b rad t τ σ root e.2)ᶜ) ≤
      ∑ j, μ (A ⁻¹' staticProbeRootBathContactAt b rad.val t root e.2 j) := by
  intro μ A
  refine (measure_mono (preimage_mono (compl_staticProbeRootBathClear_subset_iUnion_contactAt b rad t τ σ root e.2))).trans ?_
  rw [preimage_iUnion]
  exact measure_iUnion_fintype_le μ _

end
end BoseEinstein
