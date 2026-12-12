import BoseEinstein.SparseProbeWarmAggregateGain
import BoseEinstein.SparseProbeAnchorContactBudget

/-! Retained old labels depend on the cut records. That lets the
conditional physical comparison use the original retained labels. -/

namespace BoseEinstein

open Set MeasureTheory MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

noncomputable section

/-- A canonical record carrying prescribed cut configurations. The noise
field is immaterial when a test depends only on the cut records. -/
def sparseProbeEndpointRecord (b : Box) (σ : Equiv.Perm (Fin b.particles)) (e : LabelledEndpoints b) :
    CanonicalLoopSample b :=
  let β : LoopBranch b := (fun _ ↦ 0, fun _ ↦ ContinuousMap.const _ 0)
  (σ, e, β, β)

theorem measurable_sparseProbeEndpointRecord (b : Box) (σ : Equiv.Perm (Fin b.particles)) :
    Measurable (sparseProbeEndpointRecord b σ) :=
  measurable_const.prodMk (measurable_id.prodMk measurable_const)

/-- A retained-root test evaluated on chronological paths reads only the
permutation and their two endpoint configurations. -/
def sparseProbeWarmEndpointOldTest {J : Type*} (b : Box)
    (roots : J → CanonicalLoopSample b → Finset (Fin b.particles)) (i : J) (r : Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (p : LabelledEndpoints b × WholePeriodPathArray b) : ℝ≥0∞ :=
  if r ∈ roots i (sparseProbeEndpointRecord b σ p.1) then 1 else 0

theorem measurable_sparseProbeWarmEndpointOldTest {J : Type*} (b : Box)
    (roots : J → CanonicalLoopSample b → Finset (Fin b.particles))
    (hRoots : ∀ i r, MeasurableSet {p | r ∈ roots i p}) (i : J) (r : Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) : Measurable (sparseProbeWarmEndpointOldTest b roots i r σ) :=
  measurable_const.ite (((measurable_sparseProbeEndpointRecord b σ).comp measurable_fst) (hRoots i r))
    measurable_const

theorem sparseProbeWarmEndpointOldTest_le_one {J : Type*} (b : Box)
    (roots : J → CanonicalLoopSample b → Finset (Fin b.particles)) (i : J) (r : Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (p : LabelledEndpoints b × WholePeriodPathArray b) :
    sparseProbeWarmEndpointOldTest b roots i r σ p ≤ 1 := by
  unfold sparseProbeWarmEndpointOldTest
  split <;> simp

theorem sparseProbeWarmEndpointOldTest_chronological {J : Type*} (b : Box) (T : Temperature)
    (roots : J → CanonicalLoopSample b → Finset (Fin b.particles))
    (hEnds : ∀ i (p : CanonicalLoopSample b), roots i (sparseProbeEndpointRecord b p.1 p.2.1) = roots i p)
    (i : J) (r : Fin b.particles) (p : CanonicalLoopSample b) :
    sparseProbeWarmEndpointOldTest b roots i r p.1
      (fixedTwoCutChronologicalPaths b (sparseWholePeriodHalfTime T) (Equiv.refl _) p.1 p.2) =
      if r ∈ roots i p then 1 else 0 := by
  change (if r ∈ roots i (sparseProbeEndpointRecord b p.1 p.2.1) then _ else _) = _
  rw [hEnds]

namespace OpenArmWholePeriodStitch

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- A conditional old-root mass vanishes when the old-root test is zero
throughout the reconstructed fibre. -/
theorem sparseWholePeriodRootMass_eq_zero_of_fibre (root : s.Active) (v : Interaction)
    (f : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞)
    (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray)
    (h : ∀ x ω, f (s.reconstruct (s.sparseRootInsert root z x, (ξ, ω))) = 0) :
    s.sparseWholePeriodRootMass root v f z ξ = 0 := by
  have hFull (x : Torus b.side) (ω : s.ArmArray) :
      s.fullArmTest v f (s.sparseRootInsert root z x) ω ξ = 0 := by
    change wholePeriodChronologicalInteraction b v s.halfTime.val
      (s.reconstruct (s.sparseRootInsert root z x, (ξ, ω))).2 *
        f (s.reconstruct (s.sparseRootInsert root z x, (ξ, ω))) = 0
    rw [h, mul_zero]
  simp only [sparseWholePeriodRootMass, hFull, lintegral_zero, mul_zero]

end OpenArmWholePeriodStitch

end
end BoseEinstein
