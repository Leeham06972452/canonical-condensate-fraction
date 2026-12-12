import BoseEinstein.LongProbePartitionRatioFieldDeletion
import BoseEinstein.ShortCycleOccupationIntegral

/-!
# Nonnegative probe fields under closed-cycle deletion

The field weight uses the physical occupation time in the two half
branches. Restriction to the bath removes nonnegative contributions from
both half branches, even when the second branch has permuted endpoints.
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The Feynman–Kac weight of the field `strength * 1_D`. -/
def longProbe_pathFieldWeight (b : Box) (t strength : ℝ) (σ : Equiv.Perm (Fin b.particles))
    (D : Set (Torus b.side)) (p : LoopPathSample b) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-strength * shortCycleOccupationTime b t σ D p))

theorem measurable_longProbe_pathFieldWeight (b : Box) (t strength : ℝ)
    (σ : Equiv.Perm (Fin b.particles)) {D : Set (Torus b.side)} (hD : MeasurableSet D) :
    Measurable (longProbe_pathFieldWeight b t strength σ D) :=
  ((measurable_shortCycleOccupationTime b t σ hD).const_mul (-strength)).exp.ennreal_ofReal

private theorem restrict_loopBranchPath_bath (b : Box) (t : ℝ)
    {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles) (p : LabelledEndpoints b) (r : LoopBranch b) :
    restrictConfigurationPath b (bathLabelEmbedding e) (loopBranchPath b t p r) =
      loopBranchPath (b.withParticles m) t (splitLoopEndpoints b e p).1 (splitLoopBranch b e r).1 := by
  let a := bathLabelEmbedding e
  let A := b.withParticles m
  let E := splitLoopEndpoints b e
  let F := splitLoopBranch b e
  rw [loopBranchPath, restrict_bridgeTrajectory, loopBranchPath]
  change bridgeTrajectory A t
    (((fun i ↦ windingDisplacement b p r.1 (a i.1, i.2)), (fun i ↦ r.2 (a i.1, i.2))),
      restrictConfiguration b a p.1) =
    bridgeTrajectory A t ((windingDisplacement A (E p).1 (F r).1.1, (F r).1.2), (E p).1.1)
  rw [show (E p).1 = restrictEndpoints b a p from splitLoopEndpoints_fst b e p,
    show (F r).1 = (fun i ↦ r.1 (a i.1, i.2), fun i ↦ r.2 (a i.1, i.2)) from splitLoopBranch_fst b e r,
    funext (restrict_windingDisplacement b a p r.1)]
  rfl

private theorem branchProbeOccupation_bath_sum_le (b : Box) {m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin b.particles) (D : Set (Torus b.side))
    (ω : ConfigurationPath b.particles b.side) :
    (∑ i, branchProbeOccupation (b.withParticles m) D (restrictConfigurationPath b (bathLabelEmbedding e) ω) i) ≤
      ∑ i, branchProbeOccupation b D ω i := by
  let F := branchProbeOccupation b D ω
  change (∑ i : Fin m, F (e (.inl i))) ≤ ∑ i, F i
  rw [← e.sum_comp F, Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ ↦ branchProbeOccupation_nonneg b D ω (e (.inr i))))

/-- Dropping a closed block can only reduce the time used in the probe
field action. The restriction is taken with the inherited bath permutation. -/
theorem longProbe_pathOccupation_bath_le (b : Box) {t : ℝ} (ht : 0 ≤ t) {m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) (τ : Equiv.Perm (Fin m))
    (hb : ∀ i, σ (e (.inl i)) = e (.inl (τ i)))
    (D : Set (Torus b.side)) (p : LoopPathSample b) :
    shortCycleOccupationTime (b.withParticles m) t τ D (splitLoopPathSample b e p).1 ≤
      shortCycleOccupationTime b t σ D p := by
  let a := bathLabelEmbedding e
  let A := b.withParticles m
  let E := splitLoopPathSample b e
  let P : LabelledEndpoints b := (p.1.1, relabelConfiguration b σ p.1.2)
  have hFirst : restrictConfigurationPath b a (firstOccupationBranch b t p) =
      firstOccupationBranch A t (E p).1 := restrict_loopBranchPath_bath b t e p.1 p.2.1
  have hEndpoints : (splitLoopEndpoints b e P).1 = ((E p).1.1.1, relabelConfiguration A τ (E p).1.1.2) := by
    change (splitLoopEndpoints b e P).1 =
      ((splitLoopEndpoints b e p.1).1.1, relabelConfiguration A τ (splitLoopEndpoints b e p.1).1.2)
    simp only [splitLoopEndpoints_fst, restrictEndpoints, P]
    rw [restrictConfiguration_relabel b (fun i ↦ e (.inl i)) σ τ hb]
  have hSecond : restrictConfigurationPath b a (secondOccupationBranch b t σ p) =
      secondOccupationBranch A t τ (E p).1 := by
    change restrictConfigurationPath b a (loopBranchPath b t P p.2.2) =
      loopBranchPath A t ((E p).1.1.1, relabelConfiguration A τ (E p).1.1.2) (splitLoopBranch b e p.2.2).1
    rw [← hEndpoints]
    exact restrict_loopBranchPath_bath b t e P p.2.2
  unfold shortCycleOccupationTime
  change t * ((∑ i, branchProbeOccupation A D (firstOccupationBranch A t (E p).1) i) +
      ∑ i, branchProbeOccupation A D (secondOccupationBranch A t τ (E p).1) i) ≤ _
  rw [← hFirst, ← hSecond]
  exact mul_le_mul_of_nonneg_left (add_le_add (branchProbeOccupation_bath_sum_le b e D _)
    (branchProbeOccupation_bath_sum_le b e D _)) ht

/-- With a nonnegative field, deletion bounds the full weight by the field
weight kept on the interacting bath. -/
theorem longProbe_pathFieldWeight_le_bath (b : Box) {t strength : ℝ} (ht : 0 ≤ t)
    (hstrength : 0 ≤ strength) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (τ : Equiv.Perm (Fin m))
    (hb : ∀ i, σ (e (.inl i)) = e (.inl (τ i))) (D : Set (Torus b.side)) (p : LoopPathSample b) :
    longProbe_pathFieldWeight b t strength σ D p ≤
      longProbe_pathFieldWeight (b.withParticles m) t strength τ D (splitLoopPathSample b e p).1 := by
  have h := longProbe_pathOccupation_bath_le b ht e σ τ hb D p
  unfold longProbe_pathFieldWeight
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hstrength)

end
end BoseEinstein
