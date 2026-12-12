import BoseEinstein.FreePinnedGroupLaw
import BoseEinstein.VacancyGroupProductCoordinates

/-!
# Exact grouping of the two free pinned branches
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

private def joinGroupPaths (b : Box) {g : ℕ} (n : Fin g → ℕ)
    (e : (Σ i, Fin (n i)) ≃ Fin b.particles) (X : ∀ i, ConfigurationPath (n i) b.side) :
    ConfigurationPath b.particles b.side :=
  ⟨fun t j ↦ X (e.symm j).1 t (e.symm j).2, continuous_pi (fun j ↦
    (continuous_apply (e.symm j).2).comp (X (e.symm j).1).continuous)⟩

private theorem continuous_joinGroupPaths (b : Box) {g : ℕ} (n : Fin g → ℕ)
    (e : (Σ i, Fin (n i)) ≃ Fin b.particles) : Continuous (joinGroupPaths b n e) := by
  refine ContinuousMap.continuous_of_continuous_uncurry (joinGroupPaths b n e) ?_
  change Continuous (fun p : (∀ i, ConfigurationPath (n i) b.side) × Time ↦
    fun j : Fin b.particles ↦ p.1 (e.symm j).1 p.2 (e.symm j).2)
  exact continuous_pi (fun j ↦ (continuous_apply (e.symm j).2).comp
    (((continuous_apply (e.symm j).1).comp continuous_fst).eval continuous_snd))

/-- A labelled path is equivalent to its restrictions to the groups
of a finite partition. -/
def groupPathSplitEquiv (b : Box) {g : ℕ} (n : Fin g → ℕ)
    (e : (Σ i, Fin (n i)) ≃ Fin b.particles) :
    ConfigurationPath b.particles b.side ≃ᵐ (∀ i, ConfigurationPath (n i) b.side) where
  toFun := groupPathSplit b n e
  invFun := joinGroupPaths b n e
  left_inv ω := by
    apply ContinuousMap.ext
    intro t
    funext j
    change ω t (e (e.symm j)) = ω t j
    rw [e.apply_symm_apply]
  right_inv X := by
    funext i
    apply ContinuousMap.ext
    intro t
    funext j
    change X (e.symm (e ⟨i, j⟩)).1 t (e.symm (e ⟨i, j⟩)).2 = X i t j
    rw [e.symm_apply_apply]
  measurable_toFun := measurable_groupPathSplit b n e
  measurable_invFun := (continuous_joinGroupPaths b n e).measurable

/-- At each group keep the pair of pinned branches on its labels. -/
def pairedPinnedGroupSplit (b : Box) {g : ℕ} (n : Fin g → ℕ)
    (e : (Σ i, Fin (n i)) ≃ Fin b.particles) :
    (ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side) ≃ᵐ
      (∀ i, ConfigurationPath (n i) b.side × ConfigurationPath (n i) b.side) :=
  let E := groupPathSplitEquiv b n e
  (E.prodCongr E).trans (pairGroupBranches _ _)

set_option maxHeartbeats 1100000 in
/-- Given the two pairs of cut endpoints, the free pinned branch
pairs are independent over the label groups. -/
theorem measurePreserving_pairedPinnedGroupSplit (b : Box) {g : ℕ} (n : Fin g → ℕ)
    (e : (Σ i, Fin (n i)) ≃ Fin b.particles) {t : ℝ} (ht : 0 < t) (x y : LabelledEndpoints b) :
    let m (u : LabelledEndpoints b) (i : Fin g) :=
      freePinnedPathLaw (b.withParticles (n i)) t (restrictEndpoints b (fun j ↦ e ⟨i, j⟩) u)
    MeasurePreserving (pairedPinnedGroupSplit b n e)
      ((freePinnedPathLaw b t x).prod (freePinnedPathLaw b t y))
      (Measure.pi (fun i ↦ (m x i).prod (m y i))) := by
  intro m
  let P := fun i : Fin g ↦ ConfigurationPath (n i) b.side
  let E := groupPathSplitEquiv b n e
  let _ (i : Fin g) : IsProbabilityMeasure (m x i) :=
    isProbabilityMeasure_freePinnedPathLaw (b.withParticles (n i)) ht (restrictEndpoints b (fun j ↦ e ⟨i, j⟩) x)
  let _ (i : Fin g) : IsProbabilityMeasure (m y i) :=
    isProbabilityMeasure_freePinnedPathLaw (b.withParticles (n i)) ht (restrictEndpoints b (fun j ↦ e ⟨i, j⟩) y)
  let _ := isProbabilityMeasure_freePinnedPathLaw b ht x
  let _ := isProbabilityMeasure_freePinnedPathLaw b ht y
  have hX : MeasurePreserving E (freePinnedPathLaw b t x) (Measure.pi (m x)) :=
    ⟨E.measurable, freePinnedPathLaw_split_groups b n e ht x⟩
  have hY : MeasurePreserving E (freePinnedPathLaw b t y) (Measure.pi (m y)) :=
    ⟨E.measurable, freePinnedPathLaw_split_groups b n e ht y⟩
  exact (measurePreserving_pairGroupBranches g P P (m x) (m y)).comp (hX.prod hY)

end
end BoseEinstein
