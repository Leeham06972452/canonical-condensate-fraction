import BoseEinstein.SparseProbeQuarterAnchorReach
import BoseEinstein.SparseProbeQuarterAnchorCutLoss

/-! The physical reach, congestion, and close-pair filters share one discard budget. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener OpenArmFreezeContext
open scoped Classical ENNReal

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

set_option maxHeartbeats 1300000 in
/-- The combined old-root discard bound has a Gaussian reach term and two
stationary cut-loss terms. It counts a root far from either anchor once,
then tests only the remaining roots for congestion and close pairs. -/
theorem quarterRetainedRootMean_physicalAnchorRejected_le
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {l t cutoff : ℝ} (hl : 0 < l) (ht : 0 < t) (hClock : l + t = T.val⁻¹ / 2) (hCutoff : 0 ≤ cutoff)
    {m : ℕ} (S : Finset (Child m)) {I J Q : Type*} [Fintype I] [Fintype J] [Fintype Q]
    (home : Child m → I) (D : I → Set (Torus b.side)) (hD : ∀ k, MeasurableSet (D k))
    (hDisj : Pairwise (fun i j ↦ Disjoint (D i) (D j)))
    (copies : ℕ) (hCopies : ∀ j, (S.filter (fun i ↦ home i = j)).card = copies)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    (cell : J → Set (Torus b.side)) (fine : Q → Set (Torus b.side))
    (hCell : ∀ c, MeasurableSet (cell c)) (hFine : ∀ a, MeasurableSet (fine a))
    {near : Set (Torus b.side × Torus b.side)} (hNear : MeasurableSet near) (cap : ℕ)
    (hCover : ∀ (τ σ : Equiv.Perm (Fin b.particles)) (p : CanonicalSubperiodArmArray b)
      (d : Fin 2) (root : Fin b.particles),
      (splitTiltedSubperiodArms b (Frozen root) p) ∈ quarterSubperiodAnchorReach b τ σ root (cutoff * Real.sqrt t) →
      (∃ i ∈ S, p.1.1.2 root ∈ D (home i)) →
      let X := sparseProbeSubperiodAnchorCut b d p
      let a := (subperiodCanonicalAssignment τ σ d).symm root
      ∀ k, k ≠ a → (X a, X k) ∈ near → ∃ j, X a ∈ fine j ∧ X k ∈ fine j) :
    let reach := fun τ σ root ↦ quarterSubperiodAnchorReach b τ σ root (cutoff * Real.sqrt t)
    let anchor := fun τ σ root ↦ quarterSubperiodAnchorPass b τ σ root cell near cap
    quarterRetainedRootMean b v T l ht S w
      (fun τ σ root i ↦ (reach τ σ root ∩ anchor τ σ root)ᶜ.indicator
        (staticProbeRootProbeIndicator b root (D (home i)))) (fun _ _ _ _ _ ↦ 1) ≤
      ENNReal.ofReal (8 * Real.exp (-cutoff ^ 2 / 8)) * quarterBroadenedRootMean b v T l ht S (D ∘ home) w +
      (copies : ℝ≥0∞) * (2 * ∫⁻ p, ENNReal.ofReal (quarterAnchorCutLoss b cell fine cap p.2.1.1)
        ∂canonicalStaticFieldTiltedLaw b v T w (-1)) := by
  intro reach anchor
  let source : QuarterRetainedOldTest b (m := m) :=
    fun _ _ root i ↦ staticProbeRootProbeIndicator b root (D (home i))
  let reached : QuarterRetainedOldTest b (m := m) :=
    fun τ σ root i ↦ (reach τ σ root).indicator (source τ σ root i)
  let rejected : QuarterRetainedOldTest b (m := m) :=
    fun τ σ root i ↦ (reach τ σ root ∩ anchor τ σ root)ᶜ.indicator (source τ σ root i)
  let one : QuarterRetainedExteriorWeight b (m := m) := fun _ _ _ _ _ ↦ 1
  have hSource (τ σ root i) : Measurable (source τ σ root i) :=
    measurable_staticProbeRootProbeIndicator b root (hD (home i))
  have hReach (τ σ root) : MeasurableSet (reach τ σ root) := measurableSet_quarterSubperiodAnchorReach b τ σ root _
  have hAnchor (τ σ root) : MeasurableSet (anchor τ σ root) :=
    measurableSet_quarterSubperiodAnchorPass b τ σ root cell hCell hNear cap
  have hReached (τ σ root i) (_ : i ∈ S) : Measurable (reached τ σ root i) :=
    (hSource τ σ root i).indicator (hReach τ σ root)
  have hLe (τ σ root i) (_ : i ∈ S) (p) : reached τ σ root i p ≤ source τ σ root i p :=
    indicator_le_self' (fun _ _ ↦ zero_le) _
  have hFarLoss := quarterRetainedRootMean_reachRejected_le_broadened b v T hl ht hCutoff S (D ∘ home)
    (fun i _ ↦ hD (home i)) hw hw₀ hwC
  have hCutLoss := quarterRetainedRootMean_anchorRejected_le_cutLoss b v T hZ hl ht hClock S home D
    hDisj copies hCopies hw hwC reached hReached hLe cell fine hCell hFine hNear cap (by
      intro τ σ p d root hRoot
      obtain ⟨i, hi, hNonzero⟩ := hRoot
      let q := splitTiltedSubperiodArms b (Frozen root) p
      have hIn : q ∈ reach τ σ root := by
        by_contra h
        exact hNonzero (indicator_of_notMem h _)
      have hCoarse : p.1.1.2 root ∈ D (home i) := by
        by_contra h
        apply hNonzero
        rw [show reached τ σ root i q = source τ σ root i q from indicator_of_mem hIn _]
        exact (staticProbeRootProbeIndicator_split b root (D (home i)) p).trans (indicator_of_notMem h _)
      exact hCover τ σ p d root hIn ⟨i, hi, hCoarse⟩)
  have hSplit := quarterRetainedRootMean_thin_add_compl b v T l ht S w rejected one (fun τ σ root _ ↦ reach τ σ root)
    (fun τ σ root i _ ↦ (hSource τ σ root i).indicator ((hReach τ σ root).inter (hAnchor τ σ root)).compl)
    (fun _ _ _ _ _ ↦ measurable_const) (fun τ σ root _ _ ↦ hReach τ σ root)
  have hStill (τ σ root i) : (reach τ σ root).indicator (rejected τ σ root i) =
      (anchor τ σ root)ᶜ.indicator (reached τ σ root i) := by
    ext p
    by_cases hr : p ∈ reach τ σ root <;> by_cases ha : p ∈ anchor τ σ root <;>
      simp [rejected, reached, hr, ha]
  have hFar (τ σ root i) : (reach τ σ root)ᶜ.indicator (rejected τ σ root i) =
      (reach τ σ root)ᶜ.indicator (source τ σ root i) := by
    ext p
    by_cases hr : p ∈ reach τ σ root <;> simp [rejected, hr]
  simp_rw [hStill, hFar] at hSplit
  exact hSplit.symm.le.trans ((add_le_add hCutLoss hFarLoss).trans_eq (add_comm _ _))

end
end BoseEinstein
