import BoseEinstein.CuttingDirichletMeasurement

/-!
# Joint outcome weights across all label cuts

Each assignment of labels to the two factors has a finite reindexing
into the corresponding particle numbers. The norm identities in the
product bases give the mass of the joint distribution over all cuts.
-/

namespace BoseEinstein

open MeasureTheory Set

noncomputable section

private abbrev retainedLabelSet {N : ℕ} (s : Fin N → Bool) : Set (Fin N) := {i | s i = true}

/-- Number of particles in the retained factor for this assignment. -/
def cuttingRetainedCount {N : ℕ} (s : Fin N → Bool) : ℕ := Fintype.card (retainedLabelSet s)

/-- Number of particles in the discarded factor for this assignment. -/
def cuttingDiscardedCount {N : ℕ} (s : Fin N → Bool) : ℕ := Fintype.card ((retainedLabelSet s)ᶜ : Set (Fin N))

/-- Relabel an assignment as consecutive retained and discarded lists. -/
def cuttingLabelSplit {N : ℕ} (s : Fin N → Bool) :
    Fin N ≃ Fin (cuttingRetainedCount s) ⊕ Fin (cuttingDiscardedCount s) := by
  classical
  let S := retainedLabelSet s
  exact (Equiv.Set.sumCompl S).symm.trans
    (Equiv.sumCongr (Fintype.equivFin S) (Fintype.equivFin (Sᶜ : Set (Fin N))))

theorem cuttingAssignment_cuttingLabelSplit {N : ℕ} (s : Fin N → Bool) :
    cuttingAssignment (cuttingLabelSplit s) = s := by
  classical
  funext i
  by_cases hi : i ∈ retainedLabelSet s
  · rw [cuttingAssignment, cuttingLabelSplit, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_mem hi]
    exact (show s i = true from hi).symm
  · rw [cuttingAssignment, cuttingLabelSplit, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_notMem hi]
    change false = s i
    cases h : s i
    · rfl
    · exact False.elim (hi h)

theorem cuttingRetainedCount_add_discardedCount {N : ℕ} (s : Fin N → Bool) :
    cuttingRetainedCount s + cuttingDiscardedCount s = N := by
  have h := Fintype.card_congr (cuttingLabelSplit s)
  simpa only [Fintype.card_fin, Fintype.card_sum] using h.symm

/-- A cut assignment and the spectral outcome in each of its factors. -/
abbrev CuttingOutcome (b : Box) (v : Interaction) (w : ℝ) :=
  Σ s : Fin b.particles → Bool,
    CuttingDirichletIndex ⟨cuttingRetainedCount s, b.side⟩ v w × ModeAssignment (cuttingDiscardedCount s)

/-- The mass measured in a product-basis outcome of the cut wave. -/
def cuttingOutcomeWeight (b : Box) (v : Interaction) {w : ℝ} (hw : 0 < w) (f : SmoothTest b v)
    (a : CuttingOutcome b v w) : ℝ :=
  ‖cutProductCoefficient volume volume (cuttingProductWave b v (cuttingLabelSplit a.1) hw f)
    (cuttingDirichletBasis ⟨cuttingRetainedCount a.1, b.side⟩ v w a.2.1).val
    (configurationFourierBasis ⟨cuttingDiscardedCount a.1, b.side⟩ a.2.2)‖ ^ 2

set_option maxHeartbeats 700000 in
/-- The complete cut measurement has total mass equal to the norm
squared of the input test. -/
theorem cuttingOutcomeWeight_hasSum (b : Box) (v : Interaction) {w : ℝ} (hw : 0 < w) (f : SmoothTest b v)
    (hf : ∀ (σ : Equiv.Perm (Fin b.particles)) X, f.toFun (relabelConfiguration b σ X) = f.toFun X) :
    HasSum (cuttingOutcomeWeight b v hw f) (‖f.jet.1‖ ^ 2) := by
  let U := cuttingOutcomeWeight b v hw f
  let W (s : Fin b.particles → Bool) := ‖(cuttingSmoothTest b v hw f s).jet.1‖ ^ 2
  have hFiber (s : Fin b.particles → Bool) : HasSum (fun a ↦ U ⟨s, a⟩) (W s) := by
    have h := cuttingProductCoefficient_norm_hasSum b v (cuttingLabelSplit s) hw f hf
      (configurationFourierBasis ⟨cuttingDiscardedCount s, b.side⟩)
    rw [cuttingAssignment_cuttingLabelSplit] at h
    exact h
  have hTot : HasSum W (‖f.jet.1‖ ^ 2) :=
    sum_cuttingSmoothTest_norm_sq b v hw f ▸ hasSum_fintype W
  have hRows : (fun s ↦ ∑' a, U ⟨s, a⟩) = W := funext fun s ↦ (hFiber s).tsum_eq
  have hU : Summable U :=
    (summable_sigma_of_nonneg (fun a ↦ sq_nonneg _)).2
      ⟨fun s ↦ (hFiber s).summable, by
        change Summable (fun s ↦ ∑' a, U ⟨s, a⟩)
        rw [hRows]
        exact hTot.summable⟩
  exact hTot.sigma_of_hasSum hFiber hU

end
end BoseEinstein
