import BoseEinstein.WarmTransportGraphEdit

/-! Interaction identities for seam edits with no contact on incident edges. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal BigOperators

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (F : Finset s.Active)

/-- The edited trajectories avoid contact on the actual aggregate
comparison slices of the given physical edge. -/
def WarmSeamNoContact (v : Interaction) (u : RemainingArm F → s.FreezeArm)
    (e : s.MutualEdge F) : Prop :=
  (openArmPinnedSamplePath b.side s.armDuration.val (u e.out.1).2,
    openArmPinnedSamplePath b.side s.armDuration.val (u e.out.2).2) ∉
      openArmCanonicalContact b.side (s.freezeMutualTimes F e).overlap (confinementRange v)

theorem freezeMutualDeficit_eq_zero_of_warmSeamNoContact (v : Interaction)
    (u : RemainingArm F → s.FreezeArm) (e : s.MutualEdge F) (h : s.WarmSeamNoContact F v u e) :
    s.freezeMutualDeficit F v e (fun j ↦ u j.val) = 0 :=
  openArmCanonicalPairDeficit_eq_zero_of_notMem_contact b.side v (s.freezeMutualTimes F e)
    ((s.freezeMutualTimes_phase_ae_overlap_zero F e).mono (fun _ hp ↦ ⟨0, hp⟩)) _ h

/-- An incident edge contributes one when its trajectories avoid contact
on the original physical comparison slices. -/
theorem prod_warmSeam_complements_eq_unedited (G : Finset s.Active) (v : Interaction)
    (E : Finset (s.MutualEdge F)) (u : RemainingArm F → s.FreezeArm)
    (hAvoid : ∀ e ∈ E, (∃ j ∈ e.toFinset, j.val.1 ∈ G) → s.WarmSeamNoContact F v u e) :
    (∏ e ∈ E, ENNReal.ofReal (1 - s.freezeMutualDeficit F v e (fun j ↦ u j.val))) =
      ∏ e ∈ E.filter (fun e ↦ ∀ j ∈ e.toFinset, j.val.1 ∉ G),
        ENNReal.ofReal (1 - s.freezeMutualDeficit F v e (fun j ↦ u j.val)) := by
  symm
  apply Finset.prod_subset (Finset.filter_subset _ _)
  intro e he hNot
  have hInc : ∃ j ∈ e.toFinset, j.val.1 ∈ G := by
    by_contra h
    exact hNot (Finset.mem_filter.mpr ⟨he, fun j hj hjG ↦ h ⟨j, hj, hjG⟩⟩)
  rw [s.freezeMutualDeficit_eq_zero_of_warmSeamNoContact F v u e (hAvoid e he hInc),
    sub_zero, ENNReal.ofReal_one]

/-- The actual cutoff interaction density is unchanged under simultaneous
seam positions and arm edits when all incident cutoff edges avoid contact
in both samples. -/
theorem physicalFreezeCutoffDensity_warmSeamEdit_eq (G : Finset s.Active) (v : Interaction)
    (r : ℝ) (cap : ℕ) (x : G → Torus b.side) (z : s.PhysicalFreezeBranchRecord F)
    (u w : RemainingArm F → s.FreezeArm) (hKeep : ∀ j, j.val.1 ∉ G → w j = u j)
    (hAvoid : ∀ e ∈ s.freezeCutoffEdges F r cap z.1.1, (∃ j ∈ e.toFinset, j.val.1 ∈ G) →
      s.WarmSeamNoContact F v u e ∧ s.WarmSeamNoContact F v w e) :
    s.physicalFreezeCutoffDensity F v r cap (((s.warmSeamEditExposed G x z.1.1, z.1.2), z.2), w) =
      s.physicalFreezeCutoffDensity F v r cap (z, u) := by
  unfold physicalFreezeCutoffDensity
  dsimp only
  rw [s.freezeCutoffEdges_warmSeamEditExposed, s.prod_warmSeam_complements_eq_unedited F G v _ w
      (fun e he h ↦ (hAvoid e he h).2),
    s.prod_warmSeam_complements_eq_unedited F G v _ u (fun e he h ↦ (hAvoid e he h).1)]
  apply Finset.prod_congr rfl
  intro e he
  have hPaths : (fun j : e.toFinset ↦ w j.val) = fun j ↦ u j.val :=
    funext fun j ↦ hKeep j.val ((Finset.mem_filter.mp he).2 j.val j.property)
  rw [hPaths]

end
end BoseEinstein.OpenArmWholePeriodStitch
