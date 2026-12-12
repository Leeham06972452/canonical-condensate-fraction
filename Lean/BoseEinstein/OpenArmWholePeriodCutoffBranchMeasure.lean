import BoseEinstein.OpenArmWholePeriodCutoffLaw

/-! # Measure-level cutoff on a canonical whole-period terminal branch -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal BigOperators Classical

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (F : Finset s.Active)

private theorem measurableSet_anchor_distance_le (x y : s.ExposedArray → Torus b.side)
    (hx : Measurable x) (hy : Measurable y) (r : ℝ) :
    MeasurableSet {z | torusDistance b.side (x z) (y z) ≤ r} := by
  let f (p : Torus b.side × Torus b.side) := torusDistance b.side p.1 p.2
  let g (z : s.ExposedArray) := (x z, y z)
  have hf : Measurable f := (continuous_torusDistance _).measurable
  have hg : Measurable g := hx.prodMk hy
  change MeasurableSet {z | (f ∘ g) z ≤ (fun _ : s.ExposedArray ↦ r) z}
  exact measurableSet_le (hf.comp hg) measurable_const

theorem measurable_card_freezeAnchorNeighbors (r : ℝ) (j : RemainingArm F) :
    Measurable (fun z ↦ (s.freezeAnchorNeighbors F r z j).card) := by
  apply measurable_openArmVisitorCount Finset.univ
  intro a _
  exact measurableSet_anchor_distance_le s _ _ (s.measurable_observedFreezeAnchor F j)
    ((measurable_pi_apply 0).comp (s.measurable_freezePins a).fst) _

theorem measurableSet_mem_freezeCutoffEdges (r : ℝ) (cap : ℕ) (e : s.MutualEdge F) :
    MeasurableSet {z | e ∈ s.freezeCutoffEdges F r cap z} := by
  by_cases hd : e.IsDiag
  · simpa only [s.mem_freezeCutoffEdges, hd, not_true_eq_false, false_and, Set.ofPred_false] using
      (MeasurableSet.empty : MeasurableSet (∅ : Set s.ExposedArray))
  · simp only [s.mem_freezeCutoffEdges, hd, not_false_eq_true, true_and, Set.ofPred_and]
    exact (measurableSet_anchor_distance_le s _ _ (s.measurable_observedFreezeAnchor F e.out.1)
      (s.measurable_observedFreezeAnchor F e.out.2) _).inter
        ((measurableSet_le (s.measurable_card_freezeAnchorNeighbors F r e.out.1) measurable_const).inter
          (measurableSet_le (s.measurable_card_freezeAnchorNeighbors F r e.out.2) measurable_const))

def physicalFreezeCutoffDensity (v : Interaction) (r : ℝ) (cap : ℕ) (p : s.PhysicalFreezeBranchSample F) : ℝ≥0∞ :=
  ∏ e ∈ s.freezeCutoffEdges F r cap p.1.1.1, ENNReal.ofReal (1 - s.freezeMutualDeficit F v e (fun j ↦ p.2 j.val))

set_option maxHeartbeats 750000 in
theorem measurable_physicalFreezeCutoffDensity (v : Interaction) (r : ℝ) (cap : ℕ) :
    Measurable (s.physicalFreezeCutoffDensity F v r cap) := by
  unfold physicalFreezeCutoffDensity
  simp only [freezeCutoffEdges, Finset.prod_filter]
  apply Finset.measurable_prod
  intro e _
  have hEdge : MeasurableSet {p : s.PhysicalFreezeBranchSample F | e ∈ s.freezeCutoffEdges F r cap p.1.1.1} :=
    measurable_fst.fst.fst (s.measurableSet_mem_freezeCutoffEdges F r cap e)
  have h : Measurable (fun p : s.PhysicalFreezeBranchSample F ↦
      ENNReal.ofReal (1 - s.freezeMutualDeficit F v e (fun j ↦ p.2 j.val))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub ((s.measurable_freezeMutualDeficit F v e).comp
      (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j.val).comp measurable_snd)))
  exact Measurable.ite (by simpa only [s.mem_freezeCutoffEdges] using hEdge) h measurable_const

variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]

/-- The exact physical branch uses only the cutoff edge density on the
survivor kernel, with the original frozen record measure. -/
theorem physicalFreezeBranchLaw_eq_cutoff (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)
    (fill : s.FreezeArm) (hRange : confinementRange v ≤ r) :
    let G := s.physicalFreezeGeometry r reg clearance cap visitors fill
    let ρ := s.liftedExteriorMeasure ⊗ₘ openArmProductKernel (fun j : FrozenArm F ↦ s.liftedFreezeArmKernel j.val)
    let μ := (ρ.restrict (G.validRecords Finset.univ F s.physicalFreezeEnds fill)).withDensity
      (s.physicalFreezeRecordDensity F v fill)
    s.physicalFreezeBranchLaw v r reg clearance cap visitors F fill =
      (μ ⊗ₘ s.physicalFreezeSurvivorKernel F v r reg clearance cap visitors fill).withDensity
        (s.physicalFreezeCutoffDensity F v r cap) := by
  intro G ρ μ
  change (μ ⊗ₘ s.physicalFreezeSurvivorKernel F v r reg clearance cap visitors fill).withDensity
    (s.physicalFreezeMutualDensity F v) = _
  apply withDensity_congr_ae
  apply Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun (s.measurable_physicalFreezeMutualDensity F v)
    (s.measurable_physicalFreezeCutoffDensity F v r cap))
  exact Filter.Eventually.of_forall (s.physicalFreezeMutualDensity_eq_cutoff_ae F v r reg clearance cap visitors fill hRange)

end
end BoseEinstein.OpenArmWholePeriodStitch
