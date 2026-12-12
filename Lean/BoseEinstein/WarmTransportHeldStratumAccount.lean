import BoseEinstein.WarmTransportHeldTerminalMean

/-! # Joint accounting for the actual retained-set partition -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)

/-- The event that the actual retained moving labels are exactly the given set. -/
def warmTransportClosedRetainedStratum (r : ℝ) (sites : Set (Torus b.side)) (J : Finset s.Active) :
    Set (s.PhysicalFreezeBranchRecord t.frozen) :=
  {z | s.warmTransportRetainedMovingSet t r sites z.1.1 = J}

local notation "S" => s.warmTransportClosedRetainedStratum t

theorem measurableSet_warmTransportClosedRetainedStratum (r : ℝ) {sites : Set (Torus b.side)}
    (hSites : MeasurableSet sites) (J : Finset s.Active) : MeasurableSet (S r sites J) :=
  (s.measurableSet_warmTransportRetainedMovingSet_eq t r sites hSites J).preimage measurable_fst.fst

theorem warmTransportClosedRetainedStratum_eq_empty (r : ℝ) (sites : Set (Torus b.side))
    (J : Finset s.Active) (hInvalid : ¬ (t.root ∉ J ∧ Disjoint J t.frozen)) :
    S r sites J = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  change s.warmTransportRetainedMovingSet t r sites z.1.1 = J at hz
  exact hInvalid ⟨hz ▸ s.warmTransportRetainedMovingSet_root_notMem t r sites z.1.1,
    hz ▸ s.warmTransportRetainedMovingSet_disjoint_frozen t r sites z.1.1⟩

/-- Each nonempty stratum admits an ordered moving coordinate system. -/
theorem exists_warmTransportRetainedStratum_order (J : Finset s.Active) (hJ : J.Nonempty) :
    ∃ mark : Fin (J.card - 1 + 1) ↪ s.Active, deletionOrderedRouteSupport mark = J := by
  have hCard : J.card - 1 + 1 = J.card := by
    have := Finset.card_pos.mpr hJ
    omega
  let enum : Fin (J.card - 1 + 1) ≃ J :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe J).trans hCard.symm)).symm
  let mark : Fin (J.card - 1 + 1) ↪ s.Active :=
    enum.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨mark, ?_⟩
  ext j
  constructor
  · rintro hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    exact (enum i).property
  · intro hj
    exact Finset.mem_map.mpr ⟨enum.symm ⟨j, hj⟩, Finset.mem_univ _, by simp [mark]⟩

/-- The sum of the individual error budgets is the observed global error
plus one reciprocal marking volume times the total probability mass. -/
theorem sum_warmTransportClosedRetainedStratum_integral_add_mass_div
    (r : ℝ) {sites : Set (Torus b.side)} (hSites : MeasurableSet sites)
    {P : Measure (s.PhysicalFreezeBranchRecord t.frozen)} [IsFiniteMeasure P]
    {f : s.PhysicalFreezeBranchRecord t.frozen → ℝ} (hf : Integrable f P) (d : ℝ) :
    (∑ J, ((∫ z in S r sites J, f z ∂P) + P.real (S r sites J) / d)) =
      (∫ z, f z ∂P) + P.real univ / d := by
  have hS := s.measurableSet_warmTransportClosedRetainedStratum t r hSites
  have hDisjoint : Pairwise (fun J K ↦ Disjoint (S r sites J) (S r sites K)) := by
    intro J K hJK
    refine Set.disjoint_left.mpr fun z hzJ hzK ↦ hJK ?_
    change s.warmTransportRetainedMovingSet t r sites z.1.1 = J at hzJ
    change s.warmTransportRetainedMovingSet t r sites z.1.1 = K at hzK
    exact hzJ.symm.trans hzK
  have hCover : ⋃ J, S r sites J = univ := by
    ext z
    exact iff_of_true (mem_iUnion.mpr ⟨_, rfl⟩) (mem_univ z)
  rw [Finset.sum_add_distrib, ← integral_iUnion_fintype hS hDisjoint (fun _ ↦ hf.integrableOn),
    ← Finset.sum_div, ← measureReal_iUnion_fintype hDisjoint hS, hCover, Measure.restrict_univ]

end
end BoseEinstein.OpenArmWholePeriodStitch
