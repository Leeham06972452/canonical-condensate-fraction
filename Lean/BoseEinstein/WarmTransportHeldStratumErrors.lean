import BoseEinstein.WarmTransportHeldStratumAccount

/-! # Exact held-count errors on an unordered physical stratum -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "X" => Torus b.side
local notation "C" => s.PhysicalFreezeBranchRecord t.frozen
local notation "S" => s.warmTransportClosedRetainedStratum t r
local notation "closed" q => s.warmTransportPhysicalClosedRecordLaw t.frozen v r reg clearance cap visitors fill q t.selection

/-- A physical error obtained from the exact normalized conditional count on
a nonempty retained stratum, where the ordering is chosen from that stratum. -/
def WarmTransportExactHeldError (q d target : ℝ) (home sites U : Set X)
    (J : Finset s.Active) (error : ℝ) : Prop :=
  ∃ (m : ℕ) (mark : Fin (m + 1) ↪ s.Active) (_ : deletionOrderedRouteSupport mark = J)
    (hRoot : t.root ∉ deletionOrderedRouteSupport mark)
    (hFrozen : Disjoint (deletionOrderedRouteSupport mark) t.frozen),
    let P := ((closed q) univ)⁻¹ • closed q
    let held := (deletionExteriorMeasure (s.warmTransportOrderedHeldMeasure t mark hRoot)
      (Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure X)))
      (s.warmTransportOrderedClosedRouteWeight t mark hRoot v r reg clearance cap visitors fill q)).restrict
        (s.warmTransportClosedRetainedHeldEvent t mark hRoot r sites)
    ∃ κ : Kernel (s.WarmTransportOrderedHeld t mark hRoot) (Fin (m + 1) → X),
      IsMarkovKernel κ ∧
      (P.restrict (S sites J)).map (s.warmTransportOrderedClosedRoute t mark hRoot) = held ⊗ₘ κ ∧
      error = ∫ a, |(∑ j ∈ s.warmTransportOrderedHomeLabels t mark hRoot hFrozen home a,
        (κ a).real {u | u j ∈ U}) / d - target| ∂held

set_option maxHeartbeats 2400000 in
/-- The physical stratum has an exact averaged conditional count with the
local observed error budget. -/
theorem exists_warmTransportExactHeldError_le
    {home sites U : Set X} (hHome : MeasurableSet home) (hSites : MeasurableSet sites)
    (hU : MeasurableSet U) (hSubset : home ⊆ sites)
    {q d : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hd : 0 < d) (target : ℝ)
    (J : Finset s.Active) (hJ : J.Nonempty) (hRootJ : t.root ∉ J)
    (hFrozenJ : Disjoint J t.frozen) :
    let P := ((closed q) univ)⁻¹ • closed q
    ∃ error, s.WarmTransportExactHeldError t v r reg clearance cap visitors fill q d target home sites U J error ∧
      error ≤ (∫ z in S sites J, |(s.warmTransportObservedTerminalCount t.frozen r t.selection
        home U z).toReal / d - target| ∂P) +
        P.real (S sites J) / d := by
  intro P
  obtain ⟨mark, hSupport⟩ := s.exists_warmTransportRetainedStratum_order J hJ
  have hRoot : t.root ∉ deletionOrderedRouteSupport mark := hSupport.symm ▸ hRootJ
  have hFrozen : Disjoint (deletionOrderedRouteSupport mark) t.frozen := hSupport.symm ▸ hFrozenJ
  obtain ⟨κ, hκ, _, hMap, hErr⟩ :=
    s.exists_warmTransportHeldTerminalMean_deviation_le t mark hRoot hFrozen v r reg clearance cap visitors
      fill hHome hSites hU hSubset hq hq₁ hd target
  have hStratum : {z : C | s.warmTransportRetainedMovingSet t r sites z.1.1 =
      deletionOrderedRouteSupport mark} = S sites J := by
    unfold warmTransportClosedRetainedStratum
    rw [hSupport]
  rw [hStratum] at hMap hErr
  refine ⟨_, ⟨_, mark, hSupport, hRoot, hFrozen, κ, hκ, hMap, rfl⟩, ?_⟩
  simpa only [measureReal_restrict_apply MeasurableSet.univ, univ_inter] using hErr

set_option maxHeartbeats 1700000 in
/-- The nonempty physical strata simultaneously have exact held-count
errors whose sum is bounded by the global observed error and one reserved
mark. The empty stratum makes no contribution to the sum of these errors. -/
theorem exists_warmTransportExactHeldError_sum_le
    {home sites U : Set X} (hHome : MeasurableSet home) (hSites : MeasurableSet sites)
    (hU : MeasurableSet U) (hSubset : home ⊆ sites)
    {q d : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hd : 0 < d) (target : ℝ) :
    let P := ((closed q) univ)⁻¹ • closed q
    let obs := fun z : C ↦ |(s.warmTransportObservedTerminalCount t.frozen r t.selection
      home U z).toReal / d - target|
    Integrable obs P →
    ∃ E : Finset s.Active → ℝ,
      (∀ J, J.Nonempty → t.root ∉ J → Disjoint J t.frozen →
        s.WarmTransportExactHeldError t v r reg clearance cap visitors fill q d target home sites U J (E J)) ∧
      E ∅ = 0 ∧ (∑ J, E J) ≤ (∫ z, obs z ∂P) + P.real univ / d := by
  intro P obs hObs
  have hMass : P univ ≤ 1 := by
    change ((closed q) univ)⁻¹ * (closed q) univ ≤ 1
    by_cases hZero : (closed q) univ = 0
    · simp [hZero]
    by_cases hTop : (closed q) univ = ∞
    · simp [hTop]
    rw [ENNReal.inv_mul_cancel hZero hTop]
  let _ : IsFiniteMeasure P := ⟨hMass.trans_lt ENNReal.one_lt_top⟩
  have hLocal (J : Finset s.Active) : ∃ e : ℝ,
      (J.Nonempty → t.root ∉ J → Disjoint J t.frozen →
        s.WarmTransportExactHeldError t v r reg clearance cap visitors fill q d target home sites U J e) ∧
      (J = ∅ → e = 0) ∧ e ≤ (∫ z in S sites J, obs z ∂P) + P.real (S sites J) / d := by
    by_cases hGood : J.Nonempty ∧ t.root ∉ J ∧ Disjoint J t.frozen
    · obtain ⟨e, hExact, hBound⟩ := s.exists_warmTransportExactHeldError_le t v r reg clearance
        cap visitors fill hHome hSites hU hSubset hq hq₁ hd target J hGood.1 hGood.2.1 hGood.2.2
      exact ⟨e, fun _ _ _ ↦ hExact, fun h ↦ ((Finset.nonempty_iff_ne_empty.mp hGood.1) h).elim, hBound⟩
    · exact ⟨0, fun hJ hRoot hFrozen ↦ (hGood ⟨hJ, hRoot, hFrozen⟩).elim, fun _ ↦ rfl,
        add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (div_nonneg measureReal_nonneg hd.le)⟩
  choose E hExact hEmpty hBound using hLocal
  refine ⟨E, hExact, hEmpty ∅ rfl, (Finset.sum_le_sum fun J _ ↦ hBound J).trans_eq ?_⟩
  exact s.sum_warmTransportClosedRetainedStratum_integral_add_mass_div t r hSites hObs d

end
end BoseEinstein.OpenArmWholePeriodStitch
