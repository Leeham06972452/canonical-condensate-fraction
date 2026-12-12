import BoseEinstein.WarmTransportOrderedClosedRoute

/-! Exact measured conditionals in the ordered coordinates of a closed warm branch. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

variable {b : Box} {k m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (mark : Fin (m + 1) ↪ s.Active)
  (hRoot : t.root ∉ deletionOrderedRouteSupport mark)
  [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "G" => deletionOrderedRouteSupport mark
local notation "C" => s.PhysicalFreezeBranchRecord F
local notation "Held" => s.WarmTransportOrderedHeld t mark hRoot
local notation "E" => s.warmTransportOrderedClosedRoute t mark hRoot
local notation "S" => s.splitRootFreezeRecord F t.root
local notation "M" => s.warmTransportSplitFreezeRecord t G hRoot
local notation "ν" => s.warmTransportOrderedHeldMeasure t mark hRoot
local notation "ρ" => Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure X))
local notation "closed" q => s.warmTransportPhysicalClosedRecordLaw F v r reg clearance cap visitors fill q t.selection
local notation "w" => s.warmTransportOrderedClosedRouteWeight t mark hRoot v r reg clearance cap visitors fill
local notation "bad" => fun x y ↦ torusDistance b.side x y ≤ clearance

set_option maxHeartbeats 1000000 in
/-- The actual common closed law has precisely the physical route weight
on the product of the held prior and the route volumes. -/
theorem map_warmTransportPhysicalClosedRecordLaw_orderedRoute (hFrozen : Disjoint G F)
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) :
    (closed q).map E = ((ν).prod ρ).withDensity (fun p ↦ ENNReal.ofReal (w q p)) := by
  obtain ⟨B, hB, hBound⟩ := s.exists_warm_openRootPositiveBranchWeight_bound t v r reg clearance cap visitors
    fill hq hq₁
  have hPull (p : C) :
      s.warmTransportClosedSelectionWeight F v r reg clearance cap visitors fill q t.selection p =
      ENNReal.ofReal (w q (E p)) := by
    have hp := s.openRootPositiveBranchWeight_splitRootFreezeRecord_eq_closed v r reg clearance cap visitors fill t p q
    have h := s.splitRootFreezeRecord_warmTransportOrderedClosedRoute_symm t mark hRoot (E p).1 (E p).2
    rw [(E).symm_apply_apply] at h
    rw [← hp]
    simp only [warmTransportOrderedClosedRouteWeight, warmTransportMovingBranchWeight]
    rw [h]
    exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top hB (hBound _ _ _))).symm
  unfold warmTransportPhysicalClosedRecordLaw
  rw [show s.warmTransportClosedSelectionWeight F v r reg clearance cap visitors fill q t.selection =
    (fun p ↦ ENNReal.ofReal (w q p)) ∘ E from funext hPull]
  exact map_withDensity_comp_of_preserving (s.measurePreserving_warmTransportOrderedClosedRoute t mark hRoot hFrozen)
    (s.measurable_warmTransportOrderedClosedRouteWeight t mark hRoot v r reg clearance cap visitors fill q).ennreal_ofReal

omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
theorem warmTransportOrderedClosedRouteWeight_nonneg (q : ℝ) (p : Held × (Fin (m + 1) → X)) :
    0 ≤ w q p := ENNReal.toReal_nonneg

set_option maxHeartbeats 1000000 in
theorem integrable_warmTransportOrderedClosedRouteWeight {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) :
    Integrable (w q) ((ν).prod ρ) := by
  obtain ⟨B, hB, hBound⟩ := s.exists_warm_openRootPositiveBranchWeight_bound t v r reg clearance cap visitors
    fill hq hq₁
  refine (integrable_const B.toReal).mono'
    (s.measurable_warmTransportOrderedClosedRouteWeight t mark hRoot v r reg clearance cap visitors fill q).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (s.warmTransportOrderedClosedRouteWeight_nonneg t mark hRoot v r reg clearance cap visitors fill q p)]
  exact ENNReal.toReal_mono hB (hBound _ _ _)

set_option maxHeartbeats 1100000 in
/-- Normalizing the actual closed branch and keeping the route positions
gives the fixed-record marginal followed by the exact ordered section. -/
theorem map_normalized_warmTransportPhysicalClosedRecordLaw_orderedRoute
    (hFrozen : Disjoint G F) {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) :
    (((closed q) univ)⁻¹ • (closed q)).map E =
      (deletionExteriorMeasure ν ρ (w q)) ⊗ₘ deletionExteriorConditional ρ (w q) := by
  let _ : SigmaFinite (ν) := IsFiniteMeasure.toSigmaFinite _
  let _ : SigmaFinite (ρ) := IsFiniteMeasure.toSigmaFinite _
  have hw := s.measurable_warmTransportOrderedClosedRouteWeight t mark hRoot v r reg clearance cap visitors fill q
  have h₀ := s.warmTransportOrderedClosedRouteWeight_nonneg t mark hRoot v r reg clearance cap visitors fill q
  have hInt := s.integrable_warmTransportOrderedClosedRouteWeight t mark hRoot v r reg clearance cap visitors fill hq hq₁
  have hMap := s.map_warmTransportPhysicalClosedRecordLaw_orderedRoute t mark hRoot v r reg clearance cap visitors fill
    hFrozen hq hq₁
  have hMass : (closed q) univ = ENNReal.ofReal (∫ p, w q p ∂((ν).prod ρ)) := by
    have hUniv : ((closed q).map E) univ = (closed q) univ := by
      rw [Measure.map_apply (E).measurable MeasurableSet.univ, preimage_univ]
    rw [← hUniv, hMap,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall h₀)]
  rw [Measure.map_smul _ (E).measurable.aemeasurable, hMap, hMass,
    deletionExteriorMeasure_compProd ν ρ hw h₀ hInt]
  let total := ∫ p, w q p ∂((ν).prod ρ)
  change (ENNReal.ofReal total)⁻¹ • ((ν).prod ρ).withDensity (fun p ↦ ENNReal.ofReal (w q p)) = _
  rw [← withDensity_smul _ hw.ennreal_ofReal]
  apply withDensity_congr_ae
  by_cases hc : total = 0
  · have hz : w q =ᵐ[(ν).prod ρ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall h₀) hInt).mp hc
    filter_upwards [hz] with p hp
    simp [deletionNormalizedDensity, show w q p = 0 from hp, hc]
  · filter_upwards with p
    change (ENNReal.ofReal total)⁻¹ * ENNReal.ofReal (w q p) = ENNReal.ofReal (w q p / total)
    rw [ENNReal.ofReal_div_of_pos ((integral_nonneg h₀).lt_of_ne' hc), div_eq_mul_inv, mul_comm]

set_option maxHeartbeats 1100000 in
/-- Almost every held record under its actual marginal has the normalized
Gibbs law on the ordered moving original marks. -/
theorem warmTransportOrderedClosedRouteConditional_ae_eq_gibbs (hFrozen : Disjoint G F)
    (hSelected : ∀ j : RemainingArm F, t.selection j = true → j.val.1 ∉ G) (q : ℝ) :
    ∀ᵐ a ∂deletionExteriorMeasure ν ρ (w q),
      deletionExteriorConditional ρ (w q) a = (ρ).withDensity (fun u ↦ ENNReal.ofReal
        (deletionNormalizedDensity ρ (deletionCompleteGibbsWeight bad
          (s.warmTransportOrderedClosedRouteUnary t mark hRoot v r reg clearance cap visitors fill hFrozen a)) u)) := by
  have hw := s.measurable_warmTransportOrderedClosedRouteWeight t mark hRoot v r reg clearance cap visitors fill q
  have h₀ := s.warmTransportOrderedClosedRouteWeight_nonneg t mark hRoot v r reg clearance cap visitors fill q
  filter_upwards [deletionExteriorMeasure_ae_partition_pos ν ρ hw h₀] with a ha
  let A := (s.warmTransportMovingFixedCoefficient t G v r reg clearance cap visitors fill a.2
    ((M).symm (a.1, fun _ ↦ 0)) q).toReal
  let g := deletionCompleteGibbsWeight bad
    (s.warmTransportOrderedClosedRouteUnary t mark hRoot v r reg clearance cap visitors fill hFrozen a)
  have hFactor : (fun u ↦ w q (a, u)) = fun u ↦ A * g u := funext
    (s.warmTransportOrderedClosedRouteWeight_eq_gibbs t mark hRoot v r reg clearance cap visitors fill hFrozen hSelected q a)
  have hA : A ≠ 0 := by
    rw [hFactor, integral_const_mul] at ha
    exact (mul_ne_zero_iff.mp ha.ne').1
  rw [deletionExteriorConditional_apply ρ hw, hFactor]
  simp only [deletionNormalizedDensity_const_mul _ _ hA]
  rfl

end
end BoseEinstein.OpenArmWholePeriodStitch
