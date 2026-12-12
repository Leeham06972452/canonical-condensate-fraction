import BoseEinstein.WarmTransportCommonTiltPartitionBounds
import BoseEinstein.DeletionTransportGoodSiteCoverage

/-! A positive permitted subset of each distinct trimmed edge source
gives a positive physical surviving partition. -/
namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

open private warmTransportSubrouteExtraAllowed_eq from BoseEinstein.WarmTransportCommonTiltComparison

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
attribute [local irreducible] torusDistance warmTransportHeldOfSubroute warmTransportHeldFixedAllowed

variable {b : Box} {k n m N : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (all : Fin (n + 1) ↪ s.Active) (hAll : t.root ∉ deletionOrderedRouteSupport all)
  (hFrozen : Disjoint (deletionOrderedRouteSupport all) t.frozen)
  (ordered : Fin (m + 1) ↪ Fin (n + 1))
  (hRoute : t.root ∉ deletionOrderedRouteSupport (ordered.trans all))
  [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)
  (site : Fin m ↪ Child N) (low : ℝ)

local notation "X" => Torus b.side
local notation "R" => ordered.trans all
local notation "Held" => s.WarmTransportOrderedHeld t R hRoute
local notation "outer" => s.warmTransportHeldOfSubroute t all hAll R hRoute
local notation "allow" => s.warmTransportHeldFixedAllowed t all hAll clearance
local notation "fine" => s.warmTransportHeldFixedAllowed t R hRoute clearance
local notation "extra" => s.warmTransportSubrouteExtraAllowed t all R hRoute clearance
local notation "domain" => fun (i : Fin m) ↦ s.warmTransportCommonEdgeAllowed t all hAll hFrozen v r reg clearance cap visitors fill
  (site i) (ordered i.castSucc) (ordered i.succ) low
local notation "g" => fun (i : Fin m) ↦ s.warmTransportCommonEdgeTarget t all hAll hFrozen v r reg clearance cap visitors fill
  (site i) (ordered i.castSucc) (ordered i.succ) low
local notation "bad" => fun x y ↦ torusDistance b.side x y ≤ clearance
local notation "μ" => (volume : Measure X)
local notation "ν" => Measure.pi (fun _ : Fin m ↦ μ)

theorem warmTransportCommonSurvivingPartition_pos (a : Held) (hN : 0 < N)
    (hClear : clearance < (1 / 4 : ℝ) * torusMeshWidth b.side N)
    (hAllowed : ∀ i, 0 < μ (torusTrimmedMeshCell b.side (site i) (1 / 4) ∩ fine a ∩ domain i (outer a))) :
    0 < ∫ y, deletionCompleteGibbsWeight bad (fun i ↦ (extra a).indicator (g i (outer a))) y ∂ν := by
  let B (i : Fin m) := domain i (outer a)
  let D (i : Fin m) := torusTrimmedMeshCell b.side (site i) (1 / 4) ∩ fine a ∩ B i
  have hSub : deletionOrderedRouteSupport R ⊆ deletionOrderedRouteSupport all := by
    intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_map.mpr ⟨ordered i, Finset.mem_univ _, rfl⟩
  have hMask := s.warmTransportHeldFixedAllowed_subroute_eq t all hAll R hRoute clearance hSub a
  have hSubB (i : Fin m) : D i ⊆ B i := inter_subset_right
  have hBM (i : Fin m) : MeasurableSet (B i) :=
    measurable_prodMk_left (s.measurableSet_warmTransportCommonEdgeAllowed t all hAll hFrozen
      v r reg clearance cap visitors fill (site i) (ordered i.castSucc) (ordered i.succ) low)
  have hEM : MeasurableSet (extra a) := by
    rw [warmTransportSubrouteExtraAllowed_eq s t all ordered hRoute clearance a]
    exact measurableSet_deletionRetainedFixedAllowed _ _ _ _
  let f (i : Fin m) := (extra a).indicator (g i (outer a))
  have hZ (i : Fin m) : 0 < ∫ x, (B i).indicator (fun _ ↦ (1 : ℝ)) x := by
    rw [integral_indicator_const _ (hBM i), smul_eq_mul, mul_one, measureReal_def, ENNReal.toReal_pos_iff]
    exact ⟨(hAllowed i).trans_le (measure_mono (hSubB i)), measure_lt_top _ _⟩
  have hF (i : Fin m) (x : X) : 0 ≤ f i x :=
    indicator_nonneg (fun y _ ↦ div_nonneg
      (indicator_nonneg (fun _ _ ↦ zero_le_one) y) (hZ i).le) x
  have hFi (i : Fin m) : Integrable (f i) μ :=
    (((integrable_const (1 : ℝ)).indicator (hBM i)).div_const _).indicator hEM
  have hFM (i : Fin m) : Measurable (f i) :=
    ((measurable_const.indicator (hBM i)).div_const _).indicator hEM
  have hBad : MeasurableSet {p : X × X | bad p.1 p.2} :=
    measurableSet_le (continuous_torusDistance b.side).measurable measurable_const
  have hp := deletionCompleteGibbsWeight_properties bad hBad f hFM hFi hF
  rw [integral_pos_iff_support_of_nonneg hp.2.2 hp.2.1]
  have hSupport : Set.univ.pi D ⊆ Function.support (deletionCompleteGibbsWeight bad f) := by
    intro y hy
    have hY (i : Fin m) : y i ∈ D i := mem_univ_pi.mp hy i
    have hSep (i j : Fin m) (hij : i ≠ j) : ¬ bad (y i) (y j) := by
      intro h
      have h₁ := mem_torusMeshCell_of_mem_trimmed_of_distance_lt b.side hN (site i) (hY i).1.1
        (h.trans_lt hClear)
      have h₂ := torusTrimmedMeshCell_subset b.side hN (site j) (by norm_num) (hY j).1.1
      exact Set.disjoint_left.mp (pairwise_disjoint_torusMeshCell b.side hN
        (fun he ↦ hij (site.injective he))) h₁ h₂
    change deletionCompleteGibbsWeight bad f y ≠ 0
    rw [deletionCompleteGibbsWeight_eq_indicator, ite_eq_left hSep]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    have hExtra : y i ∈ extra a := (hMask ▸ (hY i).1.2 : y i ∈ allow (outer a) ∩ extra a).2
    change (extra a).indicator (deletionNormalizedDensity μ ((B i).indicator (fun _ ↦ 1))) (y i) ≠ 0
    rw [indicator_of_mem hExtra, deletionNormalizedDensity, indicator_of_mem (hSubB i (hY i))]
    exact (div_pos zero_lt_one (hZ i)).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hSupport)
  rw [Measure.pi_pi]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hAllowed i).ne')

end
end BoseEinstein.OpenArmWholePeriodStitch
