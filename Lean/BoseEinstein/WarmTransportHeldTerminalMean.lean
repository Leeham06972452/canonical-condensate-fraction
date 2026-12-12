import BoseEinstein.WarmTransportHeldObservedCount
import BoseEinstein.WarmTransportRetainedMarkovLaw
import BoseEinstein.WarmTransportOrderedHomeCount
import BoseEinstein.CanonicalSubperiodTerminalHitCount

/-! # Expected terminal hits in the actual warm held environment -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 160000

variable {b : Box} {k m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (mark : Fin (m + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport mark)
  (hFrozen : Disjoint (deletionOrderedRouteSupport mark) t.frozen)

local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "G" => deletionOrderedRouteSupport mark
local notation "C" => s.PhysicalFreezeBranchRecord F
local notation "Held" => s.WarmTransportOrderedHeld t mark hRoot
local notation "routeEquiv" => s.warmTransportOrderedClosedRoute t mark hRoot
local notation "Pos" => Fin (m + 1) → X
local notation "coordVolume" => Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure X))
local notation "labels" => s.warmTransportOrderedHomeLabels t mark hRoot hFrozen
local notation "retain" => s.warmTransportRetainedMovingSet t

/-- The real count of moving labels in a terminal region, with home
membership determined by the held environment. -/
def warmTransportOrderedTerminalCount (home U : Set X) (p : Held × Pos) : ℝ :=
  ∑ j ∈ labels home p.1, U.indicator 1 (p.2 j)

local notation "countHits" => s.warmTransportOrderedTerminalCount t mark hRoot hFrozen

theorem measurable_warmTransportOrderedTerminalCount {home U : Set X}
    (hHome : MeasurableSet home) (hU : MeasurableSet U) : Measurable (countHits home U) := by
  unfold warmTransportOrderedTerminalCount
  simp_rw [warmTransportOrderedHomeLabels, Finset.sum_filter]
  apply Finset.measurable_fun_sum
  intro j _
  exact ((measurable_const.indicator hU).comp ((measurable_pi_apply j).comp measurable_snd)).ite
    (measurable_fst ((s.measurable_warmTransportOrderedIncomingAnchor t mark hRoot hFrozen j) hHome))
    measurable_const

theorem warmTransportOrderedTerminalCount_mem_Icc (home U : Set X) (p : Held × Pos) :
    countHits home U p ∈ Icc (0 : ℝ) (m + 1 : ℕ) := by
  have h (i : Fin (m + 1)) : U.indicator (1 : X → ℝ) (p.2 i) ∈ Icc (0 : ℝ) 1 := by
    by_cases hi : p.2 i ∈ U <;> simp [hi, Set.indicator]
  refine ⟨Finset.sum_nonneg (fun j _ ↦ (h j).1), ?_⟩
  calc
    _ ≤ ∑ _j ∈ labels home p.1, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (h i).2
    _ = ((labels home p.1).card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin (m + 1))

/-- The conditional moving count is exactly the sum of the individual
terminal hit probabilities in the retained home. -/
theorem integral_warmTransportOrderedTerminalCount (home : Set X) {U : Set X} (hU : MeasurableSet U)
    (a : Held) (μ : Measure Pos) [IsFiniteMeasure μ] :
    (∫ u, countHits home U (a, u) ∂μ) =
      ∑ j ∈ labels home a, μ.real {u | u j ∈ U} := by
  let hit (j : Fin (m + 1)) : Set Pos := {u | u j ∈ U}
  have hHit (j : Fin (m + 1)) : MeasurableSet (hit j) := (measurable_pi_apply j) hU
  have hRead (j : Fin (m + 1)) (u : Pos) : U.indicator (1 : X → ℝ) (u j) = (hit j).indicator 1 u := by
    simp only [Set.indicator, hit, mem_ofPred_eq, Pi.one_apply]
  change (∫ u, ∑ j ∈ labels home a, U.indicator (1 : X → ℝ) (u j) ∂μ) = _
  simp_rw [hRead]
  rw [integral_finsetSum (μ := μ) (f := fun j ↦ (hit j).indicator (1 : Pos → ℝ)) (labels home a)
    (fun j _ ↦ (integrable_const (1 : ℝ)).indicator (hHit j))]
  exact Finset.sum_congr rfl fun j _ ↦ integral_indicator_one (hHit j)

set_option maxHeartbeats 1300000 in
/-- The actual retained physical count agrees with the real ordered
count of the same terminal hits. -/
theorem warmTransportMovingObservedTerminalCount_toReal_eq_ordered
    (r : ℝ) {home sites U : Set X} (hSubset : home ⊆ sites) (z : C)
    (hStratum : retain r sites z.1.1 = G) :
    (s.warmTransportMovingObservedTerminalCount t r home U z).toReal = countHits home U (routeEquiv z) := by
  unfold warmTransportMovingObservedTerminalCount
  rw [s.sum_warmTransportRetainedMovingSet_eq_orderedHomeLabels t mark hRoot hFrozen
    r home sites hSubset z hStratum (U.indicator (1 : X → ℝ≥0∞))]
  have hFin (j : Fin (m + 1)) : U.indicator (1 : X → ℝ≥0∞) ((routeEquiv z).2 j) ≠ ∞ := by
    by_cases h : (routeEquiv z).2 j ∈ U <;> simp [Set.indicator, h]
  rw [ENNReal.toReal_sum fun j _ ↦ hFin j]
  exact Finset.sum_congr rfl fun j _ ↦ by
    by_cases h : (routeEquiv z).2 j ∈ U <;> simp [Set.indicator, h]

variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "ν" => s.warmTransportOrderedHeldMeasure t mark hRoot
local notation "w" => s.warmTransportOrderedClosedRouteWeight t mark hRoot v r reg clearance cap visitors fill
local notation "closed" q => s.warmTransportPhysicalClosedRecordLaw F v r reg clearance cap visitors fill q t.selection

set_option maxHeartbeats 2200000 in
/-- Averaging the exact terminal hits on the measured held stratum
contracts the observed (L^1) error, with an additive allowance for the
single auxiliary mark removed from the moving set. -/
theorem exists_warmTransportHeldTerminalMean_deviation_le
    {home sites U : Set X} (hHome : MeasurableSet home) (hSites : MeasurableSet sites)
    (hU : MeasurableSet U) (hSubset : home ⊆ sites)
    {q d : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hd : 0 < d) (target : ℝ) :
    let P := ((closed q) univ)⁻¹ • closed q
    let S := {z : C | retain r sites z.1.1 = G}
    let μ := (deletionExteriorMeasure ν coordVolume (w q)).restrict (s.warmTransportClosedRetainedHeldEvent
      t mark hRoot r sites)
    ∃ κ : Kernel Held Pos, IsMarkovKernel κ ∧
      (κ =ᵐ[μ] deletionExteriorConditional coordVolume (w q)) ∧
      ((P.restrict S).map routeEquiv) = μ ⊗ₘ κ ∧
      (∫ a, |(∑ j ∈ labels home a, (κ a).real {u | u j ∈ U}) / d - target| ∂μ) ≤
        (∫ z, |(s.warmTransportObservedTerminalCount F r t.selection home U z).toReal / d - target| ∂P.restrict S) +
          (P.restrict S).real univ / d := by
  intro P S μ
  obtain ⟨κ, hκ, hVersion, hMap⟩ := s.exists_markov_warmTransportRetainedClosedStratum t mark hRoot v r reg
    clearance cap visitors fill hFrozen sites hSites hq hq₁
  let _ : IsMarkovKernel κ := hκ
  refine ⟨κ, hκ, hVersion, hMap, ?_⟩
  have hP : P univ ≤ 1 := by
    change ((closed q) univ)⁻¹ * (closed q) univ ≤ 1
    by_cases hZero : (closed q) univ = 0
    · simp [hZero]
    by_cases hTop : (closed q) univ = ∞
    · simp [hTop]
    rw [ENNReal.inv_mul_cancel hZero hTop]
  let _ : IsFiniteMeasure P := ⟨hP.trans_lt ENNReal.one_lt_top⟩
  let P' := P.restrict S
  have hνMass : μ univ = P' univ := by
    calc
      _ = (μ ⊗ₘ κ) (univ ×ˢ univ) := by
        rw [Measure.compProd_apply_prod MeasurableSet.univ MeasurableSet.univ]
        simp only [measure_univ, setLIntegral_one]
      _ = _ := by rw [univ_prod_univ, ← hMap, Measure.map_apply (routeEquiv).measurable MeasurableSet.univ, preimage_univ]
  let _ : IsFiniteMeasure μ := ⟨hνMass.trans_lt (measure_lt_top P' univ)⟩
  let g (p : Held × Pos) := countHits home U p / d - target
  let B := ((m + 1 : ℕ) : ℝ) / d + |target|
  have hg : Measurable g := ((s.measurable_warmTransportOrderedTerminalCount t mark hRoot hFrozen hHome hU).div_const
    d).sub measurable_const
  have hBound (p : Held × Pos) : ‖g p‖ ≤ B := by
    have hp := s.warmTransportOrderedTerminalCount_mem_Icc t mark hRoot hFrozen home U p
    rw [Real.norm_eq_abs, show g p = countHits home U p / d - target from rfl]
    calc
      _ ≤ |countHits home U p / d| + |target| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (countHits home U p / d) 0 target
      _ ≤ _ := by
        rw [abs_of_nonneg (div_nonneg hp.1 hd.le)]
        exact add_le_add (div_le_div_of_nonneg_right hp.2 hd.le) le_rfl
  have hInt : Integrable g (μ ⊗ₘ κ) :=
    (integrable_const B).mono' hg.aestronglyMeasurable (Eventually.of_forall hBound)
  have hMean (a : Held) :
      (∫ u, g (a, u) ∂κ a) = (∑ j ∈ labels home a, (κ a).real {u | u j ∈ U}) / d - target := by
    have hI : Integrable (fun u ↦ countHits home U (a, u)) (κ a) :=
      (integrable_const ((m + 1 : ℕ) : ℝ)).mono'
        ((s.measurable_warmTransportOrderedTerminalCount t mark hRoot hFrozen hHome hU).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun u ↦ by
          have h := s.warmTransportOrderedTerminalCount_mem_Icc t mark hRoot hFrozen home U (a, u)
          rw [Real.norm_eq_abs, abs_of_nonneg h.1]
          exact h.2)
    change (∫ u, countHits home U (a, u) / d - target ∂κ a) = _
    rw [integral_sub (hI.div_const _) (integrable_const _), integral_div, integral_const, probReal_univ, one_smul,
      s.integral_warmTransportOrderedTerminalCount t mark hRoot hFrozen home hU a (κ a)]
  have hConditional := integral_abs_kernelMean_le μ κ hg.stronglyMeasurable hInt
  simp_rw [hMean] at hConditional
  rw [← hMap, integral_map (routeEquiv).measurable.aemeasurable hg.abs.aestronglyMeasurable] at hConditional
  have hS : MeasurableSet S :=
    (s.measurableSet_warmTransportRetainedMovingSet_eq t r sites hSites G).preimage measurable_fst.fst
  let f (z : C) := |(s.warmTransportObservedTerminalCount F r t.selection home U z).toReal / d - target|
  have hf : Integrable f P' := by
    have hM := s.measurable_warmTransportObservedTerminalCount F r t.selection hHome hU
    have hCount : Integrable (fun z : C ↦ (s.warmTransportObservedTerminalCount F r t.selection home U z).toReal) P' :=
      (integrable_const (Fintype.card s.Active : ℝ)).mono' hM.ennreal_toReal.aestronglyMeasurable
        (Eventually.of_forall fun z ↦ by
          have hE : s.warmTransportEligibleTerminalCount U z.1 ≤ (Fintype.card s.Active : ℝ≥0∞) := by
            unfold warmTransportEligibleTerminalCount
            calc
              _ ≤ ∑ _i : s.Active, (1 : ℝ≥0∞) := by
                apply Finset.sum_le_sum
                intro i _
                by_cases hi : s.physicalFreezeEnds z.1 i 0 ∈ U <;> simp [Set.indicator, hi]
              _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_natCast]
          exact ENNReal.toReal_mono (ENNReal.natCast_ne_top _)
            ((s.warmTransportObservedTerminalCount_le_eligible F r t.selection home U z).trans hE))
    exact ((hCount.div_const d).sub (integrable_const target)).abs
  have hG : Integrable (fun z ↦ |g (routeEquiv z)|) P' :=
    (integrable_map_measure hg.abs.aestronglyMeasurable (routeEquiv).measurable.aemeasurable).mp (hMap.symm ▸ hInt.abs)
  have hLift : ∀ᵐ z ∂P', |g (routeEquiv z)| ≤ f z + 1 / d := by
    filter_upwards [ae_restrict_mem hS] with z hz
    change |countHits home U (routeEquiv z) / d - target| ≤ f z + 1 / d
    rw [← s.warmTransportMovingObservedTerminalCount_toReal_eq_ordered t mark hRoot hFrozen r hSubset z hz]
    exact s.warmTransportMovingObservedDeviation_le t r home U z hd target
  have hErr := integral_mono_ae hG (hf.add (integrable_const (1 / d))) hLift
  change _ ≤ ∫ z, f z + 1 / d ∂P' at hErr
  rw [integral_add hf (integrable_const (1 / d)), integral_const, smul_eq_mul, mul_one_div] at hErr
  exact hConditional.trans hErr

end
end BoseEinstein.OpenArmWholePeriodStitch
