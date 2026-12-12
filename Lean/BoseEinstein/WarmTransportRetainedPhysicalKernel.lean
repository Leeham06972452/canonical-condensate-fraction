import BoseEinstein.WarmTransportRecursiveRouteKernel
import BoseEinstein.WarmTransportPhysicalRouteFailureBudget

/-! The measurable sampler on the actual compact warm environment. -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set GoodSiteRouting
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false

variable (b : Box) (T : Temperature) (k : ℕ) (r : ℝ) (quota : ℕ)

local notation "Ω" => WarmTransportClosedEnvironment b T k
local notation "observed" => fun site ↦ warmTransportEnvironmentObservedTerminalCount b T k r (torusMeshCell b.side site) univ

/-- Fine badness measured by the compact count available for the
physical route-label draw. -/
def warmTransportRetainedPhysicalLeaf {base depth : ℕ} (z : Ω) (l : ℕ) (v : Child (base ^ l)) : Prop :=
  warmTransportFineHomeShortage b T k (observed : Child (base ^ depth) → Ω → ℝ≥0∞)
    quota z (fun i ↦ (v i).val)

local notation "leaf[" base "," depth "]" => @warmTransportRetainedPhysicalLeaf b T k r quota base depth

theorem measurableSet_warmTransportRetainedPhysicalLeaf {base depth l : ℕ} (v : Child (base ^ l)) :
    MeasurableSet {z | leaf[base, depth] z l v} :=
  measurableSet_warmTransportFineHomeShortage b T k (observed : Child (base ^ depth) → Ω → ℝ≥0∞)
    (fun _ ↦ measurable_warmTransportEnvironmentObservedTerminalCount b T k r (measurableSet_torusMeshCell _ _)
      MeasurableSet.univ) quota (fun i ↦ (v i).val)

variable {base depth : ℕ} (hb : 4 ≤ base) (x y : ℕ → Child base)

local notation "Path" => WarmRouteOutput base depth x y

/-- The canonical warm route draw, before the independent label draws. -/
abbrev warmTransportRetainedPhysicalKernel : Kernel Ω Path :=
  warmPhysicalRouteKernel hb x y (leaf[base, depth])
    (measurableSet_warmTransportRetainedPhysicalLeaf b T k r quota)

local notation "R" => warmTransportRetainedPhysicalKernel b T k r quota (depth := depth) hb x y

/-- The physical path draw uses the compact retained count at all of its
visited sites, including the two endpoints. -/
theorem ae_warmTransportRetainedPhysicalKernel_quota (z : Ω) :
    ∀ᵐ p ∂(R z), match p with
      | .rejected => True
      | .route q => ∀ v ∈ q.val.support,
          (quota : ℝ≥0∞) ≤ observed v z := by
  filter_upwards [ae_warmPhysicalRouteKernel_good hb x y (leaf[base, depth])
    (measurableSet_warmTransportRetainedPhysicalLeaf b T k r quota) z] with p hp
  cases p with
  | rejected => trivial
  | route q =>
    intro v hv
    exact le_of_not_gt (fun h ↦ hp v hv ⟨fun i ↦ (v i).isLt, h⟩)

local notation "A" => {z | Accepted depth (recursivelyGood depth (leaf[base, depth] z))
  (routeObstacle (recursivelyGood depth (leaf[base, depth] z))) x y}

theorem integral_one_sub_warmTransportRetainedPhysicalKernel_acceptance (ν : Measure Ω) :
    (∫ z, 1 - warmTransportRouteAcceptance R (Prod.snd ⁻¹' {WarmRouteOutput.rejected}ᶜ) z ∂ν) =
      ν.real (A : Set Ω)ᶜ :=
  integral_one_sub_warmPhysicalRouteKernel_acceptance hb x y (leaf[base, depth])
    (measurableSet_warmTransportRetainedPhysicalLeaf b T k r quota)
    (fun _ ↦ measurableSet_warmTransportRetainedPhysicalLeaf b T k r quota) ν

theorem integral_warmTransportRetainedPhysicalKernel_pairScore (ν : Measure Ω) (w : Ω → ℝ)
    (radius : ℕ) (κ : ℝ) :
    (∫ z, w z * (∫ p, warmPhysicalRoutePairScore x y radius κ p ∂(R z).prod (R z)) ∂ν) =
      ∫ z, w z * routePatternMoment hb x y (routeLeafPattern (leaf[base, depth] z) depth) radius κ ∂ν := by
  simp_rw [integral_warmPhysicalRouteKernel_pairScore]

set_option maxHeartbeats 1200000 in
/-- The centered encounter cost of the actual two route draws, averaged
with the common endpoint intensity, vanishes as the per-encounter cost
tends to zero. The bound is uniform over depths and endpoints. -/
theorem integral_warmTransportRetainedPhysicalKernel_centeredPairScore_le
    (ν : Measure Ω) [IsProbabilityMeasure ν] (hDepth : 0 < depth) (hb30 : 30 < base)
    (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1) {κ : ℝ} (hκ : 0 ≤ κ)
    (hSmall : κ * (379 * (base : ℝ) * 61 ^ 3) ≤ (319 * (10233 * (base : ℝ)))⁻¹)
    {e δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e) (a c : Ω → ℝ) (ha : Measurable a) (hc : Measurable c) :
    let C := (54 * (10233 * (base : ℝ)) / (1 - Real.exp 1 * (12279600 / (base : ℝ))) + 1) *
      (379 * (base : ℝ) * 61 ^ 3)
    (∫ z, commonDeletionWeight e δ (a z) (c z) *
      (∫ p, (warmPhysicalRoutePairScore x y 30 κ p - warmPhysicalRoutePairScore x y 30 0 p)
        ∂(R z).prod (R z)) ∂ν) ≤ e * (Real.exp (C * κ) - 1) := by
  intro C
  let P (z : Ω) := routeLeafPattern (leaf[base, depth] z) depth
  let M (κ : ℝ) (z : Ω) := routePatternMoment hb x y (P z) 30 κ
  let w (z : Ω) := commonDeletionWeight e δ (a z) (c z)
  let F (z : Ω) := w z * (M κ z - M 0 z)
  let S := Real.exp (C * κ) - 1
  have hNonneg : 0 ≤ C * κ := by
    dsimp only [C]
    exact mul_nonneg
      (mul_nonneg (add_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr hContract.le)) zero_le_one)
        (by positivity)) hκ
  have hS : 0 ≤ S := sub_nonneg.mpr (Real.one_le_exp hNonneg)
  have hEq (z : Ω) : (∫ p,
      (warmPhysicalRoutePairScore x y 30 κ p - warmPhysicalRoutePairScore x y 30 0 p) ∂(R z).prod (R z)) =
      M κ z - M 0 z :=
    integral_warmPhysicalRouteKernel_pairScore_sub_zero hb x y (leaf[base, depth])
      (measurableSet_warmTransportRetainedPhysicalLeaf b T k r quota) z 30 κ
  have hM (z : Ω) : M κ z - M 0 z ∈ Icc (0 : ℝ) S := by
    refine ⟨?_, ?_⟩
    · rw [← hEq z]
      apply integral_nonneg
      rintro ⟨p, q⟩
      cases p <;> cases q <;> simp only [warmPhysicalRoutePairScore, sub_self, zero_mul, Real.exp_zero]
      all_goals first | exact le_rfl | exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hκ (Nat.cast_nonneg _)))
    · dsimp only [M]
      by_cases hA : Accepted depth (recursivelyGood depth (routePatternLeaf (P z)))
          (routeObstacle (recursivelyGood depth (routePatternLeaf (P z)))) x y
      · have hBound := routePatternMoment_exp30_le hb x y (P z) hDepth hb30 hContract hκ hSmall
        rw [routePatternMoment_zero_eq_indicator, ite_eq_left hA]
        convert sub_le_sub_right hBound 1 using 2
        congr 1
        dsimp only [C]
        ring
      · rw [routePatternMoment_zero_of_rejected hb x y _ _ _ hA,
          routePatternMoment_zero_of_rejected hb x y _ _ _ hA, sub_zero]
        exact hS
  have hF (z : Ω) : F z ∈ Icc 0 (e * S) := by
    have hw := commonDeletionWeight_mem_Icc hδ₀ hδ (a z) (c z)
    exact ⟨mul_nonneg hw.1 (hM z).1, mul_le_mul hw.2 (hM z).2 (hM z).1 (hδ₀.trans hδ)⟩
  have hMeas (κ : ℝ) : Measurable (M κ) := measurable_routeEnvironmentMoment hb x y (leaf[base, depth])
    (measurableSet_warmTransportRetainedPhysicalLeaf b T k r quota) 30 κ
  have hInt : Integrable F ν := (integrable_const (e * S)).mono'
    ((measurable_commonDeletionWeight ha hc).mul ((hMeas κ).sub (hMeas 0))).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ (Real.norm_of_nonneg (hF z).1).trans_le (hF z).2)
  simp_rw [hEq]
  change (∫ z, F z ∂ν) ≤ e * S
  exact (integral_mono hInt (integrable_const _) (fun z ↦ (hF z).2)).trans_eq (by simp)

end
end BoseEinstein
