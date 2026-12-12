import BoseEinstein.WarmTransportHeldLabelledRoute
import BoseEinstein.WarmRoundedMarkShortageComposition

/-! # Actual interior label counts on a sampled warm route -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped ENNReal

noncomputable section

set_option quotPrecheck false

variable {b : Box} {k n : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (marks : Fin (n + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport marks)

local notation "H" => s.WarmTransportOrderedHeld t marks hRoot
local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "G" => deletionOrderedRouteSupport marks

/-- Removing the only reserved label leaves at least half of the integer
route quota in the actual ordered home-label set. -/
theorem warmTransportHeldCompactCount_halfQuota_le_homeLabelCard (hFrozen : Disjoint G F)
    (r : ℝ) {home sites : Set X} (hSubset : home ⊆ sites) {a : H}
    (ha : a ∈ s.warmTransportClosedRetainedHeldEvent t marks hRoot r sites)
    {quota : ℕ} (hQuota : 1 < quota)
    (hCount : (quota : ℝ≥0∞) ≤ s.warmTransportHeldCompactCount t marks hRoot r home a) :
    (quota : ℝ) / 2 ≤ (s.warmTransportOrderedHomeLabels t marks hRoot hFrozen home a).card := by
  let card := (s.warmTransportOrderedHomeLabels t marks hRoot hFrozen home a).card
  have hBound : (quota : ℝ≥0∞) ≤ (card : ℝ≥0∞) + 1 :=
    hCount.trans (s.warmTransportHeldCompactCount_homeLabel_bounds t marks hRoot hFrozen r home sites hSubset ha).2
  have hNat : quota ≤ card + 1 := by exact_mod_cast hBound
  have hReal : (quota : ℝ) ≤ (card : ℝ) + 1 := by exact_mod_cast hNat
  have hTwo : (2 : ℝ) ≤ quota := by exact_mod_cast Nat.succ_le_of_lt hQuota
  change (quota : ℝ) / 2 ≤ (card : ℝ)
  linarith only [hReal, hTwo]

/-- Read the PMF supply directly from the original sampled-route quota.
The fixed fraction is dimensionless and may be chosen before rounding. -/
theorem ae_warmTransportHeldPhysicalKernel_homeLabelSupply
    {base depth : ℕ} (hb : 4 ≤ base) (x y : ℕ → Child base) (hFrozen : Disjoint G F)
    (r unmarked α : ℝ) {sites : Set X}
    (hSites : ∀ j : Child (base ^ depth), torusMeshCell b.side j ⊆ sites)
    {a : H} (ha : a ∈ s.warmTransportClosedRetainedHeldEvent t marks hRoot r sites)
    (hQuota : 1 < warmRoundedMarkQuota unmarked α r) :
    ∀ᵐ path ∂(s.warmTransportHeldPhysicalKernel t marks hRoot r (warmRoundedMarkQuota unmarked α r)
      (depth := depth) hb x y a), match path with
      | .rejected => True
      | .route p => ∀ j ∈ p.val.support,
          (unmarked / 160) * α * r ^ 3 / 2 ≤
            (s.warmTransportOrderedHomeLabels t marks hRoot hFrozen (torusMeshCell b.side j) a).card := by
  filter_upwards [s.ae_warmTransportHeldPhysicalKernel_quota t marks hRoot r
    (warmRoundedMarkQuota unmarked α r) hb x y a] with path hPath
  cases path with
  | rejected => trivial
  | route p =>
    intro j hj
    have hRound : (unmarked / 160) * α * r ^ 3 ≤ (warmRoundedMarkQuota unmarked α r : ℝ) := by
      unfold warmRoundedMarkQuota
      convert Nat.le_ceil (α * (unmarked * r ^ 3) / 160) using 1
      ring
    exact (div_le_div_of_nonneg_right hRound (by norm_num : (0 : ℝ) ≤ 2)).trans
      (s.warmTransportHeldCompactCount_halfQuota_le_homeLabelCard t marks hRoot hFrozen r (hSites j)
        ha hQuota (hPath j hj))

end
end BoseEinstein.OpenArmWholePeriodStitch
