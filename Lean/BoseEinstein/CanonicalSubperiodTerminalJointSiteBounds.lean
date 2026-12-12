import BoseEinstein.CanonicalSubperiodTerminalActualBalancedTail
import BoseEinstein.CanonicalSubperiodTerminalSiteFailure
import BoseEinstein.GoodSiteBalancedSingleton

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OpenArmSubperiodFreezeData GoodSiteWitness
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (r radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)

local notation "Lift" => CanonicalSubperiodArmArray b
local notation "D" => canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
local notation "visitorFail" => canonicalSubperiodSiteVisitorFailure b r radius regularity clearance anchorCap visitorCap
local notation "irregularFail" => canonicalSubperiodSiteIrregularFailure b r radius regularity clearance anchorCap visitorCap
local notation "closeFail" => canonicalSubperiodSiteCloseFailure b r radius regularity clearance anchorCap visitorCap
local notation "shortageFail" => canonicalSubperiodSiteShortageFailure b r radius regularity clearance anchorCap visitorCap

/-- Bounds for the four original path tests on one law and mesh. -/
structure CanonicalSubperiodJointSiteBounds {m : ℕ} (μ : Measure Lift) (n L : ℕ)
    (period ζ quota : ℝ) (p : ℝ≥0∞) : Prop where
  visitor : ∀ S : Finset GoodSiteWitness.Position, BalancedPeriodicSites n L period ζ S →
    μ {x | ∀ w ∈ S, subperiodFineSiteTest (m := m) visitorFail x w} ≤ p ^ S.card
  irregular : ∀ S : Finset GoodSiteWitness.Position, BalancedPeriodicSites n L period ζ S →
    μ {x | ∀ w ∈ S, subperiodFineSiteTest (m := m) irregularFail x w} ≤ p ^ S.card
  close : ∀ S : Finset GoodSiteWitness.Position, BalancedPeriodicSites n L period ζ S → ∀ phase,
    μ {x | ∀ w ∈ S, subperiodFineSiteTest (m := m) (closeFail phase) x w} ≤ p ^ S.card
  shortage : ∀ S : Finset GoodSiteWitness.Position, BalancedPeriodicSites n L period ζ S →
    μ {x | ∀ w ∈ S, subperiodFineSiteTest (m := m) (shortageFail quota) x w} ≤ p ^ S.card

/-- The same joint estimates control the single-site intensity error. -/
theorem CanonicalSubperiodJointSiteBounds.measureReal_sitePass_compl_le
    {m n L : ℕ} (hMesh : m = n * L) (hL : 0 < L) {period ζ quota : ℝ} (hζ : 0 ≤ ζ)
    (site : Child m) (μ : Measure Lift) {p : ℝ≥0∞} (hp : p ≠ ∞)
    (h : CanonicalSubperiodJointSiteBounds b r radius regularity clearance anchorCap visitorCap
      (m := m) μ n L period ζ quota p) :
    μ.real {x | ¬(D).SitePass (canonicalSubperiodFreezeSample b x) (torusMeshCenter b.side site)} ≤ 5 * p.toReal := by
  let w : GoodSiteWitness.Position := fun i ↦ (site i).val
  have hW : BalancedPeriodicSites n L period ζ {w} :=
    balancedPeriodicSites_singleton hL hζ (fun i ↦ hMesh ▸ (site i).isLt)
  have hEvent (test : Child m → Lift → Prop) :
      {x | ∀ y ∈ ({w} : Finset GoodSiteWitness.Position), subperiodFineSiteTest test x y} = {x | test site x} := by
    ext x
    simpa only [Finset.mem_singleton, forall_eq, mem_ofPred_eq] using subperiodFineSiteTest_of_site test x site
  apply measureReal_canonicalSubperiodSitePass_compl_le b r radius regularity clearance anchorCap visitorCap site μ hp
  · simpa only [hEvent, Finset.card_singleton, pow_one] using h.visitor {w} hW
  · simpa only [hEvent, Finset.card_singleton, pow_one] using h.irregular {w} hW
  · intro phase
    simpa only [hEvent, Finset.card_singleton, pow_one] using h.close {w} hW phase

end
end BoseEinstein
