import BoseEinstein.CanonicalSubperiodTerminalPhysicalSiteTests

/-! # Balanced retained-count tails from the explicit physical site tests -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting GoodSiteWitness OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "Lift" => CanonicalSubperiodArmArray b
local notation "lifted" => canonicalSubperiodLiftedMeasure b v T l hr
local notation "ν[" q "," hm "]" => canonicalSubperiodTerminalCellEnvironment b v l hr radius regularity clearance
  anchorCap visitorCap baseline fill T q hm
local notation "visitor" => canonicalSubperiodSiteVisitorFailure b r radius regularity clearance anchorCap visitorCap
local notation "irregular" => canonicalSubperiodSiteIrregularFailure b r radius regularity clearance anchorCap visitorCap
local notation "close" => canonicalSubperiodSiteCloseFailure b r radius regularity clearance anchorCap visitorCap
local notation "shortage" => canonicalSubperiodSiteShortageFailure b r radius regularity clearance anchorCap visitorCap

set_option maxHeartbeats 2000000 in
/-- The physical retained bad-site witness estimate. Its four inputs are
the visitor, irregularity, active same-phase clearance, and short-path
tails on the original canonical lifted law. -/
theorem measure_canonicalSubperiodTerminalFineBad_le_of_actualSiteTests
    (hl : 0 < l) (ht : l + r = T.val⁻¹ / 2) (hZ : 0 < interactionPartitionFunction b v T)
    (hRadius₀ : 0 ≤ radius) (hRange : confinementRange v ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hSplit : ∀ (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
      (root : Fin b.particles) (hRoot : root ∉ F) (x : Torus b.side),
      SubperiodSplitDeficitBoundAE b root v l hr τ σ F hRoot radius regularity clearance
        anchorCap visitorCap baseline fill ε x x)
    {m n L : ℕ} (hm : 0 < m) {R ζ : ℝ}
    (hRadius : radius = torusMeshWidth b.side m) (hClearance : clearance ≤ radius)
    (a : ℝ) (S : Finset GoodSiteWitness.Position) (hS : BalancedPeriodicSites n L R ζ S)
    {pTest : ℝ≥0∞} (hTestBase : pTest ≤ 1) :
    let quota := a * radius ^ 3 / 2
    let pSelection := ENNReal.ofReal (3 * (⌈quota⌉₊ : ℕ) * 2 * q)
    pSelection ≤ 1 →
    (∀ V : Finset GoodSiteWitness.Position, BalancedPeriodicSites n L R ζ V →
      lifted {x | ∀ w ∈ V, subperiodFineSiteTest (m := m) visitor x w} ≤ pTest ^ V.card) →
    (∀ V : Finset GoodSiteWitness.Position, BalancedPeriodicSites n L R ζ V →
      lifted {x | ∀ w ∈ V, subperiodFineSiteTest (m := m) irregular x w} ≤ pTest ^ V.card) →
    (∀ V : Finset GoodSiteWitness.Position, BalancedPeriodicSites n L R ζ V → ∀ phase,
      lifted {x | ∀ w ∈ V, subperiodFineSiteTest (m := m) (close phase) x w} ≤ pTest ^ V.card) →
    (∀ V : Finset GoodSiteWitness.Position, BalancedPeriodicSites n L R ζ V →
      lifted {x | ∀ w ∈ V, subperiodFineSiteTest (m := m) (shortage quota) x w} ≤ pTest ^ V.card) →
    ν[q,hm] {p | ∀ w ∈ S, canonicalSubperiodTerminalFineBad b hm a radius p w} ≤
      goodSiteJointFailureBase 7 (max pTest pSelection) ^ S.card := by
  intro quota pSelection hSelection hVisitor hIrregular hClose hShortage
  simpa only [Fintype.card_fin, Nat.reduceAdd] using
    measure_canonicalSubperiodTerminalFineBad_le_of_physicalTests b v T l hr radius regularity clearance
      anchorCap visitorCap baseline fill hl ht hZ hRadius₀ hRange hε hq hq₁ hScale hqSmall hSplit
      hm hRadius hClearance a S hS (subperiodFineSiteTest visitor) (subperiodFineSiteTest irregular)
      (fun phase ↦ subperiodFineSiteTest (close phase)) (subperiodFineSiteTest (shortage quota))
      (measurableSet_subperiodFineSiteTest visitor
        (measurableSet_canonicalSubperiodSiteVisitorFailure b r radius regularity clearance anchorCap visitorCap))
      (measurableSet_subperiodFineSiteTest irregular
        (measurableSet_canonicalSubperiodSiteIrregularFailure b r radius regularity clearance anchorCap visitorCap))
      (fun phase ↦ measurableSet_subperiodFineSiteTest (close phase)
        (measurableSet_canonicalSubperiodSiteCloseFailure b r radius regularity clearance anchorCap visitorCap phase))
      (measurableSet_subperiodFineSiteTest (shortage quota)
        (measurableSet_canonicalSubperiodSiteShortageFailure b r radius regularity clearance anchorCap visitorCap quota))
      hTestBase hVisitor hIrregular hClose hShortage
      (Filter.Eventually.of_forall fun p site ↦
        canonicalSubperiodSitePass_of_neighborhoodPass b r radius regularity clearance anchorCap visitorCap quota site p)
      hSelection

end
end BoseEinstein
