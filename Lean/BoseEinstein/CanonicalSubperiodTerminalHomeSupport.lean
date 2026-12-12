import BoseEinstein.DeletionTransportSubperiodObservedReach
import BoseEinstein.SparseFieldTorusSmoothingMesh
import BoseEinstein.CanonicalSubperiodTerminalRetention
import BoseEinstein.DeletionTransportSupportedSplitStaticTests

/-! # A home-site retained profile has bounded physical support -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal

noncomputable section

open private subperiodSplitTestedArm_faces_observed from BoseEinstein.DeletionTransportSupportedSplitPinSeparation

variable {b : Box} (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "Pos" => Torus b.side
local notation "K" => subperiodTerminalPairKernel v hr radius regularity clearance anchorCap visitorCap baseline fill
local notation "weight" => subperiodTerminalAssignmentWeight v l hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "retained" => canonicalSubperiodTerminalRetainedDensity v l hr radius regularity clearance
  anchorCap visitorCap baseline fill

set_option maxHeartbeats 1000000 in
/-- A nonzero tested root kernel obeys the same six-radius reach as the
canonical paired candidate, for each of the actual root arms. -/
theorem subperiodTerminalPairKernel_reach_of_ne_zero
    (tag : SubperiodRemainderTag b) (p : SubperiodRemainderFibre b tag)
    (a : SubperiodTerminalAssignment tag) (d : Fin 2) (x : Pos) (hx : K tag p a d x ≠ 0) :
    torusDistance b.side (subperiodTerminalPairAnchor tag p a d) x ≤ 6 * radius := by
  let z := subperiodTerminalSplitRecord tag p
  let root := tag.1
  let F := tag.frozen
  let τ := a.1.val
  let σ := a.2.val
  let j := subperiodSplitRootArm tag.root_not_mem_frozen d
  let D := subperiodSplitFreezeData b root x x r radius regularity clearance anchorCap visitorCap
  let pin := subperiodSplitArmPins b root τ σ x x j.val z.1
  have hMass : subperiodSplitTestedArmMeasure b root v τ σ F hr x x radius regularity
      clearance anchorCap visitorCap baseline Finset.univ fill z j univ ≠ 0 := by
    intro h
    apply hx
    unfold subperiodTerminalPairKernel subperiodSplitObservedArmFactor
    change _ * subperiodSplitTestedArmMeasure b root v τ σ F hr x x radius regularity
      clearance anchorCap visitorCap baseline Finset.univ fill z j univ = _
    rw [h, mul_zero]
  obtain ⟨p₀, hFit, hAllowed⟩ := subperiodSplitTestedArm_faces_observed b root v hr τ σ F radius regularity
    clearance anchorCap visitorCap baseline fill x x z j hMass
  have hAnchor : pin.1 0 = subperiodTerminalPairAnchor tag p a d := by
    unfold pin
    rw [subperiodSplitArmPins_eq_observed]
    rfl
  have hObs : pin.1 0 = CanonicalSubperiodPair.observedAnchor D τ σ F z.1 j := by
    unfold pin
    rw [subperiodSplitArmPins_eq_observed]
    rfl
  have hEnd : pin.2 0 = D.markPosition z.1 j.val.1 j.val.2 := by
    unfold pin
    rw [subperiodSplitArmPins_eq_observed]
    rfl
  have hEndX : pin.2 0 = x := by
    rw [hEnd]
    change subperiodSplitMarkPosition b root x x z.1 root d = _
    rw [subperiodSplitMarkPosition_root]
    fin_cases d <;> rfl
  have hStatic := subperiodRetainedStaticTests_of_allowed D F baseline fill z j p₀ hAllowed
    (subperiodCanonicalAnchorTag τ σ j.val) (localTorusPositionLift b.side (pin.1 0))
      (deletionTerminalArmEnd b.side (localTorusPositionLift b.side (pin.1 0)) (pin.2 0))
      hFit.1 (hFit.2.trans (hObs.symm.trans (localTorusPositionProject_lift b.side _).symm))
  have hReach := subperiodRetainedStaticTests_reach D F baseline fill z j pin hEnd hStatic
  rwa [hAnchor, hEndX] at hReach

private theorem subperiodTerminalPairKernel_ne_zero_of_assignmentWeight
    (tag : SubperiodRemainderTag b) (p : SubperiodRemainderFibre b tag)
    (a : SubperiodTerminalAssignment tag) (d : Fin 2) (q : ℝ) (x : Pos)
    (hx : weight tag p a q x ≠ 0) : K tag p a d x ≠ 0 := by
  intro h
  apply hx
  rw [subperiodTerminalAssignmentWeight_eq_pair]
  let A := deletionRetainedFixedAllowed b.side Finset.univ (subperiodTerminalBathCenter tag p) clearance
  by_cases hxA : x ∈ A
  · have hProd : (∏ i : Fin 2, K tag p a i x) = 0 := Finset.prod_eq_zero (Finset.mem_univ d) h
    simp only [A, indicator_of_mem hxA, hProd, mul_zero]
  · simp only [A, indicator_of_notMem hxA, mul_zero]

/-- The torus ball containing all mark positions of positive retained
weight at a specified home. Its radius is independent of the box size
when the physical radius and mesh width have fixed bounds. -/
def subperiodTerminalHomeSupport (L : SideLength) {m : ℕ} (site : Fin 3 → Fin m) (radius : ℝ) : Set (Torus L) :=
  deletionTorusExclusionBall L (torusMeshCenter L site) (6 * radius + torusMeshWidth L m)

set_option maxHeartbeats 1000000 in
theorem canonicalSubperiodTerminalRetainedDensity_eq_zero_off_homeSupport
    {m : ℕ} (hm : 0 < m) (site : Fin 3 → Fin m) (q : ℝ)
    (p : SubperiodRemainder b) (x : Pos)
    (hx : x ∉ subperiodTerminalHomeSupport b.side site radius) :
    retained (subperiodTerminalSiteRetention site) q p x = 0 := by
  unfold canonicalSubperiodTerminalRetainedDensity
  apply Finset.sum_eq_zero
  intro a ha
  have hHome := ((mem_subperiodTerminalSiteRetention site p.1 p.2 a).mp ha).1
  have hNear := sparseField_torusMeshCell_dist_center_le b.side hm site hHome
  by_contra h
  have hWeight : weight p.1 p.2 a q x ≠ 0 := fun h₀ ↦ h (by rw [h₀, ENNReal.toReal_zero])
  have hK := subperiodTerminalPairKernel_ne_zero_of_assignmentWeight v l hr radius regularity clearance anchorCap
    visitorCap baseline fill p.1 p.2 a 0 q x hWeight
  have hReach := subperiodTerminalPairKernel_reach_of_ne_zero v hr radius regularity clearance anchorCap visitorCap
    baseline fill p.1 p.2 a 0 x hK
  apply hx
  change torusDistance b.side (torusMeshCenter b.side site) x ≤ _
  exact (torusDistance_triangle b.side _ (subperiodTerminalPairAnchor p.1 p.2 a 0) x).trans
    (by linarith only [hNear, hReach])

end
end BoseEinstein
