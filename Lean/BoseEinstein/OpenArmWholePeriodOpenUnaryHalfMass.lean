import BoseEinstein.OpenArmWholePeriodOpenUnaryBathMesh

/-! Half of the actual reopened unary law from the local contact budget. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set MarkedSegment OpenArmFreezeContext OAI.HardSphere
open OAI.HardSphere.Bridge
open OAI.HardSphere.Wiener (Time)
open scoped Classical ENNReal

open private withPins measurableSet_withPins withPins_ae from BoseEinstein.DeletionTransportArmBathFromGeometry

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable [Fintype s.Exterior]
variable (v : Interaction) (x y : Torus b.side) (r u clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "F" => t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root F
local notation "R" => RemainingArm F
local notation "T" => s.armDuration.val
local notation "h₀" => s.halfTime.val
local notation "pin" => s.openRootAcceptedPins t x y
local notation "tested" => s.openRootTestedArmKernel t.root v x y r u clearance cap visitors F fill

set_option maxHeartbeats 1550000 in
/-- On a positive original unary branch, the checked quality loss and
actual local visitor contact mesh give the half-mass comparison with
the original free pinned law. -/
theorem openRootTestedArm_half_le_of_bath_pin_gap
    (z : Z) (j : R) (hNZ : tested j z univ ≠ 0)
    (hu : 0 < u) (hu₁ : u ≤ 1) (hr : 0 < r)
    (hSide : 24 * r ≤ b.side.val / 2)
    (hBuffer : u ^ (1 / 4 : ℝ) < h₀) (hCap : u ^ (1 / 4 : ℝ) ≤ T / 4)
    (hFine : u ^ (7 / 4 : ℝ) ≤ u ^ (1 / 4 : ℝ) / 4)
    (hCoarseDrift : 6 * r * u ^ (1 / 4 : ℝ) ≤ T * (u ^ (1 / 16 : ℝ) / 20))
    (hFineDrift : 6 * r * u ^ (7 / 4 : ℝ) ≤ T * (u ^ (4 / 5 : ℝ) / 2))
    (hRange : confinementRange v ≤ u ^ (4 / 5 : ℝ))
    (hRangeRoom : confinementRange v ≤ r)
    (hδRoom : confinementRange v + 2 * u ^ (4 / 5 : ℝ) ≤ 2 * r)
    {gap : ℝ} (hGap : confinementRange v + 2 * (u ^ (1 / 16 : ℝ) / 10) < gap)
    (hPins : s.OpenRootUnaryBathPinGap t x y r u clearance cap visitors fill z j
      (u ^ (1 / 4 : ℝ)) gap) (qualityLoss : ℝ≥0∞) :
    let a := localTorusPositionLift b.side ((pin z j).1 0)
    let a' := deletionTerminalArmEnd b.side a ((pin z j).2 0)
    law (deletionArmGood T (2 * h₀) a a' r u (confinementRange v))ᶜ ≤ qualityLoss →
    ENNReal.ofReal ((1 + deletionTerminalWindingRemainder b.side T) ^ 3) * (2 : ℝ≥0∞)⁻¹ ≤
      1 - (qualityLoss + s.openRootUnaryBathLoss u visitors) →
    (2 : ℝ≥0∞)⁻¹ ≤ tested j z univ := by
  intro a a' hGoodLoss hBudget
  obtain ⟨E, hE, hLoss, hAvoid⟩ := s.exists_openRootUnaryBadBath t v x y r u clearance cap visitors fill
    z j hNZ hu hu₁ (by linarith only [hSide,hr]) hBuffer hCap hFine hRange hδRoom hGap hPins
  let U := withPins T (2 * h₀) a a' r u (confinementRange v)
  have hU : MeasurableSet U := measurableSet_withPins T (2 * h₀) a a' r u (confinementRange v)
  let Q := U \ E
  have hQ : MeasurableSet Q := hU.diff hE
  have hQloss : law Qᶜ ≤ qualityLoss + s.openRootUnaryBathLoss u visitors := by
    have hUloss : law Uᶜ ≤ qualityLoss := by
      calc
        _ = law (deletionArmGood T (2 * h₀) a a' r u (confinementRange v))ᶜ := by
          apply measure_congr
          filter_upwards [withPins_ae T (2 * h₀) a a' r u (confinementRange v)] with β h
          exact propext (not_congr h)
        _ ≤ _ := hGoodLoss
    have hUE : Qᶜ = Uᶜ ∪ E := by
      ext β
      simp only [Q, mem_compl_iff, mem_sdiff, mem_union]
      tauto
    rw [hUE]
    exact (measure_union_le _ _).trans (add_le_add hUloss hLoss)
  have hQMass : 1 - (qualityLoss + s.openRootUnaryBathLoss u visitors) ≤ law Q := by
    apply tsub_le_iff_right.mpr
    calc
      _ = law Q + law Qᶜ := by
        rw [← measure_union disjoint_compl_right hQ.compl, union_compl_self, measure_univ]
      _ ≤ _ := add_le_add_right hQloss _
  have hWidth : u ^ (1 / 4 : ℝ) ≤ T := hCap.trans (by linarith only [s.armDuration.property])
  apply s.openRootTestedArm_half_le_of_centered_good t v x y r u clearance cap visitors fill z j hNZ hu hu₁
    hr.le hWidth hCoarseDrift hFineDrift (by linarith only [hSide,hr]) (2 * h₀) Q hQ
    (fun β hβ ↦ hβ.1.1) _ (hBudget.trans hQMass)
  intro β hβ
  let p : s.FreezeArm := (s.freezeArmIndex j.val,a,a',β)
  let γ := openArmPinnedSamplePath b.side T p.2
  have hProj : localTorusPositionProject b.side a = (pin z j).1 0 := localTorusPositionProject_lift b.side _
  have hGood : β ∈ deletionArmGood T (2 * h₀) a a' r u (confinementRange v) := hβ.1.1
  have hAll : γ ∈ s.wholePeriodPinnedRegularPath u (pin z j) := by
    refine ⟨Prod.ext ?_ ?_,?_⟩
    · funext i
      rw [Fin.eq_zero i]
      change openArmPinnedSamplePath b.side T (a,a',β) 0 0 = _
      rw [openArmPinnedSamplePath_apply, hβ.1.2.1, hProj]
    · funext i
      rw [Fin.eq_zero i]
      change openArmPinnedSamplePath b.side T (a,a',β) 1 0 = _
      rw [openArmPinnedSamplePath_apply, hβ.1.2.2]
      exact deletionTerminalArmEnd_projects b.side a _
    · intro J hJ
      have ha := s.openRootAllowed_of_centered_deletionArmGood t v x y r u clearance cap visitors fill z j
        hNZ hu hu₁ hr.le hWidth hCoarseDrift hFineDrift β hGood
      exact s.wholePeriodNormalizedPieceOscillation_of_openRootAllowed t x y r u clearance cap visitors fill
        z j p ha J hJ
  apply s.openRootFreezeUnaryDensity_eq_one_of_local_clear t v x y r u clearance cap visitors fill z j p hr
    hRangeRoom
  · intro q
    change torusDistance b.side ((pin z j).1 0) (openArmPinnedSamplePath b.side T (a,a',β) q 0) ≤ 10 * r
    rw [openArmPinnedSamplePath_apply, ← hProj]
    exact (torusDistance_project_le_openArmLiftedNorm b.side _ _).trans (hGood.1.1.1 q)
  · exact s.freezeSlotClock_self_clear_of_deletionArmGood F j a a' β (by linarith only [hSide,hr]) hGood
  · exact hAvoid β hβ.2 hGood.1.1.1 hAll

end
end BoseEinstein.OpenArmWholePeriodStitch
