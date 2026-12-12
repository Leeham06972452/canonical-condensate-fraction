import BoseEinstein.WarmTransportEndpointCenteredEvent

/-! The original root arm at a new permitted pin has the direct Gaussian lower bound. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set MarkedSegment OpenArmFreezeContext OAI.HardSphere
open OAI.HardSphere.Bridge OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private openRootAcceptedPins_diagonal from BoseEinstein.WarmTransportEndpointCenteredEvent
open private withPins measurableSet_withPins withPins_ae from BoseEinstein.DeletionTransportArmBathFromGeometry

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable [Fintype s.Exterior]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "L" => b.side
local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "F" => t.frozen
local notation "τ" => s.armDuration.val
local notation "h₀" => s.halfTime.val
local notation "rootArm" => fun d : Fin 2 ↦ (Subtype.mk (t.root, d) t.root_unfrozen : RemainingArm F)
local notation "anchor" => s.rootRecordAnchor t
local notation "pin" => fun x z d ↦ s.openRootAcceptedPins t x x z (rootArm d)
local notation "allowed" => fun x z d ↦ OpenArmLocalVertexFreezeGeometry.allowedArms
  (s.openRootPhysicalFreezeGeometry t.root x r reg clearance cap visitors fill) Finset.univ F
  (s.openRootPhysicalFreezeEnds t.root x x) fill z (rootArm d)

set_option maxHeartbeats 2050000 in
/-- A previously positive root arm can move to any newly permitted pin
in its chord range. The actual admitted centered bridges retain the
Gaussian fraction after the checked quality and frozen-visitor losses. -/
theorem warmTransportRootArmKernel_directLower_of_permitted
    (z : Z) (d : Fin 2) (ξ x : Torus L)
    (hPos : s.warmTransportRootArmKernel t v r reg clearance cap visitors fill z d ξ ≠ 0)
    (hFit : s.OpenRootFrozenPiecePinsFit t 0 0 r reg clearance cap visitors fill z)
    (hNear : torusDistance L (anchor d z) x ≤ 6 * r)
    (hClear : x ∈ s.warmTerminalFrozenEndpointAllowed t r reg clearance cap visitors fill z d)
    (hu : 0 < reg) (hu₁ : reg ≤ 1) (hr : 0 < r)
    (hSide : 22 * r ≤ b.side.val / 2)
    (hBuffer : reg ^ (1 / 4 : ℝ) < h₀) (hCap : reg ^ (1 / 4 : ℝ) ≤ τ / 4)
    (hFine : reg ^ (7 / 4 : ℝ) ≤ reg ^ (1 / 4 : ℝ) / 4)
    (hCoarseDrift : 6 * r * reg ^ (1 / 4 : ℝ) ≤ τ * (reg ^ (1 / 16 : ℝ) / 20))
    (hFineDrift : 6 * r * reg ^ (7 / 4 : ℝ) ≤ τ * (reg ^ (4 / 5 : ℝ) / 2))
    (hRange : confinementRange v ≤ reg ^ (4 / 5 : ℝ))
    (hRangeRoom : confinementRange v ≤ r)
    (hδRoom : confinementRange v + 2 * reg ^ (4 / 5 : ℝ) ≤ 2 * r)
    (hGap : confinementRange v + 2 * (reg ^ (1 / 16 : ℝ) / 10) < clearance)
    (quality fraction : ℝ≥0∞) (hFraction : 0 < fraction) :
    let a := localTorusPositionLift L (anchor d z)
    let y := deletionTerminalArmEnd L a x
    law (deletionArmGood τ (2 * h₀) a y r reg (confinementRange v))ᶜ ≤ quality →
    fraction ≤ 1 - (quality + s.openRootUnaryBathLoss reg visitors) →
    fraction * deletionArmDirectGaussian τ (torusLocalPosition L (anchor d z) x) ≤
      s.warmTransportRootArmKernel t v r reg clearance cap visitors fill z d x := by
  intro a y hQuality hBudget
  let j := rootArm d
  let good := deletionArmGood τ (2 * h₀) a y r reg (confinementRange v)
  have hWidth : reg ^ (1 / 4 : ℝ) ≤ τ := hCap.trans (by linarith only [s.armDuration.property])
  have hProj : localTorusPositionProject L a = anchor d z := localTorusPositionProject_lift L _
  have hPin := openRootAcceptedPins_diagonal s t z d x
  have hPin₀ : (pin x z d).1 0 = anchor d z := by rw [hPin]
  have hPin₁ : (pin x z d).2 0 = x := by rw [hPin]
  have hGood : good.Nonempty := by
    by_contra h
    have hEmpty : good = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    change law goodᶜ ≤ quality at hQuality
    rw [hEmpty, compl_empty, measure_univ] at hQuality
    have hBound : (1 : ℝ≥0∞) ≤ quality + s.openRootUnaryBathLoss reg visitors :=
      hQuality.trans le_self_add
    rw [tsub_eq_zero_of_le hBound] at hBudget
    exact hFraction.not_ge hBudget
  obtain ⟨old,hOld,hTag,hAnchor⟩ := s.exists_warmTerminalAllowed_fitted t r reg clearance cap visitors fill v z d ξ hPos
  have hAllowed (ω : Bridge.Noise) (hω : ω ∈ good) :
      (s.freezeArmIndex j.val,a,y,ω) ∈ allowed x z d :=
    s.warmTerminalCenteredSample_mem_allowed t r reg clearance cap visitors fill z d ξ x old hOld hTag hAnchor
      hu hu₁ hr.le hWidth hCoarseDrift hFineDrift hNear hClear (2 * h₀) (confinementRange v) ω hω
  obtain ⟨ω₀,hω₀⟩ := hGood
  let sample : s.FreezeArm := (s.freezeArmIndex j.val,a,y,ω₀)
  have hFit' := s.openRootFrozenPiecePinsFit_congr t x x r reg clearance cap visitors fill 0 0 z hFit
  have hA : openArmPhysicalAnchor L sample = (pin x z d).1 0 := hProj.trans hPin₀.symm
  have hPins := s.openRootUnaryBathPinGap_of_allowed_fitted_frozen t x x r reg clearance cap visitors fill
    z j sample (hAllowed ω₀ hω₀) rfl hA hFit' hBuffer
  obtain ⟨E,hE,hELoss,hAvoid⟩ := s.exists_openRootUnaryBadBath_of_allowed t v x x r reg clearance cap visitors
    fill z j sample (hAllowed ω₀ hω₀) hA hu hu₁ hSide hBuffer hCap hFine hRange hδRoom hGap hPins
  let U := withPins τ (2 * h₀) a y r reg (confinementRange v)
  let Q := U \ E
  have hU : MeasurableSet U := measurableSet_withPins τ (2 * h₀) a y r reg (confinementRange v)
  have hQ : MeasurableSet Q := hU.diff hE
  have hQLoss : law Qᶜ ≤ quality + s.openRootUnaryBathLoss reg visitors := by
    have hULoss : law Uᶜ ≤ quality := by
      calc
        _ = law goodᶜ := by
          apply measure_congr
          filter_upwards [withPins_ae τ (2 * h₀) a y r reg (confinementRange v)] with ω h
          exact propext (not_congr h)
        _ ≤ _ := hQuality
    have hComplement : Qᶜ = Uᶜ ∪ E := by
      ext ω
      simp only [Q, mem_compl_iff, mem_sdiff, mem_union]
      tauto
    rw [hComplement]
    exact (measure_union_le _ _).trans (add_le_add hULoss hELoss)
  have hQMass : 1 - (quality + s.openRootUnaryBathLoss reg visitors) ≤ law Q := by
    apply tsub_le_iff_right.mpr
    calc
      _ = law Q + law Qᶜ := by
        rw [← measure_union disjoint_compl_right hQ.compl, union_compl_self, measure_univ]
      _ ≤ _ := add_le_add_right hQLoss _
  apply s.warmTransportRootArmKernel_directLower_of_event t v r reg clearance cap visitors fill
    z d x Q hQ fraction (hBudget.trans hQMass)
  intro ω hω
  let p : s.FreezeArm := (s.freezeArmIndex j.val,a,y,ω)
  let γ := openArmPinnedSamplePath L τ p.2
  have hG : ω ∈ good := hω.1.1
  have ha := hAllowed ω hG
  refine ⟨ha,?_⟩
  have hReg : γ ∈ s.wholePeriodPinnedRegularPath reg (pin x z d) := by
    refine ⟨Prod.ext ?_ ?_,?_⟩
    · funext i
      rw [Fin.eq_zero i]
      change openArmPinnedSamplePath L τ (a,y,ω) 0 0 = _
      rw [openArmPinnedSamplePath_apply, hω.1.2.1, hProj, hPin₀]
    · funext i
      rw [Fin.eq_zero i]
      change openArmPinnedSamplePath L τ (a,y,ω) 1 0 = _
      rw [openArmPinnedSamplePath_apply, hω.1.2.2, hPin₁]
      exact deletionTerminalArmEnd_projects L a _
    · intro J hJ
      exact s.wholePeriodNormalizedPieceOscillation_of_openRootAllowed t x x r reg clearance cap visitors fill
        z j p ha J hJ
  apply s.openRootFreezeUnaryDensity_eq_one_of_local_clear t v x x r reg clearance cap visitors fill z j p hr
    hRangeRoom
  · intro q
    change torusDistance L ((pin x z d).1 0) (openArmPinnedSamplePath L τ (a,y,ω) q 0) ≤ 10 * r
    rw [openArmPinnedSamplePath_apply, hPin₀, ← hProj]
    exact (torusDistance_project_le_openArmLiftedNorm L _ _).trans (hG.1.1.1 q)
  · exact s.freezeSlotClock_self_clear_of_deletionArmGood F j a y ω (by linarith only [hSide,hr]) hG
  · have hP₀ : (s.openRootAcceptedPins t x x z j).1 0 = anchor d z := hPin₀
    have hP₁ : (s.openRootAcceptedPins t x x z j).2 0 = x := hPin₁
    have hAvoid' := hAvoid ω hω.2 (by
      intro q
      rw [hP₀, hP₁]
      exact hG.1.1.1 q)
      (by simpa only [hP₀, hP₁] using hReg)
    simpa only [hP₀, hP₁] using hAvoid'

end
end BoseEinstein.OpenArmWholePeriodStitch
