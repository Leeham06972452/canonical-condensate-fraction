import BoseEinstein.WarmTransportEndpointFlatnessVariation
import BoseEinstein.WarmTransportEndpointFlatnessGaussian
import BoseEinstein.WarmTransportEndpointGaussianReplacement

/-! Measured warm terminal flatness at the actual Gaussian variation scale. -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext MarkedSegment OAI.HardSphere
open scoped ENNReal Classical

open private crossedRootAnchor from BoseEinstein.OpenArmWholePeriodCanonicalTerminalProfile

noncomputable section

variable (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)
  (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "Raw" => WholePeriodCanonicalRawBranch b T k
local notation "Rep" => wholePeriodCanonicalRecordRepresentative b T k
local notation "Rem" => WholePeriodCanonicalRemainder b T k
local notation "κ" => wholePeriodCanonicalRemainderReference b T k v
local notation "S" => WholePeriodCanonicalRawBranch.crossedStitch
local notation "t" => WholePeriodCanonicalRawBranch.crossedTag
local notation "stitch" => WholePeriodCanonicalRawBranch.stitch
local notation "tag" => WholePeriodCanonicalRawBranch.tag
local notation "root" => OpenArmWholePeriodStitch.FreeRootTag.root
local notation "fill" => fun p : Raw ↦ OpenArmWholePeriodStitch.canonicalFreezeFill (stitch p) (root (tag p))
local notation "z'" => warmTerminalCrossedRecord
local notation "anchor" => crossedRootAnchor b T k
local notation "H" => Subtype.val (wholePeriodCanonicalHalfTime T)

set_option maxHeartbeats 2000000 in
/-- The warm measured profile is flat on its actual terminal cube once
the scalar loss and geometry budgets hold. Both frozen endpoint fits
and the replacement at each permitted endpoint use the original prior. -/
theorem ae_warmTransportTerminalDensity_le_cubeMean_of_quality_variation (α : ℝ)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (site : Fin 3 → Fin m) (sub : Fin 3 → Fin n)
    {w : ℝ} (hw₀ : 0 ≤ w) (hw : w < 1 / 2) {osc : ℝ}
    (hs : 0 ≤ clearance) (hWidth : r = torusMeshWidth b.side m) (hsr : clearance ≤ r)
    (fraction : Fin 2 → ℝ) (hFraction : ∀ i, 0 < fraction i)
    {q ρ : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hρ : 0 < ρ) (quality : ℝ≥0∞) :
    let τ := wholePeriodSegmentDuration T k / 2
    let U := torusTerminalCube b.side site w sub
    let home := torusMeshCell b.side site
    let δ := ((4 * visitors + cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3) /
      torusTerminalCubeWidth b.side m n w ^ 3
    let D := deletionTerminalPairFactor osc (fun _ ↦ deletionTerminalWindingRemainder b.side τ) fraction δ
    22 * r ≤ b.side.val / 2 →
    r * (2 * torusTerminalCubeWidth b.side m n w) ≤ osc * τ → δ < 1 →
    0 < reg → reg ≤ 1 →
    reg ^ (1 / 4 : ℝ) < H → reg ^ (1 / 4 : ℝ) ≤ τ / 4 →
    reg ^ (7 / 4 : ℝ) ≤ reg ^ (1 / 4 : ℝ) / 4 →
    6 * r * reg ^ (1 / 4 : ℝ) ≤ τ * (reg ^ (1 / 16 : ℝ) / 20) →
    6 * r * reg ^ (7 / 4 : ℝ) ≤ τ * (reg ^ (4 / 5 : ℝ) / 2) →
    confinementRange v ≤ reg ^ (4 / 5 : ℝ) →
    confinementRange v ≤ r →
    confinementRange v + 2 * reg ^ (4 / 5 : ℝ) ≤ 2 * r →
    confinementRange v + 2 * (reg ^ (1 / 16 : ℝ) / 10) < clearance →
    (∀ a a' : OAI.HardSphere.GaussianPacking.Point, openArmLiftedNorm (a' - a) ≤ 6 * r →
      OAI.HardSphere.Bridge.law (deletionArmGood τ (2 * H) a a' r reg (confinementRange v))ᶜ ≤ quality) →
    (∀ i, ENNReal.ofReal (fraction i) ≤ 1 - (quality +
      DeletionArmBathGeometry.bathLoss H ((visitors : ℝ) * ((2 * halfPieces k : ℕ) : ℝ)) reg)) →
    ∀ᵐ z : Rem ∂κ α, ∀ x ∈ U,
      warmTransportTerminalDensity b T k v r reg clearance cap visitors q home ρ (z, x) ≤
        D * warmTransportTerminalMean b T k v r reg clearance cap visitors q home U ρ z := by
  intro τ U home δ D hSide hTerminal hδ hu hu₁ hBuffer hCap hFine hCoarseDrift hFineDrift
    hRange hRoom hδRoom hGap hQuality hBudget
  have hr : 0 < r := by rw [hWidth]; exact div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hPrior := ae_warmTerminalCrossedPiecePinsFit_of_priors b T k v r reg clearance cap visitors α
    (fun p a c ↦ warmTerminalCrossedPrior_piecePins_fit_ae p a c r reg clearance cap visitors)
  have hPermitted := ae_warmTerminalPermittedCube_of_priors b T k v r reg clearance cap visitors
    α q hm hn site sub hw₀ hw hs hWidth (hsr.trans hWidth.le)
    (fun p a c ↦ warmTerminalCrossedPrior_piecePins_fit_ae p a c r reg clearance cap visitors)
  filter_upwards [hPrior, hPermitted] with z hFit hPerm
  apply warmTransportTerminalDensity_le_cubeMean_of_permitted_variation b T k v r reg clearance cap visitors
    hm hn site sub hw₀ hw hδ fraction hFraction hq hq₁ hρ z hWidth.le
    (by rw [← hWidth]; linarith only [hSide,hr])
    (by rw [← hWidth]; exact hTerminal)
  intro a c ha
  let p := Rep z.1
  obtain ⟨ξ,_,hPos⟩ := ha.2
  have hRet := ha.1
  obtain ⟨hG,hAG,hClear,hVol⟩ := hPerm a c ξ hRet hPos
  refine ⟨_,hG,hAG,hVol,?_⟩
  intro i x hx
  have hKeep : anchor p a c 0 z.2 ∈ home ∧
      torusDistance b.side (anchor p a c 0 z.2) (anchor p a c 1 z.2) ≤ r := hRet
  have hNear := terminalCube_retainedAnchors_distance_le b.side hm hn site sub hw₀ hw.le
    (fun d ↦ anchor p a c d z.2) hKeep.1 (hKeep.2.trans hWidth.le)
  have hNear' : torusDistance b.side (anchor p a c i z.2) x ≤ 6 * r :=
    (hNear i x hx.2).trans (by rw [← hWidth]; linarith only [hr])
  have hPos' := (S p a c).warmTransportRootArmKernel_ne_zero_of_branch (t p a c) v r reg clearance cap visitors
    (fill p) q (z' p a c z.2) ξ hPos i
  have hDuration : (S p a c).armDuration.val = τ := p.armDuration_eq_halfSegment
  have hHalf : (S p a c).halfTime.val = H := rfl
  rw [← show (S p a c).armDuration.val = wholePeriodSegmentDuration T k / 2 from hDuration]
  apply (S p a c).warmTransportRootArmKernel_directLower_of_permitted (t p a c) v r reg clearance cap visitors
    (fill p) (z' p a c z.2) i ξ x hPos' (hFit a c) hNear' (hClear x hx i) hu hu₁ hr hSide
    (by rw [hHalf]; exact hBuffer) (by rw [hDuration]; exact hCap) hFine
    (by rw [hDuration]; exact hCoarseDrift) (by rw [hDuration]; exact hFineDrift)
    hRange hRoom hδRoom hGap quality (ENNReal.ofReal (fraction i)) (ENNReal.ofReal_pos.mpr (hFraction i))
  · rw [hHalf, hDuration]
    apply hQuality
    rw [openArmLiftedNorm_terminalChart_sub, localTorusPositionProject_lift]
    exact hNear'
  · unfold OpenArmWholePeriodStitch.openRootUnaryBathLoss
    rw [hHalf]
    exact hBudget i

end
end BoseEinstein
