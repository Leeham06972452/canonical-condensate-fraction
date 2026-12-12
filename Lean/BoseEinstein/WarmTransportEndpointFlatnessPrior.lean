import BoseEinstein.WarmTransportEndpointFlatnessLocalCountsAE
import BoseEinstein.WarmTransportEndpointFlatnessPermitted
import BoseEinstein.OpenArmWholePeriodOpenUnaryClippedPins

/-! Fitted frozen clips on the measured warm terminal neighbourhood. -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext MarkedSegment
open scoped ENNReal Classical

open private crossedRootAnchor from BoseEinstein.OpenArmWholePeriodCanonicalTerminalProfile

noncomputable section

variable {b : Box} {T : Temperature} {k : ℕ}

local notation "Raw" => WholePeriodCanonicalRawBranch b T k

/-- The physical root-removed prior on every crossed assignment fits
all original frozen endpoint positions used by the terminal exclusions. -/
theorem warmTerminalCrossedPrior_piecePins_fit_ae (p : Raw) (a : p.Left) (c : p.Right)
    (r reg clearance : ℝ) (cap visitors : ℕ) :
    ∀ᵐ z ∂(p.crossedStitch a c).rootRemovedFreezeRecordMeasure (p.crossedTag a c).frozen (p.crossedTag a c).root,
      (p.crossedStitch a c).OpenRootFrozenPiecePinsFit (p.crossedTag a c) 0 0 r reg clearance cap visitors
        (p.stitch.canonicalFreezeFill p.tag.root) z :=
  (p.crossedStitch a c).rootRemovedFreezeRecordMeasure_frozenPiecePins_fit_ae (p.crossedTag a c) 0 0
    r reg clearance cap visitors (p.stitch.canonicalFreezeFill p.tag.root)

variable (b) (T) (k) (v : Interaction)
  (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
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
local notation "K" => fun (p : Raw) a c z ↦ OpenArmWholePeriodStitch.warmTransportRootArmKernel
  (S p a c) (t p a c) v r reg clearance cap visitors (fill p) (z' p a c z)
local notation "ids" => fun (p : Raw) a c z ↦ OpenArmWholePeriodStitch.warmTerminalEndpointExclusionIds
  (S p a c) (t p a c) r reg clearance cap visitors (fill p) (z' p a c z)
local notation "center" => fun (p : Raw) a c z ↦ OpenArmWholePeriodStitch.warmTerminalEndpointExclusionCenter
  (S p a c) (t p a c) r reg clearance cap visitors (fill p) (z' p a c z)
local notation "anchor" => crossedRootAnchor b T k

set_option maxHeartbeats 1500000 in
/-- The exact physical terminal density satisfies the profile hypothesis
of the warm rectangle once its direct individual heat comparisons are
available on the permitted cube. The fitted records and the uniform
exclusion count come from the original physical priors and cap tests. -/
theorem ae_warmTransportTerminalDensity_le_cubeMean_of_directComparison (α : ℝ)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (site : Fin 3 → Fin m) (sub : Fin 3 → Fin n)
    {w : ℝ} (hw₀ : 0 ≤ w) (hw : w < 1 / 2) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hs : 0 ≤ clearance) (hWidth : r = torusMeshWidth b.side m) (hsr : clearance ≤ r)
    (fraction : Fin 2 → ℝ) (hFraction : ∀ i, 0 < fraction i)
    {q ρ : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hρ : 0 < ρ) :
    let τ := wholePeriodSegmentDuration T k / 2
    let U := torusTerminalCube b.side site w sub
    let home := torusMeshCell b.side site
    let δ := ((4 * visitors + cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3) /
      torusTerminalCubeWidth b.side m n w ^ 3
    let D := deletionTerminalPairFactor t₀ (fun _ ↦ deletionTerminalWindingRemainder b.side τ) fraction δ
    t₀ * r ^ 2 ≤ τ → 4 * r ≤ b.side.val / 4 → 2 * torusTerminalCubeWidth b.side m n w ≤ t₀ ^ 2 * r → δ < 1 →
    (∀ᵐ z : Rem ∂κ α, ∀ (a : (Rep z.1).Left) (c : (Rep z.1).Right) (ξ : X),
      let p := Rep z.1
      let G := deletionRetainedFixedAllowed b.side (ids p a c z.2) (center p a c z.2) clearance ∩ U
      z.2 ∈ wholePeriodCanonicalRetainedRootSet b T k r p a c home →
      ((S p a c).openRootPositiveBranchWeight (t p a c) v ξ ξ r reg clearance cap visitors
        (fill p) q (t p a c).selection (z' p a c z.2)).toReal ≠ 0 →
      ∀ i x, x ∈ G → ENNReal.ofReal (fraction i) * deletionArmDirectGaussian τ
        (torusLocalPosition b.side (anchor p a c i z.2) x) ≤ K p a c z.2 i x) →
    ∀ᵐ z : Rem ∂κ α, ∀ x ∈ U,
      warmTransportTerminalDensity b T k v r reg clearance cap visitors q home ρ (z, x) ≤
        D * warmTransportTerminalMean b T k v r reg clearance cap visitors q home U ρ z := by
  intro τ U home δ D hTime hSide hTerminal hδ hLower
  have hPermitted := ae_warmTerminalPermittedCube_of_priors b T k v r reg clearance cap visitors
    α q hm hn site sub hw₀ hw hs hWidth (hsr.trans hWidth.le)
    (fun p a c ↦ warmTerminalCrossedPrior_piecePins_fit_ae p a c r reg clearance cap visitors)
  filter_upwards [hPermitted, hLower] with z hz hLower
  apply warmTransportTerminalDensity_le_cubeMean_of_permitted b T k v r reg clearance cap visitors
    hm hn site sub hw₀ hw ht₀ hδ fraction hFraction hq hq₁ hρ z hWidth.le
    (hWidth ▸ hTime) (hWidth ▸ hSide) (hTerminal.trans (by rw [← hWidth]))
  intro a c ha
  obtain ⟨ξ, _, hPos⟩ := ha.2
  obtain ⟨hG, hAG, _, hVol⟩ := hz a c ξ ha.1 hPos
  exact ⟨_, hG, hAG, hVol, hLower a c ξ ha.1 hPos⟩

end
end BoseEinstein
