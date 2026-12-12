import BoseEinstein.WarmTransportEndpointFlatnessLocalCounts
import BoseEinstein.WarmTransportEndpointFlatnessScale
import BoseEinstein.DeletionTransportSigmaEnvironment

/-! Simultaneous local physical caps on the common measured warm remainder. -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open scoped ENNReal Classical

open private crossedRootAnchor from BoseEinstein.OpenArmWholePeriodCanonicalTerminalProfile

noncomputable section

variable (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)
  (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "Tag" => WholePeriodCanonicalRecordTag b T k
local notation "Rem" => WholePeriodCanonicalRemainder b T k
local notation "Raw" => WholePeriodCanonicalRawBranch b T k
local notation "κ" => wholePeriodCanonicalRemainderReference b T k v
local notation "rep" => wholePeriodCanonicalRecordRepresentative b T k
local notation "s" => WholePeriodCanonicalRawBranch.stitch
local notation "t" => WholePeriodCanonicalRawBranch.tag
local notation "root" => OpenArmWholePeriodStitch.FreeRootTag.root
local notation "F" => OpenArmWholePeriodStitch.FreeRootTag.frozen
local notation "fill" => fun p : Raw ↦ OpenArmWholePeriodStitch.canonicalFreezeFill (s p) (root (t p))
local notation "hFree" => fun p : Raw ↦ OpenArmWholePeriodStitch.active_of_not_mem_recordedNames (s p) (t p)
local notation "hFrozen" => fun p : Raw ↦ OpenArmWholePeriodStitch.mem_recordedNames_of_frozen (s p) (t p)
local notation "S" => WholePeriodCanonicalRawBranch.crossedStitch
local notation "tag" => WholePeriodCanonicalRawBranch.crossedTag
local notation "ν" => fun p : Raw ↦ OpenArmWholePeriodStitch.rootRemovedFreezeRecordMeasure (s p) (F (t p)) (root (t p))
local notation "cross" => warmTerminalCrossedRecord
local notation "fit" => fun (p : Raw) a c ↦ OpenArmWholePeriodStitch.OpenRootFrozenPiecePinsFit (S p a c)
  (tag p a c) 0 0 r reg clearance cap visitors (fill p)
local notation "νcross" => fun (p : Raw) a c ↦ OpenArmWholePeriodStitch.rootRemovedFreezeRecordMeasure
  (S p a c) (F (tag p a c)) (root (tag p a c))

set_option maxHeartbeats 1000000 in
/-- The a.e. fit of each actual raw prior holds simultaneously after
crossing every assignment in the common measured remainder. -/
theorem ae_warmTerminalCrossedPiecePinsFit_of_priors (α : ℝ)
    (hFit : ∀ (p : Raw) (a : p.Left) (c : p.Right), ∀ᵐ z ∂νcross p a c, fit p a c z) :
    ∀ᵐ z : Rem ∂κ α, ∀ (a : (rep z.1).Left) (c : (rep z.1).Right),
      fit (rep z.1) a c (cross (rep z.1) a c z.2) := by
  let w (i : Tag) := wholePeriodCanonicalMarkWeight b α (rep i).2.2.1
  let M (i : Tag) := ν (rep i)
  unfold wholePeriodCanonicalRemainderReference
  apply Measure.ae_smul_measure
  change ∀ᵐ z : Rem ∂deletionSigmaEnvironment w M, _
  apply deletionSigmaEnvironment_ae
  intro i
  let p := rep i
  change ∀ᵐ z ∂ν p, ∀ (a : p.Left) (c : p.Right), fit p a c (cross p a c z)
  refine ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun c ↦ ?_
  have hMP := (s p).measurePreserving_canonicalFibreRootRemovedFreezeRecordEquiv p.recorded a c (hFree p)
    (root (t p)) (F (t p)) (hFrozen p)
  exact hMP.quasiMeasurePreserving.ae (hFit p a c)

local notation "ids" => fun (p : Raw) a c z ↦ OpenArmWholePeriodStitch.warmTerminalEndpointExclusionIds
  (S p a c) (tag p a c) r reg clearance cap visitors (fill p) (cross p a c z)
local notation "center" => fun (p : Raw) a c z ↦ OpenArmWholePeriodStitch.warmTerminalEndpointExclusionCenter
  (S p a c) (tag p a c) r reg clearance cap visitors (fill p) (cross p a c z)

set_option maxHeartbeats 1300000 in
/-- The same volume-independent cap holds a.e. on the common remainder,
uniformly over both free assignments and all contributing endpoints. -/
theorem ae_card_warmTerminalNearbyEndpointExclusions_le_of_priors (α q : ℝ) {R : ℝ} (hr : 0 < r) (hR : R ≤ r)
    (hFit : ∀ (p : Raw) (a : p.Left) (c : p.Right), ∀ᵐ z ∂νcross p a c, fit p a c z) :
    ∀ᵐ z : Rem ∂κ α, ∀ (a : (rep z.1).Left) (c : (rep z.1).Right) (d : Fin 2) (ξ : Torus b.side),
      ((S (rep z.1) a c).openRootPositiveBranchWeight (tag (rep z.1) a c) v ξ ξ r reg clearance cap visitors
        (fill (rep z.1)) q (tag (rep z.1) a c).selection (cross (rep z.1) a c z.2)).toReal ≠ 0 →
      ((ids (rep z.1) a c z.2).filter fun j ↦ torusDistance b.side
        (crossedRootAnchor b T k (rep z.1) a c d z.2) (center (rep z.1) a c z.2 j) ≤ 7 * R).card ≤
        4 * visitors + cap := by
  filter_upwards [ae_warmTerminalCrossedPiecePinsFit_of_priors b T k v r reg clearance cap visitors α hFit]
    with z hz a c d ξ hPos
  let p := rep z.1
  exact (S p a c).card_warmTerminalNearbyEndpointExclusions_le (tag p a c) r reg clearance cap visitors
    (fill p) v (cross p a c z.2) ξ d q hPos (hz a c) hr hR

set_option maxHeartbeats 1500000 in
/-- The actual permitted part of each contributing warm terminal
assignment satisfies the common cube-volume budget on the measured
remainder, uniformly in the two crossed assignments. -/
theorem ae_warmTerminalPermittedCube_of_priors (α q : ℝ)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (site : Fin 3 → Fin m) (sub : Fin 3 → Fin n)
    {w : ℝ} (hw₀ : 0 ≤ w) (hw : w < 1 / 2) (hs : 0 ≤ clearance)
    (hWidth : r = torusMeshWidth b.side m)
    (hsR : clearance ≤ torusMeshWidth b.side m)
    (hFit : ∀ (p : Raw) (a : p.Left) (c : p.Right), ∀ᵐ z ∂νcross p a c, fit p a c z) :
    let U := torusTerminalCube b.side site w sub
    let home := torusMeshCell b.side site
    let δ := ((4 * visitors + cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3) /
      torusTerminalCubeWidth b.side m n w ^ 3
    ∀ᵐ z : Rem ∂κ α, ∀ (a : (rep z.1).Left) (c : (rep z.1).Right) (ξ : Torus b.side),
      let p := rep z.1
      let z' := cross p a c z.2
      let G := deletionRetainedFixedAllowed b.side (ids p a c z.2) (center p a c z.2) clearance ∩ U
      z.2 ∈ wholePeriodCanonicalRetainedRootSet b T k r p a c home →
      ((S p a c).openRootPositiveBranchWeight (tag p a c) v ξ ξ r reg clearance cap visitors
        (fill p) q (tag p a c).selection z').toReal ≠ 0 →
      MeasurableSet G ∧
        G ⊆ deletionRetainedFixedAllowed b.side (Finset.univ.erase (root (tag p a c)))
          ((S p a c).openRootDeletionCenter (tag p a c) z') clearance ∩ U ∧
        (∀ x ∈ G, ∀ d, x ∈ (S p a c).warmTerminalFrozenEndpointAllowed (tag p a c)
          r reg clearance cap visitors (fill p) z' d) ∧
        1 - δ ≤ (terminalEndpointMeasure volume U G).toReal := by
  intro U home δ
  have hR : 0 < torusMeshWidth b.side m := div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hr : 0 < r := hWidth.symm ▸ hR
  have hU : MeasurableSet U := measurableSet_torusTerminalCube b.side site w sub
  have hVol : (volume : Measure (Torus b.side)).real U = torusTerminalCubeWidth b.side m n w ^ 3 :=
    volumeReal_torusTerminalCube b.side hm hn site sub hw₀ hw
  have hU₀ : (volume : Measure (Torus b.side)) U ≠ 0 := by
    change volume (torusTerminalCube b.side site w sub) ≠ 0
    rw [volume_torusTerminalCube b.side hm hn site sub hw₀ hw.le]
    exact (ENNReal.ofReal_pos.mpr (pow_pos (torusTerminalCubeWidth_pos b.side hm hn hw) _)).ne'
  filter_upwards [ae_card_warmTerminalNearbyEndpointExclusions_le_of_priors b T k v r reg clearance
    cap visitors α q hr hWidth.ge hFit] with z hz a c ξ
  intro p z' G hRet hPos
  have hKeep : crossedRootAnchor b T k p a c 0 z.2 ∈ home ∧
      torusDistance b.side (crossedRootAnchor b T k p a c 0 z.2)
        (crossedRootAnchor b T k p a c 1 z.2) ≤ r := hRet
  have hNear := terminalCube_retainedAnchors_distance_le b.side hm hn site sub hw₀ hw.le
    (fun d ↦ crossedRootAnchor b T k p a c d z.2) hKeep.1 (hKeep.2.trans hWidth.le)
  have hEstimate := (S p a c).warmTerminalEndpointPermitted_of_local_count (tag p a c) r reg clearance cap visitors
    (fill p) z' hU hU₀ (crossedRootAnchor b T k p a c 0 z.2) hs hsR
    (fun x hx ↦ (hNear 0 x hx).trans (by linarith only [hR])) (hz a c 0 ξ hPos)
  simpa only [hVol, δ] using hEstimate

end
end BoseEinstein
