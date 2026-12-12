import BoseEinstein.WarmTransportEndpointFlatnessFactor
import BoseEinstein.CanonicalWholePeriodTerminalRectangle

/-! The retained whole-period profile is controlled by one cube factor across all assignments. -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open scoped ENNReal Classical BigOperators

open private crossedRootAnchor from BoseEinstein.OpenArmWholePeriodCanonicalTerminalProfile

noncomputable section

variable (b : Box) (T : Temperature) (k : ℕ)

local notation "Raw" => WholePeriodCanonicalRawBranch b T k
local notation "Rem" => WholePeriodCanonicalRemainder b T k
local notation "rep" => wholePeriodCanonicalRecordRepresentative b T k

variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "s" => fun p : Raw ↦ WholePeriodCanonicalRawBranch.stitch p
local notation "t" => fun p : Raw ↦ WholePeriodCanonicalRawBranch.tag p
local notation "root" => fun p : Raw ↦ OpenArmWholePeriodStitch.FreeRootTag.root (t p)
local notation "frozen" => fun p : Raw ↦ OpenArmWholePeriodStitch.FreeRootTag.frozen (t p)
local notation "recorded" => WholePeriodCanonicalRawBranch.recorded
local notation "hFree" => fun p : Raw ↦ OpenArmWholePeriodStitch.active_of_not_mem_recordedNames (s p) (t p)
local notation "hFrozen" => fun p : Raw ↦ OpenArmWholePeriodStitch.mem_recordedNames_of_frozen (s p) (t p)
local notation "hSelected" => fun p : Raw ↦ OpenArmWholePeriodStitch.mem_recordedNames_of_selected (s p) (t p)
local notation "fill" => fun p : Raw ↦ OpenArmWholePeriodStitch.canonicalFreezeFill (s p) (root p)
local notation "Z" => fun p : Raw ↦ OpenArmWholePeriodStitch.OpenRootFreezeRecord (s p) (root p) (frozen p)
local notation "branch" => fun (p : Raw) a c ↦ OpenArmWholePeriodStitch.canonicalFibreOpenPositiveWeight
  (s p) (recorded p) (t p) (hFree p) (hFrozen p) (hSelected p) a c v r reg clearance cap visitors (fill p)

/-- The real profile sums the actual retained branch densities. -/
def warmTerminalRealProfile (q : ℝ) (home : Set (Torus b.side)) (z : Rem) (x : Torus b.side) : ℝ :=
  let p := rep z.1
  ∑ a : p.Left, ∑ c : p.Right,
    ((wholePeriodCanonicalRetainedRootSet b T k r p a c home).indicator
      (branch p a c q x x) z.2).toReal

local notation "realProfile" => warmTerminalRealProfile b T k v r reg clearance cap visitors

theorem warmTerminalRealProfile_nonneg (q : ℝ) (home : Set (Torus b.side)) (z : Rem) (x : Torus b.side) :
    0 ≤ realProfile q home z x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

theorem ofReal_warmTerminalRealProfile_le (q : ℝ) (home : Set (Torus b.side)) (z : Rem) (x : Torus b.side) :
    ENNReal.ofReal (realProfile q home z x) ≤
      wholePeriodCanonicalTerminalProfile b T k v r reg clearance cap visitors q home x z := by
  unfold warmTerminalRealProfile wholePeriodCanonicalTerminalProfile
  simp only [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)]
  exact Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ ENNReal.ofReal_toReal_le

/-- Finiteness of the retained diagonal allows the real profile to be read
directly from the canonical extended-valued profile. -/
theorem warmTerminalRealProfile_eq_toReal (q : ℝ) (home : Set (Torus b.side)) (z : Rem) (x : Torus b.side)
    (hFinite : wholePeriodCanonicalTerminalProfile b T k v r reg clearance cap visitors q home x z ≠ ∞) :
    realProfile q home z x =
      (wholePeriodCanonicalTerminalProfile b T k v r reg clearance cap visitors q home x z).toReal := by
  let p := rep z.1
  let W (a : p.Left) (c : p.Right) :=
    (wholePeriodCanonicalRetainedRootSet b T k r p a c home).indicator (branch p a c q x x) z.2
  change (∑ a, ∑ c, (W a c).toReal) = (∑ a, ∑ c, W a c).toReal
  have hF : (∑ a, ∑ c, W a c) ≠ ∞ := hFinite
  have hA := ENNReal.sum_ne_top.mp hF
  rw [ENNReal.toReal_sum hA]
  exact Finset.sum_congr rfl fun a ha ↦ (ENNReal.toReal_sum (ENNReal.sum_ne_top.mp (hA a ha))).symm

variable {b T k}

/-- Transfer the common record to the actual crossed assignment. -/
abbrev warmTerminalCrossedRecord (p : Raw) (a : p.Left) (c : p.Right) (z : Z p) :=
  ((s p).canonicalFibreRootRemovedFreezeRecordEquiv p.recorded a c (hFree p) (t p).root (t p).frozen) z

local notation "cross" => warmTerminalCrossedRecord
local notation "S" => WholePeriodCanonicalRawBranch.crossedStitch
local notation "tag" => WholePeriodCanonicalRawBranch.crossedTag
local notation "K" => fun (p : Raw) a c (z : Z p) ↦ OpenArmWholePeriodStitch.warmTransportRootArmKernel
  (S p a c) (tag p a c) v r reg clearance cap visitors (fill p) (cross p a c z)
local notation "center" => fun (p : Raw) a c (z : Z p) ↦ OpenArmWholePeriodStitch.openRootDeletionCenter
  (S p a c) (tag p a c) (cross p a c z)
local notation "fixed" => fun (p : Raw) a c ↦ Finset.univ.erase (OpenArmWholePeriodStitch.FreeRootTag.root (tag p a c))
local notation "anchor" => crossedRootAnchor b T k
local notation "allowed" => fun p a c z ↦ deletionRetainedFixedAllowed b.side
  (fixed p a c) (center p a c z) clearance
local notation "term" => fun p a c z ↦ deletionTerminalPairedSummand b.side (allowed p a c z) (K p a c z)

set_option maxHeartbeats 1500000 in
/-- A terminal profile bound for each contributing assignment gives the same
bound for the actual retained assignment sum. -/
theorem warmTerminalRealProfile_le_mean_of_summands
    (q : ℝ) (home U : Set (Torus b.side)) (z : Rem) (μ : Measure (Torus b.side))
    (hAE : ∀ᵐ x ∂μ, x ∈ U) {D : ℝ} :
    let p := rep z.1
    let active := fun a c ↦ z.2 ∈ wholePeriodCanonicalRetainedRootSet b T k r p a c home ∧
      ∃ x ∈ U, (branch p a c q x x z.2).toReal ≠ 0
    (∀ a c, active a c → Integrable (term p a c z.2) μ ∧
      (∀ x ∈ U, term p a c z.2 x ≤ D * ∫ y, term p a c z.2 y ∂μ)) →
    Integrable (realProfile q home z) μ ∧
      ∀ x ∈ U, realProfile q home z x ≤ D * ∫ y, realProfile q home z y ∂μ := by
  intro p active hPair
  let A := (Finset.univ : Finset (p.Left × p.Right)).filter fun a ↦ active a.1 a.2
  let coeff (a : p.Left × p.Right) := ((p.crossedStitch a.1 a.2).openRootCommonPositiveWeight
    (p.crossedTag a.1 a.2) v r reg clearance cap visitors (fill p) q (cross p a.1 a.2 z.2)).toReal
  let f (a : p.Left × p.Right) := term p a.1 a.2 z.2
  have hEq (x : Torus b.side) (hx : x ∈ U) : realProfile q home z x = ∑ a ∈ A, coeff a * f a x := by
    let W (a : p.Left × p.Right) : ℝ :=
      ((wholePeriodCanonicalRetainedRootSet b T k r p a.1 a.2 home).indicator (branch p a.1 a.2 q x x) z.2).toReal
    change (∑ a, ∑ c, W (a, c)) = ∑ a ∈ (Finset.univ.filter fun a ↦ active a.1 a.2), coeff a * f a x
    rw [← Fintype.sum_prod_type W, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : active a.1 a.2
    · rw [show W a = (branch p a.1 a.2 q x x z.2).toReal from congrArg ENNReal.toReal (indicator_of_mem ha.1 _),
        ite_eq_left ha]
      exact (p.crossedStitch a.1 a.2).openRootPositiveBranchWeight_toReal_eq_warmTerminalPair
        (p.crossedTag a.1 a.2) v r reg clearance cap visitors (fill p) q (cross p a.1 a.2 z.2) x
    · rw [ite_eq_right ha]
      by_cases hRet : z.2 ∈ wholePeriodCanonicalRetainedRootSet b T k r p a.1 a.2 home
      · rw [show W a = (branch p a.1 a.2 q x x z.2).toReal from congrArg ENNReal.toReal (indicator_of_mem hRet _)]
        by_contra hNZ
        exact ha ⟨hRet, x, hx, hNZ⟩
      · exact (congrArg ENNReal.toReal (indicator_of_notMem hRet _)).trans ENNReal.toReal_zero
  have hPair' (a : p.Left × p.Right) (ha : a ∈ A) := hPair a.1 a.2 (Finset.mem_filter.mp ha).2
  have hProfile := terminalEndpointSum_le_mean A coeff f (fun _ _ ↦ ENNReal.toReal_nonneg)
    (fun a ha ↦ (hPair' a ha).1) (fun a ha ↦ (hPair' a ha).2)
  have hSame : realProfile q home z =ᵐ[μ] fun x ↦ ∑ a ∈ A, coeff a * f a x := hAE.mono hEq
  exact ⟨hProfile.1.congr hSame.symm, fun x hx ↦ by
    rw [hEq x hx, integral_congr_ae hSame]
    exact hProfile.2 x hx⟩

set_option maxHeartbeats 1500000 in
/-- The warm whole-period profile has the terminal rectangle's bound as
soon as the retained branches have direct lower bounds and local exclusion counts. -/
theorem warmTerminalRealProfile_le_mean
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (site : Fin 3 → Fin m) (sub : Fin 3 → Fin n)
    {w : ℝ} (hw₀ : 0 ≤ w) (hw : w < 1 / 2) (hs : 0 ≤ clearance) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {d : ℕ} (fraction : Fin 2 → ℝ) (hFraction : ∀ i, 0 < fraction i) (q : ℝ) (z : Rem) :
    let p := rep z.1
    let R := torusMeshWidth b.side m
    let U := torusTerminalCube b.side site w sub
    let home := torusMeshCell b.side site
    let μ := terminalEndpointMeasure volume U
    let δ := (d : ℝ) * (4 * Real.pi * clearance ^ 3) / (volume : Measure (Torus b.side)).real U
    let D := deletionTerminalPairFactor t₀ (fun _ ↦ deletionTerminalWindingRemainder b.side (s p).armDuration.val)
      fraction δ
    let active := fun a c ↦ z.2 ∈ wholePeriodCanonicalRetainedRootSet b T k r p a c home ∧
      ∃ x ∈ U, (branch p a c q x x z.2).toReal ≠ 0
    clearance ≤ R → r ≤ R → t₀ * R ^ 2 ≤ (s p).armDuration.val → 4 * R ≤ b.side.val / 4 →
    2 * torusTerminalCubeWidth b.side m n w ≤ t₀ ^ 2 * R → δ < 1 →
    (∀ a c, active a c → ((fixed p a c).filter fun j ↦
      torusDistance b.side (anchor p a c 0 z.2) (center p a c z.2 j) ≤ 7 * R).card ≤ d) →
    (∀ a c i x, active a c → x ∈ U → x ∈ allowed p a c z.2 →
      ENNReal.ofReal (fraction i) * deletionArmDirectGaussian (s p).armDuration.val
        (torusLocalPosition b.side (anchor p a c i z.2) x) ≤ K p a c z.2 i x) →
    Integrable (realProfile q home z) μ ∧
      ∀ x ∈ U, realProfile q home z x ≤ D * ∫ y, realProfile q home z y ∂μ := by
  intro p R U home μ δ D active hsr hr hTime hSide hWidth hδ hCount hLower
  have hU : MeasurableSet U := measurableSet_torusTerminalCube b.side site w sub
  have hAE : ∀ᵐ x ∂μ, x ∈ U := by
    change μ Uᶜ = 0
    simp [μ, terminalEndpointMeasure, Measure.restrict_apply hU.compl]
  apply warmTerminalRealProfile_le_mean_of_summands v r reg clearance cap visitors q home U z μ hAE
  intro a c ha
  have hKeep : anchor p a c 0 z.2 ∈ home ∧
      torusDistance b.side (anchor p a c 0 z.2) (anchor p a c 1 z.2) ≤ r := ha.1
  have hNear := terminalCube_retainedAnchors_distance_le b.side hm hn site sub hw₀ hw.le
    (fun i ↦ anchor p a c i z.2) hKeep.1 (hKeep.2.trans hr)
  have h := deletionTerminalPairedSummand_le_mean b.side hm hn site sub hw₀ hw
    (fun _ ↦ (s p).armDuration.val) (fun i ↦ anchor p a c i z.2) (K p a c z.2)
    (fun i ↦ (p.crossedStitch a c).measurable_warmTerminalRootArmKernel_at
      (p.crossedTag a c) v r reg clearance cap visitors (fill p) (cross p a c z.2) i)
    (fixed p a c) (center p a c z.2) hs ht₀ fraction hFraction
    hsr (fun _ ↦ hTime) hSide hWidth hδ (hCount a c ha) hNear
    (fun i x _ ↦ (p.crossedStitch a c).warmTransportRootArmKernel_le_free
      (p.crossedTag a c) v r reg clearance cap visitors (fill p) (cross p a c z.2) i x)
    (fun i x hx hAllowed ↦ hLower a c i x ha hx hAllowed)
  exact ⟨h.1, h.2.1⟩

end
end BoseEinstein
