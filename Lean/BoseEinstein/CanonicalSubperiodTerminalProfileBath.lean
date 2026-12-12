import BoseEinstein.CanonicalSubperiodTerminalProfile
import BoseEinstein.DeletionTransportSubperiodLocalBathWeight

/-! # The local bath supplies the terminal direct-Gaussian comparison -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open scoped ENNReal

open private splitVariableReference splitVariableArmWeight measurable_splitVariableArmWeight
  splitWeightedArmMass_eq_tested splitVariableReference_apply from BoseEinstein.OpenArmSplitSubperiodEndpointModel
open private weightedArmMass from BoseEinstein.OpenArmCanonicalSubperiodAcceptedArm

noncomputable section

/-- The admissible direct lift and its actual bath weight contribute to the
full endpoint density with their original Gaussian normalization. -/
private theorem terminalLiftKernel_le_taggedPinned {B I J : Type*} [MeasurableSpace B] [Fintype I] [Fintype J]
    (tag : B) (L : SideLength) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (pin : LabelledEndpoints ⟨1, L⟩) {w : OpenArmPhysicalArm B → ℝ≥0∞} (hw : Measurable w)
    (G : DeletionArmBathGeometry I J) (phaseLaw : I → Measure (Time × Time)) (T period radius regularity : ℝ) :
    let a := localTorusPositionLift L (pin.1 0)
    let x := pin.2 0
    let y := deletionTerminalArmEnd L a x
    let good := deletionArmGood t period a y radius regularity (confinementRange v)
    (∀ β ∈ good, (G.mesh T regularity).torusWeight L v phaseLaw (fun ω s ↦ leg t a y ω s) G.lift good β ≤
      w (tag, a, y, β)) →
    deletionTerminalArmLiftKernel G L v phaseLaw t T period radius regularity a x ≤
      freeTorusHeatKernel L t (pin.1 0) x * ∫⁻ s, w s ∂openArmTaggedLiftedPinnedKernel tag L ht pin := by
  intro a x y good hTest
  have hy : localTorusPositionProject L y = pin.2 0 := deletionTerminalArmEnd_projects L a x
  have hDirect := openArmTaggedLiftedPinnedKernel_directContribution_le tag L ht pin y hy hw
  refine le_trans ?_ hDirect
  change deletionArmDirectGaussian t (fun j ↦ y j - a j) *
      (∫⁻ β, (G.mesh T regularity).torusWeight L v phaseLaw (fun ω s ↦ leg t a y ω s) G.lift good β ∂Bridge.law) ≤ _
  apply mul_le_mul' le_rfl (lintegral_mono _)
  intro β
  by_cases hβ : β ∈ good
  · exact hTest β hβ
  · have hz : (G.mesh T regularity).torusWeight L v phaseLaw (fun ω s ↦ leg t a y ω s) G.lift good β = 0 := by
      cases v with
      | bounded w => simp only [OpenArmBathMesh.torusWeight, openArmBathSoftWeight, indicator_of_notMem hβ]
      | hardSphere c =>
        change (good \ (G.mesh T regularity).torusContacts L (fun ω s ↦ leg t a y ω s) G.lift c.val).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) β = 0
        exact indicator_of_notMem (fun hh ↦ hβ hh.1) _
    rw [hz]
    exact bot_le

variable {b : Box} (v : Interaction) {r : ℝ} (hr : 0 < r)
variable (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
variable (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
variable (fill : SubperiodSplitArm b)
variable (tag : SubperiodRemainderTag b) (p : SubperiodRemainderFibre b tag) (a : SubperiodTerminalAssignment tag)

local notation "F" => SubperiodRemainderTag.frozen tag
local notation "root" => Sigma.fst tag
local notation "Z" => SubperiodSplitFrozenArray b root F
local notation "z" => subperiodTerminalSplitRecord tag p
local notation "anchor" => subperiodTerminalPairAnchor tag p a

set_option maxHeartbeats 1500000 in
/-- A local visitor certificate gives the direct Gaussian lower bound
for the actual tested arm. The retained fraction is the bath/noise budget;
the separate winding factor enters only the upper comparison. -/
theorem subperiodTerminalPairKernel_directLower_of_localCertificate
    (i : Fin 2) (x : Torus b.side) {J : Type*} [Fintype J]
    {T period C gap frozenBound : ℝ} {allowed : Set (Torus b.side)} {qualityLoss : ℝ≥0∞} {fraction : ℝ} :
    let j := subperiodSplitRootArm tag.root_not_mem_frozen i
    let pin := subperiodSplitArmPins b root a.1.val a.2.val x x j.val z.1
    let D := subperiodSplitFreezeData b root x x r radius regularity clearance anchorCap visitorCap
    ∀ (G : DeletionArmBathGeometry (subperiodLocalFrozenBath F D.duration z.2 j (pin.1 0) D.r) J),
      SubperiodLocalArmBathCertificate D v a.1.val a.2.val F baseline fill z j pin G
        T period C gap frozenBound allowed qualityLoss →
      x ∈ allowed → torusDistance b.side (anchor i) x ≤ 4 * radius → confinementRange v ≤ radius →
      ENNReal.ofReal fraction ≤ 1 - (qualityLoss + DeletionArmBathGeometry.bathLoss T C regularity) →
      ENNReal.ofReal fraction * deletionArmDirectGaussian r (torusLocalPosition b.side (anchor i) x) ≤
        subperiodTerminalPairKernel v hr radius regularity clearance anchorCap visitorCap baseline fill tag p a i x := by
  intro j pin D G hCert hx hDist hRange hBudget
  have hHalf : subperiodHalfAt (x, x) i = x := by fin_cases i <;> rfl
  have hStart : pin.1 0 = anchor i := by
    unfold pin
    rw [subperiodSplitArmPins_eq_observed]
    rfl
  have hEnd : pin.2 0 = x := by
    unfold pin
    rw [subperiodSplitArmPins_eq_observed]
    change subperiodSplitMarkPosition b root x x z.1 root i = x
    rw [subperiodSplitMarkPosition_root, hHalf]
  let A := localTorusPositionLift b.side (pin.1 0)
  have hA : deletionTerminalArmAnchor b.side A = anchor i :=
    (localTorusPositionProject_lift b.side _).trans hStart
  have hDist' : torusDistance b.side (pin.1 0) (pin.2 0) ≤ 4 * D.r := by rwa [hStart, hEnd]
  have hDistA : torusDistance b.side (deletionTerminalArmAnchor b.side A) (pin.2 0) ≤ 4 * D.r := by
    rwa [hA, hEnd]
  have hx' : pin.2 0 ∈ allowed := hEnd.symm ▸ hx
  have hLo := (hCert.control.liftKernel_bounds hx' hDistA hBudget).1
  let read := splitVariableArmWeight b root v (r := r) a.1.val a.2.val Finset.univ F radius regularity clearance
    anchorCap visitorCap baseline fill j
  let w (u : SubperiodSplitArm b) := read (((x, x), z), u)
  have hw : Measurable w :=
    (measurable_splitVariableArmWeight b root v (r := r) a.1.val a.2.val Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill j).comp measurable_prodMk_left
  let k := subperiodCanonicalAnchorTag a.1.val a.2.val j.val
  have hInto := terminalLiftKernel_le_taggedPinned k b.side v hr pin hw G
    (fun _ ↦ subperiodDiagonalPhase D.duration) T period radius regularity
  have hTest := hCert.lift_test_and_factor hDist' hRange
  have hCompare := hInto (fun β hβ ↦ by
    have hβ' := hTest β hβ
    let s : SubperiodSplitArm b := (k, A, deletionTerminalArmEnd b.side A (pin.2 0), β)
    let M := (D.dynamicGeometry baseline).allowedArms Finset.univ F D.markPosition fill z j
    change _ ≤ M.indicator (fun u ↦ subperiodSplitArmWeight b root v (r := r) a.1.val a.2.val F j (z, u)) s
    rw [indicator_of_mem (show s ∈ M from hβ'.1), subperiodSplitArmWeight_eq_canonical]
    exact hβ'.2.le)
  let ref := splitVariableReference b root hr a.1.val a.2.val F j
  have hRef : ref ((x, x), z) = openArmTaggedLiftedPinnedKernel k b.side hr pin := by
    unfold ref
    rw [splitVariableReference_apply, subperiodSplitLiftedKernel, Kernel.comap_apply]
  have hMass : (∫⁻ u, w u ∂openArmTaggedLiftedPinnedKernel k b.side hr pin) =
      subperiodSplitTestedArmMeasure b root v a.1.val a.2.val F hr x x radius regularity clearance anchorCap
        visitorCap baseline Finset.univ fill z j univ := by
    rw [← hRef]
    exact splitWeightedArmMass_eq_tested b root v hr a.1.val a.2.val Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill j x x z
  have hExact : freeTorusHeatKernel b.side r (pin.1 0) (pin.2 0) *
      (∫⁻ u, w u ∂openArmTaggedLiftedPinnedKernel k b.side hr pin) =
        subperiodTerminalPairKernel v hr radius regularity clearance anchorCap visitorCap baseline fill tag p a i x := by
    rw [hStart, hEnd, hMass]
    unfold subperiodTerminalPairKernel subperiodSplitObservedArmFactor
    change _ = subperiodSplitArmFreeHeat b root (r := r) a.1.val a.2.val z.1 j.val
      (subperiodSplitMarkPosition b root x x z.1 root i) * _
    rw [subperiodSplitMarkPosition_root, hHalf]
    rfl
  have hAnchor : deletionTerminalArmAnchor b.side (localTorusPositionLift b.side (pin.1 0)) = anchor i := hA
  have hTime : D.duration = r := rfl
  simpa only [hAnchor, hTime, hEnd] using hLo.trans (hCompare.trans_eq hExact)

/-- The remaining local chart hypotheses for one arm at one permitted
endpoint, with a common lower fraction for all such certificates. -/
def SubperiodTerminalLocalCertificate (J : Type*) [Fintype J] (i : Fin 2) (x : Torus b.side)
    (allowed : Set (Torus b.side)) (fraction : ℝ) : Prop :=
  let j := subperiodSplitRootArm tag.root_not_mem_frozen i
  let pin := subperiodSplitArmPins b root a.1.val a.2.val x x j.val z.1
  let D := subperiodSplitFreezeData b root x x r radius regularity clearance anchorCap visitorCap
  ∃ (T period C gap frozenBound : ℝ) (qualityLoss : ℝ≥0∞)
    (G : DeletionArmBathGeometry (subperiodLocalFrozenBath F D.duration z.2 j (pin.1 0) D.r) J),
    SubperiodLocalArmBathCertificate D v a.1.val a.2.val F baseline fill z j pin G
      T period C gap frozenBound allowed qualityLoss ∧
    ENNReal.ofReal fraction ≤ 1 - (qualityLoss + DeletionArmBathGeometry.bathLoss T C regularity)

omit tag p a in
/-- The grouped terminal profile and reverse Jensen estimate, with the
direct-Gaussian hypotheses supplied by the local frozen bath certificates. -/
theorem canonicalSubperiodTerminalRetainedDensity_le_mean_of_localCertificates (l : ℝ)
    (keep : SubperiodTerminalRetention b) (q : ℝ) (ω : SubperiodRemainder b)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (site : Fin 3 → Fin m) (sub : Fin 3 → Fin n)
    {w : ℝ} (hw₀ : 0 ≤ w) (hw : w < 1 / 2) (hs : 0 ≤ clearance) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {d : ℕ} (fraction : Fin 2 → ℝ) (hFraction : ∀ i, 0 < fraction i)
    (J : Type*) [Fintype J] (hRange : confinementRange v ≤ radius) :
    let R := torusMeshWidth b.side m
    let U := torusTerminalCube b.side site w sub
    let μ := terminalEndpointMeasure volume U
    let δ := (d : ℝ) * (4 * Real.pi * clearance ^ 3) / (volume : Measure (Torus b.side)).real U
    let D := deletionTerminalPairFactor t₀ (fun _ ↦ deletionTerminalWindingRemainder b.side r) fraction δ
    let allowed := deletionRetainedFixedAllowed b.side Finset.univ (subperiodTerminalBathCenter ω.1 ω.2) clearance
    let g := canonicalSubperiodTerminalRetainedDensity v l hr radius regularity clearance anchorCap visitorCap
      baseline fill keep q ω
    clearance ≤ R → R ≤ radius → t₀ * R ^ 2 ≤ r → 4 * R ≤ b.side.val / 4 →
    2 * torusTerminalCubeWidth b.side m n w ≤ t₀ ^ 2 * R → δ < 1 →
    (∀ a ∈ keep ω.1 ω.2, subperiodTerminalAssignmentAtSite ω.1 site ω.2 a) →
    (∀ a ∈ keep ω.1 ω.2, (Finset.univ.filter fun j ↦ torusDistance b.side
      (subperiodTerminalPairAnchor ω.1 ω.2 a 0) (subperiodTerminalBathCenter ω.1 ω.2 j) ≤ 7 * R).card ≤ d) →
    (∀ a ∈ keep ω.1 ω.2, ∀ i x, x ∈ U → x ∈ allowed →
      SubperiodTerminalLocalCertificate v (r := r) radius regularity clearance anchorCap visitorCap baseline fill
        ω.1 ω.2 a J i x (U ∩ allowed) (fraction i)) →
    Integrable g μ ∧ (∀ x ∈ U, g x ≤ D * ∫ y, g y ∂μ) ∧
      Real.sqrt ((∫ x, g x ∂μ) / D) ≤ ∫ x, Real.sqrt (g x) ∂μ := by
  intro R U μ δ D allowed g hsr hRadius hTime hRoom hWidth hδ hKeep hCount hCertificate
  apply canonicalSubperiodTerminalRetainedDensity_le_mean v l hr radius regularity clearance anchorCap visitorCap
    baseline fill keep q ω hm hn site sub hw₀ hw hs ht₀ fraction hFraction hsr hTime hRoom hWidth hδ hKeep hCount
  intro a ha i x hx hxAllowed
  have hNear := terminalCube_retainedAnchors_distance_le b.side hm hn site sub hw₀ hw.le
    (subperiodTerminalPairAnchor ω.1 ω.2 a) (hKeep a ha).1 (hKeep a ha).2 i x hx
  obtain ⟨T, period, C, gap, frozenBound, qualityLoss, G, hG, hBudget⟩ := hCertificate a ha i x hx hxAllowed
  exact subperiodTerminalPairKernel_directLower_of_localCertificate v hr radius regularity clearance anchorCap visitorCap
    baseline fill ω.1 ω.2 a i x G hG ⟨hx, hxAllowed⟩ (hNear.trans (mul_le_mul_of_nonneg_left hRadius (by norm_num)))
    hRange hBudget

end
end BoseEinstein
