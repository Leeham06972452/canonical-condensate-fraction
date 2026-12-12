import BoseEinstein.WarmTransportRoundedCrossedTerminalComparison
import BoseEinstein.WarmTransportCrossedHeldCommonMiddle

/-! The rounded middle comparison follows from the fitted held mesh certificate. -/
namespace BoseEinstein

open Filter GoodSiteRouting MarkedSegment MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 220000

variable {b : Box} {v : Interaction} {T : Temperature} {β : ℝ} {base n : ℕ}
  {K nominal t₀ η limit unmarked error σ upper lower βMin : ℝ}
  {coarseMultiplier : ℝ}
  {mesh : RoundedCondensateMesh (base : ℝ) (coarseMultiplier * K) nominal b.side.val}
  {hb : 4 ≤ base} {hη : η ∈ Ioc (0 : ℝ) (1 / 8)}

local notation "X" => Torus b.side
local notation "meshWidth" => torusMeshWidth b.side mesh.siteCount
local notation "timeBlocks" => ⌊t₀ * meshWidth ^ (2 : ℕ) / β⌋₊
local notation "regularization" => v.scatteringLength
local notation "clearance" => regularization ^ (1 / 16 : ℝ)
local notation "cap" => ⌊meshWidth ^ 10⌋₊
local notation "markRate" => roundedWarmCandidateMarkRate η timeBlocks
local notation "selectionProbability" => roundedWarmSelectionProbability base nominal limit
local notation "quota" => warmRoundedMarkQuota unmarked markRate meshWidth
local notation "w" => t₀ ^ (1 / 4 : ℝ)
local notation "γ" => (t₀ ^ 2 / 4) ^ 3
local notation "closed" => warmTransportClosedEnvironmentMeasure b T timeBlocks v meshWidth regularization clearance cap cap markRate selectionProbability
local notation "target" => idealFraction 1 T
local notation "unaryEnvelope" => max upper 2 / meshWidth ^ 3
local notation "B" => 4 * Real.pi * clearance ^ 3
local notation "ε" => unaryEnvelope * (((2 * cap : ℕ) : ℝ) * B)
local notation "εChange" => unaryEnvelope * (cap : ℝ) * B
local notation "changeCost" => (1 - εChange)⁻¹ - (1 - εChange)
local notation "low" => lower / meshWidth ^ 3
local notation "Y" => WholePeriodCanonicalRemainder b T timeBlocks
local notation "Index" => WarmTransportCrossedHeldSourceIndex b T timeBlocks
local notation "Fibre" => WarmTransportCrossedHeldSourceFibre (b := b) (T := T) (k := timeBlocks)
local notation "ν" => warmTransportCrossedHeldSourceFibreMeasure (b := b) (T := T) (k := timeBlocks)
  v meshWidth regularization clearance cap cap selectionProbability (univ : Set X)
local notation "μ" => warmTransportCrossedHeldSourceMeasure (b := b) (T := T) (k := timeBlocks)
  v meshWidth regularization clearance cap cap markRate selectionProbability (univ : Set X)
local notation "Inp" => RoundedWarmCrossedTerminalMeshInputs b v T β hb mesh n t₀ η limit unmarked
  error σ upper lower βMin hη

variable {site : Bool → Child mesh.siteCount} {sub : Bool → Child n}
  {level : ℕ} {x y : ℕ → Child base} {region : Child (base ^ (level + 1)) → Set (Torus b.side)}

local notation "addrTy" => RoundedWarmCrossedTerminalAddressData
  (t₀ := t₀) (η := η) (limit := limit) (unmarked := unmarked) (β := β) (v := v) (T := T)
  (tolerance := σ) hb site sub level x y region
local notation "first" => fun s : Bool ↦ if s then ancestor y (level + 1) else ancestor x (level + 1)
local notation "terminalHome" => fun s : Bool ↦ torusMeshCell b.side (first s)
local notation "terminalRegion" => fun s : Bool ↦ region (first s)
local notation "markingVolume" => fun s : Bool ↦ markRate * (volume : Measure X).real (terminalRegion s)
local notation "c" => fun (s : Bool) (z : Index) (a : Fibre z) ↦ warmTransportCrossedHeldSourceUnaryIntensity
  (b := b) (T := T) (k := timeBlocks) v meshWidth regularization clearance cap cap markRate (terminalHome s) (terminalRegion s) ⟨z, a⟩
local notation "R[" addr "]" => warmTransportCrossedHeldSourceLabelledRoute (b := b) (T := T) (k := timeBlocks)
  (depth := level + 1) hb x y quota v meshWidth regularization clearance cap cap markRate region (addr).mark_pos.le
local notation "A" => warmTransportCrossedHeldSourceLabelledAcceptance
  (b := b) (T := T) (k := timeBlocks) (depth := level + 1) x y
local notation "L[" addr "," fallback "]" => warmTransportCrossedHeldSourceLabelledReadout
  (b := b) (T := T) (k := timeBlocks) (depth := level + 1) x y v meshWidth regularization clearance cap cap
  (q := selectionProbability) (addr).select_pos (addr).select_le_one (sites := (univ : Set X)) MeasurableSet.univ low fallback

/-- The actual weighted middle route comparison on the rounded physical
mesh uses its measured upper envelope and fitted lower coefficient. -/
theorem roundedWarmCrossedTerminalMiddleAt_of_meshInputs (h : Inp) (addr : addrTy) :
    RoundedWarmCrossedTerminalMiddleAt h addr := by
  intro fallback hFallback routeDraw readout hR hL hν G hG z
  obtain ⟨_, _, _, _, _, hs, hsRoom, _, _, hCountSmall, _, _, _, hChangeHalf, _, hOverlap, _⟩ := h.held
  have hN : 0 < base ^ (level + 1) := pow_pos (by omega : 0 < base) _
  have hε : εChange < 1 := hChangeHalf.trans_lt (by norm_num)
  have hOverlap' : WarmTransportHeldMarginOverlapAt b T timeBlocks v meshWidth regularization cap (base ^ (level + 1)) upper lower :=
    Eq.mp (congrArg (fun N ↦ WarmTransportHeldMarginOverlapAt b T timeBlocks v meshWidth regularization cap N upper lower) addr.sites_eq) hOverlap
  have hFineLower : WarmTransportHeldRouteLowerBound b T timeBlocks v meshWidth regularization cap cap (base ^ (level + 1)) lower :=
    Eq.mp (congrArg (fun N ↦ WarmTransportHeldRouteLowerBound b T timeBlocks v meshWidth regularization cap cap N lower) addr.sites_eq) h.fine_lower
  exact warmTransportCrossedHeldSourceLabelledReadout_commonWeight_totalVariation_le
    (b := b) (T := T) (k := timeBlocks) (depth := level + 1) hb x y quota v meshWidth regularization cap markRate region addr.mark_pos.le
    addr.select_pos addr.select_le_one fallback (e := target) (δ := target) (upper := upper) (lower := lower)
    h.target_pos.le le_rfl h.lower_pos addr.width_eq hs hsRoom hCountSmall addr.quota_gt_one hFineLower
    (fun a ↦ ((wholePeriodCanonicalRecordRepresentative b T timeBlocks a.1).ae_warmTransportCrossedHeldOverlap_fibre
      a.2.1 a.2.2 v meshWidth regularization cap selectionProbability (sites := (univ : Set X)) MeasurableSet.univ hN addr.select_pos addr.select_le_one
      hOverlap').mono (fun _ ha ↦ ha.1))
    c (fun s _ _ ↦ by cases s <;> rfl) hε z
    (fun z ↦ (measurable_commonDeletionWeight
      ((measurable_warmTransportCrossedHeldSourceUnaryIntensity (b := b) (T := T) (k := timeBlocks)
        v meshWidth regularization clearance cap cap markRate (measurableSet_torusMeshCell b.side (first false))).comp
        (measurableEmbedding_deletionSigmaMk z).measurable)
      ((measurable_warmTransportCrossedHeldSourceUnaryIntensity (b := b) (T := T) (k := timeBlocks)
        v meshWidth regularization clearance cap cap markRate (measurableSet_torusMeshCell b.side (first true))).comp
        (measurableEmbedding_deletionSigmaMk z).measurable)).ennreal_ofReal)

/-- The fixed rounded physical mesh satisfies the two-terminal comparison. -/
theorem roundedWarmCrossedTerminalMeshComparison
    (base : ℕ) (hb : 4 ≤ base) (hb30 : 30 < base)
    (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1) (coarseMultiplier : ℝ := 4) :
    RoundedWarmCrossedTerminalMeshComparison base hb coarseMultiplier :=
  roundedWarmCrossedTerminalMeshComparison_of_middle base hb hb30 hContract
    (fun _b _v _T _β _K _nominal _t₀ _η _limit _unmarked _err _σ _upper _lower _βMin
      _hη _mesh _n h _site _sub _level _x _y _region addr ↦
      roundedWarmCrossedTerminalMiddleAt_of_meshInputs h addr)

end
end BoseEinstein




