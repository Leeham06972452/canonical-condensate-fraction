import BoseEinstein.WarmTransportOrderedDeletionVariation
import BoseEinstein.CanonicalSubperiodTerminalMesh

/-! Addresses and endpoint budgets for the crossed comparison on the rounded mesh. -/

namespace BoseEinstein

open GoodSiteRouting MarkedSegment MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

noncomputable section

variable {b : Box} {v : Interaction} {T : Temperature} {β : ℝ} {base n : ℕ}
  {K nominal t₀ η limit unmarked error tolerance upper lower βMin : ℝ}
  {coarseMultiplier : ℝ}
  {mesh : RoundedCondensateMesh (base : ℝ) (coarseMultiplier * K) nominal b.side.val}

local notation "X" => Torus b.side
local notation "r" => torusMeshWidth b.side mesh.siteCount
local notation "k" => ⌊t₀ * r ^ (2 : ℕ) / β⌋₊
local notation "u" => v.scatteringLength
local notation "clearance" => u ^ (1 / 16 : ℝ)
local notation "cap" => ⌊r ^ 10⌋₊
local notation "α" => roundedWarmCandidateMarkRate η k
local notation "q" => roundedWarmSelectionProbability base nominal limit
local notation "quota" => warmRoundedMarkQuota unmarked α r
local notation "w" => t₀ ^ (1 / 4 : ℝ)
local notation "γ" => (t₀ ^ 2 / 4) ^ 3
local notation "closed" => warmTransportClosedEnvironmentMeasure b T k v r u clearance cap cap α q
local notation "e" => idealFraction 1 T

/-- The endpoints are indexed by their actual ancestor addresses. All budgets
are on the physical law at this mesh, using the corresponding terminal volumes. -/
structure RoundedWarmCrossedTerminalAddressData
    (hb : 4 ≤ base) (site : Bool → Child mesh.siteCount) (sub : Bool → Child n)
    (level : ℕ) (x y : ℕ → Child base) (region : Child (base ^ (level + 1)) → Set X) : Prop where
  depth_eq : mesh.coarseLevel + mesh.fineLevel = level + 1
  sites_eq : mesh.siteCount = base ^ (level + 1)
  width_eq : r = torusMeshWidth b.side (base ^ (level + 1))
  address_ne : ancestor x (level + 1) ≠ ancestor y (level + 1)
  address_eq : ∀ a : Bool,
    (if a then ancestor y (level + 1) else ancestor x (level + 1)) = fun j ↦ Fin.cast sites_eq (site a j)
  home_eq : ∀ a : Bool,
    torusMeshCell b.side (if a then ancestor y (level + 1) else ancestor x (level + 1)) =
      torusMeshCell b.side (site a)
  region_eq : ∀ a : Bool,
    region (if a then ancestor y (level + 1) else ancestor x (level + 1)) =
      torusTerminalCube b.side (site a) w (sub a)
  region_measurable : ∀ j, MeasurableSet (region j)
  region_subset : ∀ j, region j ⊆ torusMeshCell b.side j
  mark_pos : 0 < α
  select_pos : 0 < q
  select_le_one : q ≤ 1
  closed_prob : IsProbabilityMeasure closed
  quota_gt_one : 1 < quota
  terminal_volume : ∀ a : Bool, γ * r ^ 3 ≤ (volume : Measure X).real
    (region (if a then ancestor y (level + 1) else ancestor x (level + 1)))
  terminal_volume_pos : ∀ a : Bool, 0 < (volume : Measure X).real
    (region (if a then ancestor y (level + 1) else ancestor x (level + 1)))
  reserve : ∀ a : Bool,
    (α * (volume : Measure X).real
      (region (if a then ancestor y (level + 1) else ancestor x (level + 1))))⁻¹ ≤ tolerance
  observed : ∀ a : Bool,
    let first := if a then ancestor y (level + 1) else ancestor x (level + 1)
    let U := region first
    let count := warmTransportEnvironmentObservedTerminalCount b T k r (torusMeshCell b.side first) U
    (∫ z, |(count z).toReal / (α * (volume : Measure X).real U) - e| ∂closed) ≤ tolerance
  rejection :
    let sampler := warmTransportRetainedPhysicalKernel b T k r quota (depth := level + 1) hb x y
    (∫ z, 1 - warmTransportRouteAcceptance sampler (Prod.snd ⁻¹' {WarmRouteOutput.rejected}ᶜ) z ∂closed) ≤
      tolerance

private theorem torusMeshCell_finCast (L : SideLength) {m p : ℕ} (h : m = p) (i : Child m) :
    torusMeshCell L (fun d ↦ Fin.cast h (i d)) = torusMeshCell L i := by
  subst p
  rfl

set_option maxHeartbeats 2600000 in
/-- Supply the exact pair of addresses and every observed, reserve, and
rejection estimate at the same rounded depth as the crossed sampler. -/
theorem exists_roundedWarmCrossedTerminalAddresses {hb : 4 ≤ base} {hη : η ∈ Ioc (0 : ℝ) (1 / 8)}
    (h : RoundedWarmCrossedTerminalMeshInputs b v T β hb mesh n t₀ η limit unmarked error tolerance
      upper lower βMin hη) (site : Bool → Child mesh.siteCount) (sub : Bool → Child n)
    (hSite : site false ≠ site true) :
    ∃ (level : ℕ) (x y : ℕ → Child base) (region : Child (base ^ (level + 1)) → Set X),
      RoundedWarmCrossedTerminalAddressData (t₀ := t₀) (η := η) (limit := limit) (unmarked := unmarked)
        (β := β) (v := v) (T := T) (tolerance := tolerance) hb site sub level x y region := by
  let level := mesh.coarseLevel + mesh.fineLevel - 1
  have hDepth : mesh.coarseLevel + mesh.fineLevel = level + 1 := by
    have := h.depth_pos
    dsimp [level]
    omega
  have hSize : mesh.siteCount = base ^ (level + 1) := by
    rw [RoundedCondensateMesh.siteCount, ← hDepth, Nat.add_comm]
  have hWidth : r = torusMeshWidth b.side (base ^ (level + 1)) := congrArg (torusMeshWidth b.side) hSize
  have hb₀ : 0 < base := by omega
  have hm := mesh.siteCount_pos hb₀
  let address (a : Bool) : Child (base ^ (level + 1)) := fun d ↦ Fin.cast hSize (site a d)
  obtain ⟨x, hx⟩ := surjective_ancestor hb₀ (level + 1) (address false)
  obtain ⟨y, hy⟩ := surjective_ancestor hb₀ (level + 1) (address true)
  let first (a : Bool) := if a then ancestor y (level + 1) else ancestor x (level + 1)
  have hAddress (a : Bool) : first a = address a := by
    cases a
    · exact hx
    · exact hy
  have hDistinct : first false ≠ first true := by
    intro hEq
    have ha := (hAddress false).symm.trans (hEq.trans (hAddress true))
    apply hSite
    funext j
    exact Fin.ext (congrArg (fun p : Child (base ^ (level + 1)) ↦ (p j).val) ha)
  let home (a : Bool) := torusMeshCell b.side (site a)
  let U (a : Bool) := torusTerminalCube b.side (site a) w (sub a)
  let region (j : Child (base ^ (level + 1))) :=
    if j = first false then U false else if j = first true then U true else warmMarkHalfCore b.side j
  have hHome (a : Bool) : torusMeshCell b.side (first a) = home a := by
    rw [hAddress]
    exact torusMeshCell_finCast b.side hSize (site a)
  have hRegion (a : Bool) : region (first a) = U a := by
    cases a
    · simp [region]
    · simp [region, hDistinct.symm]
  obtain ⟨_, _, _, _, hγ, _, _, hw, _, _, _, _, _, _, _, _, hCubes⟩ := h.held
  have hr : 0 < r := div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hWidthUpper : r ≤ (base : ℝ) * nominal := by
    rw [mesh.torusMeshWidth_siteCount hb₀]
    exact mesh.fineSide_mem.2.le
  obtain ⟨hq, hqHalf, _⟩ := roundedWarmSelectionScales base nominal limit r h.limit_pos hr.le hWidthUpper
  have hα : 0 < α := div_pos hη.1 (by exact_mod_cast WholePeriodBath.halfPieces_pos k)
  obtain ⟨hClosed, hQuota, hReject⟩ := h.routes mesh
  obtain ⟨_, hObserved⟩ := h.observed (coarseMultiplier * K) mesh
  have hReserve := h.reserved (coarseMultiplier * K) mesh h.subdivisions_pos hw h.width_lower
  refine ⟨level, x, y, region, hDepth, hSize, hWidth, hDistinct, hAddress, hHome, hRegion, ?_, ?_,
    hα, hq, hqHalf.trans (by norm_num), hClosed, hQuota, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    unfold region
    split_ifs
    · exact measurableSet_torusTerminalCube _ _ _ _
    · exact measurableSet_torusTerminalCube _ _ _ _
    · rw [warmMarkHalfCore_eq_terminalCube]
      exact measurableSet_torusTerminalCube _ _ _ _
  · have hSub (a : Bool) : U a ⊆ torusMeshCell b.side (first a) := by
      rw [hHome]
      exact torusTerminalCube_subset_meshCell _ hm h.subdivisions_pos _ _ hw.1 hw.2.le
    intro j
    unfold region
    split_ifs with hLeft hRight
    · rw [hLeft]
      exact hSub false
    · rw [hRight]
      exact hSub true
    · exact torusTrimmedMeshCell_subset b.side (pow_pos hb₀ _) j (by norm_num)
  · intro a
    change γ * r ^ 3 ≤ (volume : Measure X).real (region (first a))
    rw [hRegion]
    exact (hCubes (site a) (sub a)).1
  · intro a
    change 0 < (volume : Measure X).real (region (first a))
    rw [hRegion]
    exact (mul_pos hγ (pow_pos hr 3)).trans_le (hCubes (site a) (sub a)).1
  · intro a
    change (α * (volume : Measure X).real (region (first a)))⁻¹ ≤ tolerance
    rw [hRegion, ← one_div]
    exact hReserve (site a) (sub a)
  · intro a
    change (∫ z, |(warmTransportEnvironmentObservedTerminalCount b T k r
      (torusMeshCell b.side (first a)) (region (first a)) z).toReal /
      (α * (volume : Measure X).real (region (first a))) - e| ∂closed) ≤ tolerance
    rw [hRegion, hHome]
    exact hObserved h.subdivisions_pos h.width_lower h.width_upper (site a) (sub a)
  · have hResult := hReject x y
    dsimp only at hResult
    rwa [hDepth] at hResult

end
end BoseEinstein
