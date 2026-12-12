import BoseEinstein.WarmTransportRoundedTerminalAddresses
import BoseEinstein.WarmTransportCrossedHeldGlobalDeviation
import BoseEinstein.WarmTransportCrossedHeldGeometry
import BoseEinstein.WarmTransportCrossedHeldSigmaMargin

/-! Fixed-mesh assembly of the rounded crossed terminal comparison. -/

namespace BoseEinstein

open Filter GoodSiteRouting MarkedSegment MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

open private isFiniteMeasure_warmTransportAcceptedStratum
  from BoseEinstein.WarmTransportSigmaDeletionComparison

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

/-- The middle comparison on the exact common-intensity-weighted accepted
route law for the physical rounded endpoints. -/
def RoundedWarmCrossedTerminalMiddleAt (h : Inp) (addr : addrTy) : Prop :=
  ∀ (fallback : Measure Y) [IsProbabilityMeasure fallback],
    let R := R[addr]
    let L := L[addr,fallback]
    let _ : ∀ z, IsMarkovKernel (R z) := isMarkovKernel_warmTransportCrossedHeldSourceLabelledRoute
      (b := b) (T := T) (k := timeBlocks) (depth := level + 1) hb x y quota v meshWidth regularization clearance cap cap markRate region addr.mark_pos.le
    let _ : ∀ s z, IsMarkovKernel (L s z) := isMarkovKernel_warmTransportCrossedHeldSourceLabelledReadout
      (b := b) (T := T) (k := timeBlocks) (depth := level + 1) x y v meshWidth regularization clearance cap cap
      (q := selectionProbability) addr.select_pos addr.select_le_one (sites := (univ : Set X)) MeasurableSet.univ low fallback
    let _ : ∀ z, IsFiniteMeasure (ν z) := isFiniteMeasure_warmTransportCrossedHeldSourceFibreMeasure
      (b := b) (T := T) (k := timeBlocks) v meshWidth regularization clearance cap cap addr.select_pos addr.select_le_one univ
    let G (z : Index) := (((ν z).withDensity fun a ↦ ENNReal.ofReal (commonDeletionWeight target target (c false z a) (c true z a)))
      ⊗ₘ R z).restrict (A z)
    let _ : ∀ z, IsFiniteMeasure (G z) := isFiniteMeasure_warmTransportAcceptedStratum ν R A h.target_pos.le le_rfl
      (c false) (c true)
    ∀ z, ((L false z ∘ₘ G z).toSignedMeasure - (L true z ∘ₘ G z).toSignedMeasure).totalVariation univ ≤
      ENNReal.ofReal changeCost * G z univ

private theorem warmTransportRoundedCrossedAddressComparison
    (hb30 : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    (h : Inp) (addr : addrTy) (hRoutes : RoundedWarmCrossedTerminalMiddleAt h addr) :
    let P := fun s : Bool ↦ warmTransportTerminalDeletionLaw b T timeBlocks v meshWidth regularization clearance cap cap markRate selectionProbability (terminalHome s) (terminalRegion s) 1
    ∀ [∀ s, IsFiniteMeasure (P s)],
      ((P false).toSignedMeasure - (P true).toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal error := by
  intro P hP
  let hHome (s : Bool) := measurableSet_torusMeshCell b.side (first s)
  let hU (s : Bool) := addr.region_measurable (first s)
  let hd (s : Bool) : 0 < markingVolume s := mul_pos addr.mark_pos (addr.terminal_volume_pos s)
  let H (s : Bool) := warmTransportCrossedHeldSourceHitKernel (b := b) (T := T) (k := timeBlocks)
    v meshWidth regularization clearance cap cap (q := selectionProbability) addr.select_pos addr.select_le_one
    (home := terminalHome s) (sites := (univ : Set X)) (U := terminalRegion s) (hHome s) MeasurableSet.univ (hU s) (markingVolume s)
  let _ (s : Bool) (z : Index) : IsFiniteKernel (H s z) :=
    isFiniteKernel_warmTransportCrossedHeldSourceHitKernel (b := b) (T := T) (k := timeBlocks)
      v meshWidth regularization clearance cap cap addr.select_pos addr.select_le_one (hHome s) MeasurableSet.univ (hU s) (hd s) z
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_warmTransportCrossedHeldSourceMeasure
    (b := b) (T := T) (k := timeBlocks) v meshWidth regularization clearance cap cap markRate selectionProbability MeasurableSet.univ addr.closed_prob
  obtain ⟨hNom, hrNom, hβMin, hTime, hγ, hs, hsRoom, _, hBudget, _, hSmall, hRate,
    hChange₀, hChangeHalf, hChange, hOverlap, hCube⟩ := h.held
  have hr₀ : 0 < meshWidth := hNom.trans_le hrNom
  have hsr : clearance ≤ meshWidth := by linarith only [hsRoom, hr₀]
  have hMesh : 0 < base ^ (level + 1) := pow_pos (by omega) _
  have hTol : σ ≤ min 1 error / 256 := h.tolerance_le
  have hTol2 : 2 * σ ≤ min 1 error / 64 := by linarith only [hTol, h.tolerance_pos]
  have hTol3 : 3 * σ ≤ min 1 error / 64 := by linarith only [hTol, h.tolerance_pos]
  have hTol1 : σ ≤ min 1 error / 64 := by linarith only [hTol, h.tolerance_pos]
  have hM₀ : 0 ≤ unaryEnvelope := div_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 2) (le_max_right _ _))
    (pow_nonneg hr₀.le _)
  have hUpperEnvelope : upper / meshWidth ^ 3 ≤ unaryEnvelope :=
    div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg hr₀.le _)
  have hB₀ : 0 ≤ B := mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (pow_nonneg hs _)
  have hCapCast : (cap : ℝ) ≤ ((cap + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ cap)
  have hCapSmall : unaryEnvelope * ((cap : ℝ) * B) ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hCapCast hB₀) hM₀).trans hBudget
  have hε : ε < 1 := by
    push_cast
    linarith only [hCapSmall]
  have hChangeNonneg : 0 ≤ changeCost := by
    have hDenom : 0 < 1 - εChange := by linarith only [hChangeHalf]
    have hInv : 1 ≤ (1 - εChange)⁻¹ := (one_le_inv₀ hDenom).2 (by linarith only [hChange₀])
    exact sub_nonneg.mpr ((sub_le_self 1 hChange₀).trans hInv)
  have hOverlap' : WarmTransportHeldMarginOverlapAt b T timeBlocks v meshWidth regularization cap (base ^ (level + 1)) upper lower :=
    Eq.mp (congrArg (fun N ↦ WarmTransportHeldMarginOverlapAt b T timeBlocks v meshWidth regularization cap N upper lower) addr.sites_eq) hOverlap
  have hClear (s : Bool) : (cap : ℝ) * ε / markingVolume s ≤ σ := by
    have hS := (hCube (site s) (sub s)).2.2
    change (cap : ℝ) * ε / (markRate * (volume : Measure X).real
      (torusTerminalCube b.side (site s) w (sub s))) ≤ σ at hS
    rw [← addr.region_eq s] at hS
    exact hS
  have hObserved (s : Bool) :
      (∫ z, |(warmTransportEnvironmentObservedTerminalCount b T timeBlocks meshWidth
        (terminalHome s) (terminalRegion s) z).toReal / markingVolume s - target| ∂closed) ≤ σ :=
    addr.observed s
  have hHit' (s : Bool) :
      (∫ z, |((deletionSigmaKernel (H s)) z).real univ - target| ∂μ) ≤ 2 * σ := by
    have hDev := integral_warmTransportCrossedHeldSourceHitKernel_deviation_le (b := b) (T := T) (k := timeBlocks)
      v meshWidth regularization clearance cap cap (q := selectionProbability) addr.select_pos addr.select_le_one
      (home := terminalHome s) (sites := (univ : Set X)) (U := terminalRegion s) (hHome s) MeasurableSet.univ (hU s)
      markRate (hd s) (subset_univ _) target addr.closed_prob
    change (∫ z, |((deletionSigmaKernel (H s)) z).real univ - target| ∂μ) ≤
      (∫ z, |(warmTransportEnvironmentObservedTerminalCount b T timeBlocks meshWidth (terminalHome s) (terminalRegion s) z).toReal / markingVolume s - target| ∂closed)
        + 1 / markingVolume s at hDev
    rw [one_div (markingVolume s)] at hDev
    exact hDev.trans ((add_le_add (hObserved s) (addr.reserve s)).trans_eq (two_mul σ).symm)
  have hHit (s : Bool) : (∫ z, |(H s z.1 z.2).real univ - target| ∂μ) ≤ min 1 error / 64 := by
    exact (hHit' s).trans hTol2
  have hUnary (s : Bool) : (∫ z, |c s z.1 z.2 - target| ∂μ) ≤ min 1 error / 64 := by
    have hDiam : ∀ a ∈ terminalHome s, ∀ b' ∈ terminalHome s, torusDistance b.side a b' ≤ 50 * meshWidth := by
      intro a ha b' hb'
      have hD := torusDistance_le_of_mem_torusMeshCell b.side hMesh (first s) ha hb'
      linarith only [hD, addr.width_eq, hr₀]
    have hDev := integral_warmTransportCrossedHeldSourceUnaryIntensity_deviation_le
      (b := b) (T := T) (k := timeBlocks) v meshWidth regularization clearance cap cap (home := terminalHome s) (sites := (univ : Set X)) (U := terminalRegion s)
      (hHome s) MeasurableSet.univ (hU s) (subset_univ _) hDiam
      (q := selectionProbability) (α := markRate) (M := unaryEnvelope) addr.select_pos addr.select_le_one (hd s) hs hsr hM₀ target addr.closed_prob hε
      (fun z ↦ by
        have hg := (wholePeriodCanonicalRecordRepresentative b T timeBlocks z.1).ae_warmTransportCrossedHeldOverlap_exterior
          z.2.1 z.2.2 v meshWidth regularization cap selectionProbability (sites := (univ : Set X)) MeasurableSet.univ hMesh hOverlap'
        exact hg.mono fun a ha l _ ↦ Eventually.of_forall fun p ↦ (ha.1 l p).trans hUpperEnvelope)
    change (∫ z, |c s z.1 z.2 - target| ∂μ) ≤
      (∫ z, |(warmTransportEnvironmentObservedTerminalCount b T timeBlocks meshWidth (terminalHome s) (terminalRegion s) z).toReal / markingVolume s - target| ∂closed) +
        (1 + (cap : ℝ) * ε) / markingVolume s at hDev
    rw [add_div (1 : ℝ) ((cap : ℝ) * ε) (markingVolume s), one_div (markingVolume s)] at hDev
    have hTotal : σ + (σ + σ) = 3 * σ := by ring
    exact hDev.trans ((add_le_add (hObserved s) (add_le_add (addr.reserve s) (hClear s))).trans
      (hTotal.le.trans hTol3))
  have hFallback := nonempty_warmTransportRemainder_of_hitDeviation μ (deletionSigmaKernel (H false))
    h.target_pos ((hHit' false).trans_lt (by linarith only [h.tolerance_target, h.tolerance_pos]))
  let fallback : Measure Y := Measure.dirac (Classical.choice hFallback)
  let _ : IsProbabilityMeasure fallback := by
    unfold fallback
    infer_instance
  have hc (s : Bool) (z : Index) : Measurable (c s z) :=
    (measurable_warmTransportCrossedHeldSourceUnaryIntensity (b := b) (T := T) (k := timeBlocks)
      v meshWidth regularization clearance cap cap markRate (hHome s)).comp (measurableEmbedding_deletionSigmaMk z).measurable
  have hcb (s : Bool) (z : Index) (a : Fibre z) : c s z a ∈ Icc (0 : ℝ) ((b.particles : ℝ) / markingVolume s) :=
    warmTransportCrossedHeldSourceUnaryIntensity_mem_Icc (b := b) (T := T) (k := timeBlocks)
      v meshWidth regularization clearance cap cap (hd s) ⟨z, a⟩
  let bound := max ((b.particles : ℝ) / markingVolume false) ((b.particles : ℝ) / markingVolume true)
  have hcBound (s : Bool) (z : Index) (a : Fibre z) : c s z a ≤ bound := by
    refine (hcb s z a).2.trans ?_
    cases s
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hLocal := ae_warmTransportCrossedHeldSigmaMargin_le
    (b := b) (T := T) (k := timeBlocks) (level := level) x y v meshWidth regularization clearance cap cap
    (q := selectionProbability) addr.select_pos addr.select_le_one (sites := (univ : Set X)) MeasurableSet.univ
    hb hb30 quota addr.quota_gt_one hContract addr.width_eq hs hsr
    (upper := upper) h.lower_pos hNom hrNom hη.1 h.inverse_temperature_min_pos hβMin h.duration_pos hTime
    h.unmarked_pos h.target_pos hγ region (fun _ ↦ subset_univ _) fallback c hc (fun s z a ↦ (hcb s z a).1)
    hcBound (clear := σ) (route := σ) rfl hU addr.terminal_volume (fun _ _ _ ↦ rfl)
    (fun z ↦ by
      have hg := (wholePeriodCanonicalRecordRepresentative b T timeBlocks z.1).ae_warmTransportCrossedHeldOverlap_fibre
        z.2.1 z.2.2 v meshWidth regularization cap selectionProbability (sites := (univ : Set X)) MeasurableSet.univ hMesh
        addr.select_pos addr.select_le_one hOverlap'
      exact hg.mono fun a ha ↦ ⟨ha.1, ha.2.1, fun s ↦
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ha.2.2 (first s)))
            (mul_nonneg hM₀ (mul_nonneg (Nat.cast_nonneg _) hB₀))) (hd s).le).trans (hClear s)⟩)
    hBudget hSmall hRate
  have hMain := warmTransportTerminalDeletionLaw_totalVariation_le_of_crossed
    (b := b) (T := T) (k := timeBlocks) (depth := level + 1) v meshWidth regularization clearance cap cap hb x y quota
    (α := markRate) (q := selectionProbability) addr.mark_pos addr.select_pos addr.select_le_one
    (sites := (univ : Set X)) MeasurableSet.univ region low addr.closed_prob (subset_univ _)
    addr.quota_gt_one terminalHome terminalRegion hHome hU addr.terminal_volume_pos (fun _ ↦ subset_univ _) fallback
    c hc (fun s z a ↦ (hcb s z a).1) hcBound (e := target) (error := error) (errChange := changeCost)
    h.target_pos (idealFraction_le_one zero_le_one T) h.error_pos h.tolerance_pos.le h.tolerance_pos.le hChangeNonneg
    (fun s ↦ (addr.reserve s).trans hTol1) hHit hUnary (addr.rejection.trans hTol1) hLocal
    (hRoutes fallback) hTol1 hTol1 (hChange.trans hTol1)
  exact hMain

/-- The actual middle-route comparison is the remaining premise for the
fixed rounded-mesh terminal comparison. -/
theorem roundedWarmCrossedTerminalMeshComparison_of_middle
    (base : ℕ) (hb : 4 ≤ base) (hb30 : 30 < base)
    (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {coarseMultiplier : ℝ}
    (hMiddle : ∀ (b : Box) (v : Interaction) (T : Temperature)
      (β K nominal t₀ η limit unmarked error σ upper lower βMin : ℝ)
      (hη : η ∈ Ioc (0 : ℝ) (1 / 8))
      (mesh : RoundedCondensateMesh (base : ℝ) (coarseMultiplier * K) nominal b.side.val) (n : ℕ)
      (h : RoundedWarmCrossedTerminalMeshInputs b v T β hb mesh n t₀ η limit unmarked
        error σ upper lower βMin hη) (site : Bool → Child mesh.siteCount) (sub : Bool → Child n)
      (level : ℕ) (x y : ℕ → Child base) (region : Child (base ^ (level + 1)) → Set (Torus b.side))
      (addr : RoundedWarmCrossedTerminalAddressData
        (t₀ := t₀) (η := η) (limit := limit) (unmarked := unmarked) (β := β) (v := v) (T := T)
        (tolerance := σ) hb site sub level x y region), RoundedWarmCrossedTerminalMiddleAt h addr) :
    RoundedWarmCrossedTerminalMeshComparison base hb coarseMultiplier := by
  intro b v T β K nominal t₀ η limit unmarked error σ upper lower βMin hη mesh n h i j hij l m hP₀ hP₁
  let rMesh := torusMeshWidth b.side mesh.siteCount
  let kMesh := ⌊t₀ * rMesh ^ 2 / β⌋₊
  let uMesh := v.scatteringLength
  let capMesh := ⌊rMesh ^ 10⌋₊
  let qMesh := roundedWarmSelectionProbability base nominal limit
  let αMesh := roundedWarmCandidateMarkRate η kMesh
  let wMesh := t₀ ^ (1 / 4 : ℝ)
  let P (j : Child mesh.siteCount) (a : Child n) := warmTransportTerminalDeletionLaw b T kMesh v rMesh uMesh
    (uMesh ^ (1 / 16 : ℝ)) capMesh capMesh αMesh qMesh (torusMeshCell b.side j) (torusTerminalCube b.side j wMesh a) 1
  let site : Bool → Child mesh.siteCount := fun s ↦ if s then j else i
  let sub : Bool → Child n := fun s ↦ if s then m else l
  obtain ⟨level, x, y, region, addr⟩ := exists_roundedWarmCrossedTerminalAddresses h site sub hij
  let endSite := fun s : Bool ↦ if s then ancestor y (level + 1) else ancestor x (level + 1)
  let Q := fun s : Bool ↦ warmTransportTerminalDeletionLaw b T kMesh v rMesh uMesh (uMesh ^ (1 / 16 : ℝ))
    capMesh capMesh αMesh qMesh (torusMeshCell b.side (endSite s)) (region (endSite s)) 1
  have hSite (s : Bool) : Q s = P (site s) (sub s) := by
    dsimp only [Q, endSite]
    rw [addr.home_eq s, addr.region_eq s]
  let _ : IsFiniteMeasure (P (site false) (sub false)) := hP₀
  let _ : IsFiniteMeasure (P (site true) (sub true)) := hP₁
  let _ (s : Bool) : IsFiniteMeasure (Q s) := by
    cases s
    · exact (hSite false).symm ▸ hP₀
    · exact (hSite true).symm ▸ hP₁
  have hMain := warmTransportRoundedCrossedAddressComparison hb30 hContract h addr
    (hMiddle b v T β K nominal t₀ η limit unmarked error σ upper lower βMin hη mesh n h site sub level x y region addr)
  change ((Q false).toSignedMeasure - (Q true).toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal error at hMain
  rw [Measure.toSignedMeasure_congr (hSite false), Measure.toSignedMeasure_congr (hSite true)] at hMain
  exact hMain

end
end BoseEinstein
