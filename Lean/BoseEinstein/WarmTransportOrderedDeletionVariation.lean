import BoseEinstein.StandaloneFromSparsePressuresAndDeletionVariation
import BoseEinstein.WarmTransportNativeRouteRejection
import BoseEinstein.WarmTransportRoundedHeldMarginScales
import BoseEinstein.WarmTransportCrossedTerminalAssembly
import BoseEinstein.WarmTransportRoundedTiltChange

/-! Ordered warm deletion variation from the fixed rounded-mesh comparison. -/

namespace BoseEinstein

open Filter GoodSiteRouting MarkedSegment MeasureTheory Set
open scoped Classical ENNReal Topology

noncomputable section

/-- A quarter of the tolerance used by the crossed terminal assembly.
This allows the observed, reserve, and clearance costs to be added. -/
def warmTransportMeshBudget (error : ℝ) : ℝ := min 1 error / 256

/-- The overlapping-scale estimates on the chosen mesh and terminal
subdivision. The real good-site quota is the one supplied by the integer
physical quota after reserving a mark. -/
def RoundedWarmCrossedHeldGeometryAt (b : Box) (v : Interaction) (T : Temperature) (β : ℝ)
    {base : ℕ} {L nominal : ℝ} (mesh : RoundedCondensateMesh (base : ℝ) L nominal b.side.val)
    (n : ℕ) (t₀ η unmarked tolerance upper lower βMin : ℝ) : Prop :=
  let N := mesh.siteCount
  let r := torusMeshWidth b.side N
  let k := ⌊t₀ * r ^ 2 / β⌋₊
  let u := v.scatteringLength
  let clearance := u ^ (1 / 16 : ℝ)
  let cap := ⌊r ^ 10⌋₊
  let α := roundedWarmCandidateMarkRate η k
  let c := η * βMin / (3 * t₀)
  let γ := (t₀ ^ 2 / 4) ^ 3
  let M := max upper 2 / r ^ 3
  let B := 4 * Real.pi * clearance ^ 3
  let G := max 1 (2 / lower)
  let q := max (2 / ((unmarked / 160) * c)) (2 / (idealFraction 1 T * (γ * c))) / nominal
  let κ := 56 * M * B + q * (2 * G - 1)
  let εChange := M * (cap : ℝ) * B
  let w := t₀ ^ (1 / 4 : ℝ)
  0 < nominal ∧ nominal ≤ r ∧ βMin ≤ β ∧ β ≤ t₀ * r ^ 2 ∧
  0 < γ ∧ 0 ≤ clearance ∧ clearance < r / 4 ∧ w ∈ Ico (0 : ℝ) (1 / 2) ∧
  M * (((cap + 1 : ℕ) : ℝ) * B) ≤ 1 / 8 ∧ (((2 * (4 * cap + cap) : ℕ) : ℝ) * B < (r / 2) ^ 3) ∧
  κ * (379 * (base : ℝ) * 61 ^ 3) ≤ (319 * (10233 * (base : ℝ)))⁻¹ ∧
  Real.sqrt (Real.exp ((54 * (10233 * (base : ℝ)) / (1 - Real.exp 1 * (12279600 / (base : ℝ))) + 1) *
    (κ * (379 * (base : ℝ) * 61 ^ 3))) - 1) ≤ tolerance ∧
  0 ≤ εChange ∧ εChange ≤ 1 / 2 ∧ (1 - εChange)⁻¹ - (1 - εChange) ≤ tolerance ∧
  WarmTransportHeldMarginOverlapAt b T k v r u cap N upper lower ∧
  ∀ (site : Child N) (cell : Child n),
    let U := torusTerminalCube b.side site w cell
    let d := α * (volume : Measure (Torus b.side)).real U
    γ * r ^ 3 ≤ (volume : Measure (Torus b.side)).real U ∧
    0 < d ∧ (cap : ℝ) * (M * (((2 * cap : ℕ) : ℝ) * B)) / d ≤ tolerance

/-- Available input for the fixed-mesh crossed terminal comparison. The
first three budgets use the original selected law and the same marking,
selection, and terminal normalization as the held geometry. -/
structure RoundedWarmCrossedTerminalMeshInputs (b : Box) (v : Interaction) (T : Temperature) (β : ℝ)
    {base : ℕ} (hb : 4 ≤ base) {K nominal coarseMultiplier : ℝ}
    (mesh : RoundedCondensateMesh (base : ℝ) (coarseMultiplier * K) nominal b.side.val) (n : ℕ)
    (t₀ η limit unmarked error tolerance upper lower βMin : ℝ) (hη : η ∈ Ioc (0 : ℝ) (1 / 8)) : Prop where
  partition_pos : 0 < interactionPartitionFunction b v T
  target_pos : 0 < idealFraction 1 T
  depth_pos : 0 < mesh.coarseLevel + mesh.fineLevel
  duration_pos : 0 < t₀
  unmarked_pos : 0 < unmarked
  limit_pos : 0 < limit
  error_pos : 0 < error
  tolerance_pos : 0 < tolerance
  tolerance_le : tolerance ≤ warmTransportMeshBudget error
  tolerance_target : 8 * tolerance ≤ idealFraction 1 T
  upper_pos : 0 < upper
  lower_pos : 0 < lower
  inverse_temperature_min_pos : 0 < βMin
  subdivisions_pos : 0 < n
  width_lower : let r := torusMeshWidth b.side mesh.siteCount
    (t₀ ^ 2 * r / 4) ^ 3 ≤ torusTerminalCubeWidth b.side mesh.siteCount n (t₀ ^ (1 / 4 : ℝ)) ^ 3
  width_upper : let r := torusMeshWidth b.side mesh.siteCount
    2 * torusTerminalCubeWidth b.side mesh.siteCount n (t₀ ^ (1 / 4 : ℝ)) ≤ t₀ ^ 2 * r
  routes : RoundedWarmRouteRejectionBoundAt b v T β hb K nominal t₀ unmarked η limit tolerance hη coarseMultiplier
  observed : RoundedWarmObservedDensityBoundAt b v T β base nominal t₀ η limit (fun _ _ _ _ ↦ tolerance)
  reserved : RoundedWarmReservedAllowanceAt b β base nominal t₀ η tolerance
  held : RoundedWarmCrossedHeldGeometryAt b v T β mesh n t₀ η unmarked tolerance upper lower βMin
  fine_lower :
    let r := torusMeshWidth b.side mesh.siteCount
    let k := ⌊t₀ * r ^ 2 / β⌋₊
    let cap := ⌊r ^ 10⌋₊
    WarmTransportHeldRouteLowerBound b T k v r v.scatteringLength cap cap mesh.siteCount lower

/-- At the designated subdivision, vary the exact canonical deletion law
between two cubes in distinct fine sites. -/
def RoundedWarmCrossedTerminalMeshVariation (b : Box) (v : Interaction) (T : Temperature) (β : ℝ)
    {base : ℕ} {L nominal : ℝ} (mesh : RoundedCondensateMesh (base : ℝ) L nominal b.side.val)
    (n : ℕ) (t₀ η limit error : ℝ) : Prop :=
  let r := torusMeshWidth b.side mesh.siteCount
  let k := ⌊t₀ * r ^ 2 / β⌋₊
  let u := v.scatteringLength
  let cap := ⌊r ^ 10⌋₊
  let q := roundedWarmSelectionProbability base nominal limit
  let α := roundedWarmCandidateMarkRate η k
  let w := t₀ ^ (1 / 4 : ℝ)
  let P := fun (i : Child mesh.siteCount) (j : Child n) ↦
    warmTransportTerminalDeletionLaw b T k v r u (u ^ (1 / 16 : ℝ)) cap cap α q
      (torusMeshCell b.side i) (torusTerminalCube b.side i w j) 1
  ∀ i j, i ≠ j → ∀ x y, ∀ [IsFiniteMeasure (P i x)] [IsFiniteMeasure (P j y)],
    ((P i x).toSignedMeasure - (P j y).toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal error

/-- Finite-volume reduction left to the fixed-mesh crossed comparison. -/
def RoundedWarmCrossedTerminalMeshComparison (base : ℕ) (hb : 4 ≤ base) (coarseMultiplier : ℝ := 4) : Prop :=
  ∀ (b : Box) (v : Interaction) (T : Temperature) (β K nominal t₀ η limit unmarked error tolerance upper lower βMin : ℝ)
    (hη : η ∈ Ioc (0 : ℝ) (1 / 8))
    (mesh : RoundedCondensateMesh (base : ℝ) (coarseMultiplier * K) nominal b.side.val) (n : ℕ),
    RoundedWarmCrossedTerminalMeshInputs b v T β hb mesh n t₀ η limit unmarked error tolerance upper lower βMin hη →
    RoundedWarmCrossedTerminalMeshVariation b v T β mesh n t₀ η limit error

set_option maxHeartbeats 3300000 in
/-- The exact warm variation in the original order of limits follows from
the fixed rounded-mesh comparison. The same rates and chosen terminal
subdivision are used in every premise, at a fixed coarse scale at least
four times the physical healing length. -/
theorem belowCriticalWarmDeletionVariation_of_crossedMeshComparisonAtScale
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hb : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {ζ D margin strength unmarked : ℝ} (hζ : 0 ≤ ζ) (hζ₁ : ζ < 1) (hζb : (base : ℝ) ^ ζ = 2)
    (hD : 0 ≤ D) (hMargin : 0 < margin) (hStrength : 0 < strength) (hu : unmarked ∈ Ioc (0 : ℝ) 1)
    (huMargin : unmarked ≤ margin / 256)
    {coarseMultiplier : ℝ} (hCoarse : 4 ≤ coarseMultiplier)
    (hQuarter : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ _ _ S ↦ WarmRoundedNegativeQuarterBound (θ ^ (3 / 2 : ℝ)) margin strength b w τ S) coarseMultiplier)
    (hAux : ∀ {l₀ gain : ℝ}, 0 < l₀ → l₀ < 1 → 0 < gain →
      EventuallyColdRoundedWitnesses v ρ T hρ base ζ (ColdRoundedWitnessNativeAuxiliary D l₀ gain) coarseMultiplier)
    (hCompare : RoundedWarmCrossedTerminalMeshComparison base (by omega) coarseMultiplier) :
    BelowCriticalWarmDeletionVariation v ρ T hρ := by
  have hb₀ : 0 < base := by omega
  have hb₁ : 1 < base := by omega
  have hb₄ : 4 ≤ base := by omega
  let K (i : ℕ) := densityDilationHealingLength v (hρ i)
  have hK : Tendsto K atTop atTop := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  have hZ := (eventually_volumeThenDilute ρ).1 (eventually_scaledBox_partition_pos_volumeThenDilute v ρ hρ T hρ₀)
  obtain ⟨geometryTime, hGeometryTime, hGeometry⟩ :=
    exists_eventually_roundedWarmHeldMarginInputs v ρ T hρ hρ₀ hθ hWarm hb hContract
  let e₀ := 1 - θ ^ (3 / 2 : ℝ)
  have he₀ : 0 < e₀ := sub_pos.mpr (Real.rpow_lt_one hθ.le hθ₁ (by norm_num))
  let δ := e₀ / 2
  have hδ : 0 < δ := half_pos he₀
  have hE := tendsto_idealFraction_densityDilationTemperature_of_subcriticalWarm ρ T hρ hθ.le hθ₁ hWarm
  have hE' := hE.eventually_const_lt (show δ < e₀ from half_lt_self he₀)
  refine ⟨base, fun i ↦ coarseMultiplier * K i, hb₁, hK.const_mul_atTop ((by norm_num : (0 : ℝ) < 4).trans_le hCoarse), ?_⟩
  intro massTolerance error hMass hError
  let tolerance := min (warmTransportMeshBudget error) (δ / 8)
  have hTol : 0 < tolerance := lt_min (div_pos (lt_min one_pos hError) (by norm_num)) (by positivity)
  obtain ⟨η, hη, limit, hLimit, hMassMark, hMassSelect, hMark, hSelect⟩ := exists_warmTransportDeletionRates hMass hTol
  obtain ⟨l₀, gain, hl₀, hl₁, hGain, hRO⟩ :=
    exists_eventually_roundedWarmRouteAndObservedBudgets_of_nativeAuxiliaryAtScale v ρ T hρ hρ₀ hθ hθ₁ hWarm
      hb hContract hζ hζ₁ hζb hTol hD hMargin hStrength hu huMargin hCoarse hQuarter
  have hOrders := hRO (hAux hl₀ hl₁ hGain) hη hMark hLimit hSelect
  obtain ⟨routeTime, hRouteTime, hOrders'⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hOrders
  let trim := (1 / 8 : ℝ) ^ 4
  refine ⟨η, ⟨hη.1, hη.2.trans (by norm_num)⟩, limit, hLimit, hMassMark, hMassSelect,
    min routeTime (min geometryTime trim), lt_min hRouteTime (lt_min hGeometryTime (by positivity)), ?_⟩
  intro t₀ ht₀
  obtain ⟨htR, htG, htTrim⟩ := by simpa only [lt_min_iff] using ht₀.2
  have hPhysical := hOrders' (show t₀ ∈ Ioo 0 routeTime from ⟨ht₀.1, htR⟩)
  obtain ⟨upper, hUpper, lower, hLower, βMin, hβMin, hHeld⟩ := hGeometry t₀ ⟨ht₀.1, htG⟩
  have hQuotaReal : 0 < unmarked / 160 := div_pos hu.1 (by norm_num)
  have hGeo := hHeld hη.1 hQuotaReal hδ hTol hTol
  have hChange := eventually_roundedWarmTiltChange_le v ρ hρ hρ₀ hb₀ (upper := upper) hTol
  have hw₀ : 0 ≤ t₀ ^ (1 / 4 : ℝ) := Real.rpow_nonneg ht₀.1.le _
  have hw : t₀ ^ (1 / 4 : ℝ) < 1 / 2 := by
    have h := Real.rpow_lt_rpow ht₀.1.le htTrim (by norm_num : 0 < (1 / 4 : ℝ))
    dsimp only [trim] at h
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)] at h
    norm_num at h
    linarith only [h]
  filter_upwards [hPhysical, hGeo, hChange] with nominal hPhysical hGeo hChange
  filter_upwards [hPhysical, hGeo, hChange, hE', hZ, hK.eventually_gt_atTop ((base : ℝ) * nominal)]
    with i hPhysical hGeo hChange hEi hZi hKi
  filter_upwards [hPhysical, hGeo, hChange, hZi] with box hPhysical hGeo hChange hPart
  let b := scaledBox (hρ i) box
  let v' := v.densityDilation (hρ i)
  let τ := densityDilationTemperature (hρ i) (T i)
  let β := scaledInverseTemperature (ρ i) (T i)
  let e := idealFraction 1 τ
  have he : 0 < e := hδ.trans hEi
  obtain ⟨hRoutes, hObserved, hReserved⟩ := hPhysical
  intro mesh r k u cap q α w
  obtain ⟨hnom, hrr, hβ, hTime, hγ, hClear, hClearRoom, hBudget, hEdge, hSmall, hRate,
    hOverlap, hFineLower, ⟨n, hn, hWidthLo, hWidthHi⟩, hCubes⟩ := hGeo (coarseMultiplier * K i) mesh
  have hDepth : 0 < mesh.coarseLevel + mesh.fineLevel := by
    by_contra! hZero
    have hFine : mesh.fineLevel = 0 := by omega
    have hSides : mesh.coarseSide = mesh.fineSide := by simpa only [hFine, pow_zero, one_mul] using mesh.fine_tiling
    have hCoarseSide := mesh.coarseSide_mem.1
    have hFineBound := mesh.fineSide_mem.2
    have hK' : 0 < K i := (mul_pos (Nat.cast_pos.mpr hb₀) hnom).trans hKi
    linarith only [hCoarseSide, hFineBound, hSides, hKi, hK',
      mul_le_mul_of_nonneg_right hCoarse hK'.le]
  let c := η * βMin / (3 * t₀)
  let γ := (t₀ ^ 2 / 4) ^ 3
  let M := max upper 2 / r ^ 3
  let B := 4 * Real.pi * (u ^ (1 / 16 : ℝ)) ^ 3
  let G := max 1 (2 / lower)
  let qAtom (e : ℝ) := max (2 / ((unmarked / 160) * c)) (2 / (e * (γ * c))) / nominal
  let κ (e : ℝ) := 56 * M * B + qAtom e * (2 * G - 1)
  let scale := 379 * (base : ℝ) * 61 ^ 3
  let C := 54 * (10233 * (base : ℝ)) / (1 - Real.exp 1 * (12279600 / (base : ℝ))) + 1
  have hη₀ := hη.1
  have htt := ht₀.1
  have hc : 0 < c := by dsimp [c]; positivity
  have hκ : κ e ≤ κ δ := by
    have hD : δ * (γ * c) ≤ e * (γ * c) := mul_le_mul_of_nonneg_right hEi.le (by positivity)
    have hAtom : qAtom e ≤ qAtom δ := by
      dsimp only [qAtom]
      exact div_le_div_of_nonneg_right
        (max_le_max le_rfl
          (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by positivity) hD)) hnom.le
    have hTerm : 0 ≤ 2 * G - 1 := by
      have hG : 1 ≤ G := le_max_left _ _
      linarith only [hG]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hAtom hTerm)
  have hScale : 0 ≤ scale := by dsimp [scale]; positivity
  have hSmall' : κ e * scale ≤ (319 * (10233 * (base : ℝ)))⁻¹ :=
    (mul_le_mul_of_nonneg_right hκ hScale).trans hSmall
  have hRate' : Real.sqrt (Real.exp (C * (κ e * scale)) - 1) ≤ tolerance := by
    have hC : 0 ≤ C := by
      have := sub_pos.mpr hContract
      dsimp [C]
      positivity
    exact (Real.sqrt_le_sqrt (sub_le_sub_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ hScale) hC)) 1)).trans hRate
  obtain ⟨hChange₀, hChangeHalf, hChangeLoss⟩ := hChange (coarseMultiplier * K i) mesh
  have hHeldMesh : RoundedWarmCrossedHeldGeometryAt b v' τ β mesh n t₀ η unmarked tolerance upper lower βMin := by
    exact ⟨hnom, hrr, hβ, hTime, hγ, hClear, hClearRoom, ⟨hw₀, hw⟩, hBudget, hEdge, hSmall', hRate',
      hChange₀, hChangeHalf, hChangeLoss, hOverlap, hCubes hn hWidthLo⟩
  have hTolE : 8 * tolerance ≤ e := by
    have h := min_le_right (warmTransportMeshBudget error) (δ / 8)
    change tolerance ≤ δ / 8 at h
    change δ < e at hEi
    linarith only [h, hEi]
  have hInp : RoundedWarmCrossedTerminalMeshInputs b v' τ β hb₄ mesh n t₀ η limit unmarked error tolerance
      upper lower βMin hη :=
    ⟨hPart, he, hDepth, ht₀.1, hu.1, hLimit, hError, hTol, min_le_left _ _, hTolE,
      hUpper, hLower, hβMin, hn, hWidthLo, hWidthHi,
      hRoutes, hObserved, hReserved, hHeldMesh, hFineLower⟩
  exact ⟨n, hn, hWidthLo, hWidthHi,
    hCompare b v' τ β (K i) nominal t₀ η limit unmarked error tolerance upper lower βMin hη mesh n hInp⟩

/-- The ordered comparison at four healing lengths. -/
theorem belowCriticalWarmDeletionVariation_of_crossedMeshComparison
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hb : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {ζ D margin strength unmarked : ℝ} (hζ : 0 ≤ ζ) (hζ₁ : ζ < 1) (hζb : (base : ℝ) ^ ζ = 2)
    (hD : 0 ≤ D) (hMargin : 0 < margin) (hStrength : 0 < strength) (hu : unmarked ∈ Ioc (0 : ℝ) 1)
    (huMargin : unmarked ≤ margin / 256)
    (hQuarter : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ _ _ S ↦ WarmRoundedNegativeQuarterBound (θ ^ (3 / 2 : ℝ)) margin strength b w τ S))
    (hAux : ∀ {l₀ gain : ℝ}, 0 < l₀ → l₀ < 1 → 0 < gain →
      EventuallyColdRoundedWitnesses v ρ T hρ base ζ (ColdRoundedWitnessNativeAuxiliary D l₀ gain))
    (hCompare : RoundedWarmCrossedTerminalMeshComparison base (by omega)) :
    BelowCriticalWarmDeletionVariation v ρ T hρ :=
  belowCriticalWarmDeletionVariation_of_crossedMeshComparisonAtScale v ρ T hρ hρ₀ hθ hθ₁ hWarm
    hb hContract hζ hζ₁ hζb hD hMargin hStrength hu huMargin le_rfl hQuarter hAux hCompare

end
end BoseEinstein
